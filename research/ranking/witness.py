"""Exact comparison for the finite Warp Fusion family, not a material model.
Run with Python 3.10+ and SymPy. See README.md for the analytic inputs.
"""
from fractions import Fraction as F
from itertools import product
from math import comb
import sympy as sp

winner = (4, 4, 6, 7)
z = sp.Symbol("z")


def beta(a, b, x):
    n = a + b - 1
    mass = sum(comb(n, j)*x**j*(1-x)**(n-j) for j in range(a, n+1))
    slope = F(a*comb(n, a), 10)*x**(a-1)*(1-x)**(b-1)
    return mass, slope


def witness(a, b, c, d):
    """Rational point values. J and K enter squared, using lower bounds."""
    # Only interior points are needed to witness a lower bound.
    peaks = [0]*5
    for i in range(1, 64):
        x = F(i, 64)
        r = 10*(1+x)
        m, dm = beta(a, b, x)
        T = F(c*comb(c+d-1, c), 10)*x**(c-1)*(1-x)**(d-1)
        dt = T*((c-1)/x - (d-1)/(1-x))/10
        X = r*T/(200*dm)
        Y = (r*(r-2*m)*dt + (r-r*dm+2*m)*T)/(400*dm)
        v = m/(2*(r-2*m))
        U = v + max(X, abs(Y))
        if U >= 1:
            return None
        E = 2*dm/r**2
        P = v*E
        Q = m/r**3
        K2 = 4*((E/2+P-2*Q)**2 + 6*Q**2 + 2*(E/2-Q)**2)
        J2 = (E/2)**2*(1-2/r)*max((1-2*m/r)*X**2, Y**2)
        peaks = list(map(max, peaks, [E, J2, P, K2, U]))
    return peaks


def require(ok, where):
    if not ok:
        raise ValueError(str(where))


def lower():
    excluded = 0
    for a, b, p, q in product(range(4, 9), range(4, 9), range(1, 10), range(1, 10)):
        key = a, b, a+p, b+q
        result = witness(*key)
        if result is None:
            excluded += 1
            continue
        E, J2, P, K2, U = result
        require(E > F(".0019") and J2 > F(".000272")**2 and P > F(".000035")
                and K2 > F(".0028")**2 and U > F(".49"), key)
        if key != winner:
            require(J2 > F(".00033")**2 or U > F(".61"), key)
    print("LOWER PASS", 2025, "rejected at witnesses", excluded)


def positive(expr):
    """Require strictly positive Bernstein coefficients after subdivision."""
    num, den = sp.fraction(sp.cancel(expr))
    # All call sites pass polynomials with only numeric denominators.
    require(den.is_positive and not den.has(z), "unexpected denominator")
    poly = sp.Poly(num, z)
    n = poly.degree()
    require(n >= 0, "zero polynomial")
    b = [sum(F(poly.nth(k))*F(comb(i, k), comb(n, k)) for k in range(i+1))
         for i in range(n+1)]

    def certify(row, depth):
        if min(row) > 0:
            return
        require(depth and min(row[0], row[-1]) > 0, "positivity failed")
        left, right = [row[0]], [row[-1]]
        while len(row) > 1:
            row = [(x+y)/2 for x, y in zip(row, row[1:])]
            left.append(row[0])
            right.append(row[-1])
        certify(left, depth-1)
        certify(right[::-1], depth-1)

    certify(b, 12)


def upper(key, limit, flux=None):
    a, b, c, d = key
    r = 10*(1+z)
    m, dm = beta(a, b, z)
    _, T = beta(c, d, z)
    X = sp.cancel(r*T/(200*dm))
    Y = sp.cancel((r*(r-2*m)*T.diff(z)/10 + (r-r*dm+2*m)*T)/(400*dm))
    for V in (X, -X, Y, -Y):
        positive(2*(r-2*m)*(limit-V)-m)
        if flux:
            positive(flux*r**2 - F(19, 20)*dm*V)
    print("UPPER PASS", key, limit, flux)


if __name__ == "__main__":
    upper(winner, F(".534"), F(".000325"))
    upper((4, 4, 5, 6), F(1), F(".00030"))
    upper((4, 7, 7, 13), F(".505"))
    lower()
