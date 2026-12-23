"""Continuous U < 1 classification for the finite Fusion sweep.
No input from the numerical ranking or labels. Uses integer arithmetic.
"""
from itertools import product
from math import comb, factorial
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

R, z = ring("z", ZZ)
r = 10*(1+z)


def positive(poly):
    """Bernstein subdivision. Inconclusive after 18 levels is an error."""
    n = poly.degree()
    if not poly:
        return False
    scale = factorial(n)
    a = [int(poly.get((k,), 0)) * (scale // comb(n, k)) for k in range(n+1)]
    b = [sum(comb(i, k)*a[k] for k in range(i+1)) for i in range(n+1)]

    def test(row, depth):
        if min(row) > 0:
            return True
        if row[0] <= 0 or row[-1] <= 0:
            return False
        if not depth:
            raise ArithmeticError("unresolved")
        left, right = [], []
        while row:
            # At level k each entry is scaled by 2^k. Normalize to 2^n.
            left.append(row[0] << (len(row)-1))
            right.append(row[-1] << (len(row)-1))
            row = [x+y for x, y in zip(row, row[1:])]
        return test(left, depth-1) and test(right[::-1], depth-1)

    return test(b, 18)


def eligible(a, b, c, d):
    # dm = h/10 times the beta monomial. T = g/10 times its own.
    n = a+b-1
    m = sum(comb(n, i)*z**i*(1-z)**(n-i) for i in range(a, n+1))
    h = a*comb(n, a)
    g = c*comb(c+d-1, c)
    dm10 = h*z**(a-1)*(1-z)**(b-1)
    t = g*z**(c-a)*(1-z)**(d-b)
    dt = g*z**(c-a-1)*(1-z)**(d-b-1)*((c-1)*(1-z)-(d-1)*z)
    # X, Y multiplied by 4000 h, after cancelling common endpoint zeros.
    X = 20*r*t
    Y = r*(r-2*m)*dt + (10*r-r*dm10+20*m)*t
    scale = 4000*h
    # X is nonnegative. Multiply 1-U by the positive 2(r-2m)*scale.
    return all(positive(2*(r-2*m)*(scale-V)-m*scale) for V in (X, Y, -Y))


if __name__ == "__main__":
    if positive(3-4*z) or positive((2*z-1)**2) or not positive((2*z-1)**2+1):
        raise ArithmeticError("sign control")
    count = 0
    for a, b, p, q in product(range(4, 9), range(4, 9), range(1, 10), range(1, 10)):
        key = a, b, a+p, b+q
        if eligible(*key):
            print(*key)
            count += 1
    print("SCREEN PASS", count, 2025-count)
