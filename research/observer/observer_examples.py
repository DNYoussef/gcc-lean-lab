"""Independent numerical examples for the finite observer results. Run with Python 3."""
from fractions import Fraction as F
from itertools import product
from math import exp, isclose, log, sqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def close(x, y):
    assert isclose(x, y, rel_tol=1e-10, abs_tol=1e-12), (x, y)


def kl(p, q):
    close(sum(p), 1)
    close(sum(q), 1)
    assert len(p) == len(q) and min(p) >= 0 and min(q) >= 0
    if any(x > 0 and y == 0 for x, y in zip(p, q)):
        return float("inf")
    return sum(x * (log(x) - log(y)) for x, y in zip(p, q) if x)


def entropy(p):
    return -sum(x*log(x) for x in p if x)


def joint(p, k):
    return [x*y for x, row in zip(p, k) for y in row]


def casini():
    assert kl([1, 0], [0, 1]) == float("inf")
    close(kl([1, 0], [1, 0]), 0)
    p, q = [.75, .25], [.5, .5]
    k, changed = [[.5, .5], [1, 0]], [[.5, .5], [.5, .5]]
    a, b, c = joint(p, k), joint(q, k), joint(q, changed)
    close(kl(a, b), kl(p, q))
    close(kl(a, c)-kl(p, q), log(2)/4)
    close(entropy(a)-entropy(b)-entropy(p)+entropy(q), log(2)/4)
    # A pure state read in the unbiased basis has a uniform diagonal.
    eig, diag = [1, 0], [.5, .5]
    ref = [.75, .25]
    spectral = -sum(x*log(y) for x, y in zip(diag, ref))-entropy(eig)
    close(spectral-kl(diag, ref), log(2))
    for t in [-.49, -.1, 0, .1, .49]:
        assert -1e-14 <= kl([.5+t, .5-t], q) <= 4*t*t+1e-14


def flags():
    def record(p):
        return [F(3,4)-F(3,16)*p, F(1,4)+p/16, p/8]

    def merge(v):
        return [v[0], v[1]+v[2]]

    def fisher(v, d):
        return sum(y*y/x for x, y in zip(v, d))

    r = record(F(1,2))
    slope = [-F(3,16), F(1,16), F(1,8)]
    assert fisher(r, slope) == F(20,63)
    assert fisher(merge(r), merge(slope)) == F(12,77)
    flag = fisher([1-r[2], r[2]], [-slope[2], slope[2]])
    assert flag == F(4,15) and flag/fisher(r, slope) == F(21,25)
    for i in range(101):
        full = record(F(i,100))
        a, b = merge(full)
        rebuilt = [a, b*r[1]/(1-r[0]), b*r[2]/(1-r[0])]
        gap = kl(full, r)-kl([a,b], merge(r))
        close(gap, kl(full, rebuilt))
        tv = sum(abs(x-y) for x,y in zip(full, rebuilt))/2
        assert tv*tv <= gap+1e-14
        if i in (0, 100):
            assert tv == F(1,22) and gap > 0


def coherence():
    # Direct eigenvalues of the real even block plus two odd diagonal entries.
    for i,j,k in product(range(10,21), range(21), range(11)):
        t,u,v = i/20,j/20,k/10
        q = 1-t
        a,b = t*u,q*(1-u)
        block0,block1 = (1-u)*t-t*t, u*q-q*q
        off = -v*sqrt(t*q*u*(1-u))
        rad = sqrt((block0-block1)**2+4*off*off)
        eig = [(block0+block1+sign*rad)/2 for sign in [-1,1]]
        eig.extend([-t*q,u*t+(1-u)*q-t*q])
        gap = sum(max(x,0) for x in eig)
        close(gap, (a+b+sqrt((a-b)**2+4*v*v*a*b))/2)
        if j == 20:
            close(gap,t)
        if i == j == 10:
            close((1+gap)/2, (5+v)/8)


def horizon():
    r, s = 2.02, 2.08

    def loss(m, radius, k):
        return 1/(2+exp(k*sqrt(1-2*m/radius)))

    def mass(a, b):
        ratio = (log(1/a-2)/log(1/b-2))**2
        return (1-ratio)/(2*(1/r-ratio/s))

    a,b = loss(1,r,5), loss(1,s,5)
    close(mass(a,b),1)
    eps = .0001
    low,high = mass(a-eps,b+eps),mass(a+eps,b-eps)
    assert .9999342 < low < .9999343 and 1.0000652 < high < 1.0000653
    for m in [1,.995]:
        for radius in [r,s]:
            assert abs(loss(m,radius,.001)-1/3) <= eps
    print("Mass interval",low,high)


def diamond():
    unit = [(1,0,0,0)]
    for i in range(3):
        for sign in [-1,1]:
            unit.append((F(5,3), *(F(4*sign,3) if i==j else 0 for j in range(3))))
    unit.extend([(3,2,2,0),(3,2,0,2),(3,0,2,2)])
    rows = []
    for x in unit:
        assert x[0]**2-sum(t*t for t in x[1:]) == 1
        rows.append([F(x[i]*x[j]) for i in range(4) for j in range(i,4)])
    for j in range(10):
        pivot = next(i for i in range(j,10) if rows[i][j])
        rows[j],rows[pivot] = rows[pivot],rows[j]
        for i in range(j+1,10):
            f = rows[i][j]/rows[j][j]
            rows[i] = [u-f*v for u,v in zip(rows[i],rows[j])]


if __name__ == "__main__":
    for check in [casini, flags, coherence, horizon, diamond]:
        check()
        print(check.__name__, "passed")
    print("EXAMPLES_CHECKED")
