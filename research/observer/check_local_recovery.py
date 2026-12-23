"""Numerical checks of the local recovery examples. Only the standard library is needed."""
from fractions import Fraction as F
from itertools import product
from math import log

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def fisher(p, d):
    return sum(v*v/x for x, v in zip(p, d))


def merge(p):
    return p[0], p[1]+p[2]


def detectors():
    errors = []
    for i in range(-20, 21):
        t = F(i, 20)
        x, y = (2+t)/4, (2+t*t)/4
        assert 4*x-2 == t
        true = [(1-x)*(1-y), (1-x)*y, x*(1-y), x*y]
        fake = [(1-x)*F(3,8), (1-x)*F(5,8), x*F(3,8), x*F(5,8)]
        errors.append(sum(abs(a-b) for a,b in zip(true, fake))/2)
        if not i:
            assert fisher(true, [F(-1,8)]*2+[F(1,8)]*2) == F(1,4)
            assert fisher([x, 1-x], [F(1,4), -F(1,4)]) == F(1,4)
    assert max(errors) == F(1,8)
    # Every rule on one retained bit has zero midpoint defect.
    for a,b in product([0, F(1,4), F(1,2), 1], repeat=2):
        simulated = [a*(1-x)+b*x for x in (F(1,4),F(1,2),F(3,4))]
        assert simulated[0]+simulated[2] == 2*simulated[1]
        assert max(abs(z-y) for z,y in zip(simulated, [F(3,4),F(1,2),F(3,4)])) >= F(1,8)


def geometry():
    p = F(1,2), F(1,6), F(1,3)
    for tangent, before, after in [((-1,F(1,3),F(2,3)),4,4), ((0,1,-1),9,0)]:
        assert fisher(p, tangent) == before
        assert fisher(merge(p), merge(tangent)) == after
    # Two sampling rates on one straight path share a reverse map.
    for i in range(-10,11):
        u = F(1,2)+F(i,40 if i<0 else 30)
        full = (1-u,u/3,2*u/3)
        a,b = merge(full)
        assert (a,b/3,2*b/3) == full


def topology():
    for flip, expected in [(0,2),(1,0)]:
        solutions = [(a,b,c) for a,b,c in product([0,1],repeat=3)
                     if a == b == c and a == (c ^ flip)]
        assert len(solutions) == expected


def conservation():
    for c in range(-5,6):
        assert c*c == (-c)**2
        s0, s1 = c*c, (1+c)**2
        assert F(s1-s0-1,2) == c


def entropy():
    p = (F(3,4),F(1,4),0)
    q = (F(21,32),F(9,32),F(1,16))

    def kl(a,b):
        return sum(float(x)*log(x/y) for x,y in zip(a,b) if x)

    x,y = merge(p)
    rebuilt = (x,y*q[1]/(1-q[0]),y*q[2]/(1-q[0]))
    assert rebuilt[2] == F(1,22)
    gap = kl(p,q)-kl(merge(p),merge(q))
    assert abs(gap-kl(p,rebuilt)) < 1e-14 and gap >= 1/242


def quantum():
    for i,j in product(range(11),repeat=2):
        v,w = F(i,10), F(j,10)
        a,b = (0,(w-v)/(2-v)) if v<=w else ((v-w)/(2*v),)*2
        errors = []
        for excited in (False,True):
            def law(t):
                return [(1+t)/4,0,F(1,2),(1-t)/4] if excited else [F(1,4)]*4
            output = law(v)
            delta = output[3]*b-output[0]*a
            output[0] += delta
            output[3] -= delta
            errors.append(sum(abs(x-y) for x,y in zip(output,law(w)))/2)
        assert max(errors) == max(0,(w-v)/(4*(2-v)))
        if i == 5 and j == 10:
            assert max(errors) == F(1,12) > F(1,16)


def cross_recovery():
    # Relative entropy of the excitation distribution against uniform vacuum.
    def contrast(v):
        p = [(1+v)/4, 0, F(1,2), (1-v)/4]
        return sum(float(x)*log(float(4*x)) for x in p if x)

    for i in range(21):
        for j in range(i, 21):
            v,w = F(i,20), F(j,20)
            assert contrast(w)-contrast(v) >= 2*((w-v)/4)**2
    assert contrast(1)-contrast(F(1,2)) >= F(1,32)

    # Opposite shifts around the negative midpoint attain the bound.
    for a,b in [(0,1), (-2,5), (1,F(101,100))]:
        d = F(2,5)
        x,y = (d-a-b)/2, (-d-a-b)/2
        gaps = [abs((x+c)**2-(y+c)**2) for c in
                (a+(b-a)*F(i,10) for i in range(11))]
        assert max(gaps) == (b-a)*d == gaps[0] == gaps[-1]
        assert gaps[5] == 0 and x != y


def triangle():
    # A lost packet is identified. Every projection of two packets must
    # be injective on the answers left by a single shared record.
    def readable(words):
        return all(len({(w[i],w[j]) for w in words}) == len(words)
                   for i,j in [(0,1),(0,2),(1,2)])

    for k in range(5):
        words = [(a,b,a^b) for a,b in product(range(2**k), repeat=2)]
        assert readable(words)
    assert not readable([(a,b,0) for a,b in product(range(2),repeat=2)])
    # Exhaust every possible set of five binary triples.
    from itertools import combinations
    assert not any(readable(s) for s in combinations(product(range(2),repeat=3),5))
    # One example in a catalogue of 1,024. If the encoder cannot see
    # the pair, two one-bit packets have only four possible codes.
    pair = (73, 1001)
    for bit in [0,1]:
        a,b,c = bit,0,bit
        assert pair[a] == pair[b^c] == pair[c] == pair[bit]
    assert 2**2 < 1024 == 2**10


def rectangle():
    # Clockwise from top left. Placing correlated copies is free here.
    lengths = (10, 1, 10, 1)
    for answer in (0, 1):
        edges = ((), (answer,), (), (answer,))
        for corner in range(4):
            assert edges[corner-1] + edges[corner] == (answer,)
        cost = sum(length*len(packet) for length,packet in zip(lengths,edges))
        assert cost == 2 < sum(lengths)/2 == 11


if __name__ == "__main__":
    for check in (detectors, geometry, topology, conservation, entropy, quantum, cross_recovery, triangle, rectangle):
        check()
        print(check.__name__, "passed")
    print("EXAMPLES_CHECKED")
