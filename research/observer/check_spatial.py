"""Independent finite examples for the spatial research modules."""
from itertools import product
from math import acos, cos, dist, fsum, isclose, log, pi, sin, sqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def width_integral(points, steps=16384):
    def width(angle):
        a, b = sin(angle), cos(angle)
        projections = [a*x+b*y for x,y in points]
        return max(projections)-min(projections)
    return pi/steps*fsum(width(pi*(i+0.5)/steps) for i in range(steps))


def geometry():
    # Explicit boundaries, independent of the angular integral.
    for hull, interior in [
        ([(1,1)], []),
        ([(3,4),(0,0)], [(1.5,2)]),
        ([(0,0),(10,0),(10,1),(0,1)], [(2,0.5)]),
        ([(0,0),(4,1),(5,4),(2,6),(-1,3)], [(2,2),(0,0)]),
    ]:
        perimeter = fsum(dist(x,y) for x,y in zip(hull, hull[1:]+hull[:1]))
        assert isclose(width_integral(hull+interior), perimeter, abs_tol=5e-7)
        assert perimeter/2 <= sum(dist(hull[0],p) for p in hull)+1e-12


def clocks():
    x = (0,2,5)
    offsets = (3,-2,1)
    time = {(i,j): abs(x[i]-x[j])/2+offsets[j]-offsets[i]
            for i,j in product(range(3), repeat=2)}
    price = {(i,j): 4*abs(x[i]-x[j]) for i,j in time}
    assert time[0,1] < 0
    for i,j in time:
        d = (time[i,j]+time[j,i])/2
        assert (time[i,j]-time[j,i])/2 == offsets[j]-offsets[i]
        for speed in (1,2,10):
            assert (8/speed)*(speed*d) == price[i,j]
    def balanced(t):
        return t[0,1]+t[1,2]+t[2,0] == t[0,2]+t[2,1]+t[1,0]
    assert balanced(time)
    altered = time.copy()
    altered[0,1] += 0.25
    altered[1,0] -= 0.25
    assert not balanced(altered)
    assert time[0,1]+time[1,0] == altered[0,1]+altered[1,0]


def curvature():
    corners = [(0,0),(1,0),(1,1),(0,1)]
    equator = [(1,0),(0,1),(-1,0),(0,-1)]
    scale = 1 + (3*sqrt(2)-4)
    radii = []
    offsets = (0, 0.9, -1, 0.7)
    for i,j in product(range(4), repeat=2):
        a,b = corners[i],corners[j]
        routed = sum(abs(u-v) for u,v in zip(a,b))
        arc = 2*acos(sum(u*v for u,v in zip(equator[i],equator[j])))/pi
        assert isclose(routed,arc)
        flat = scale*dist(a,b)
        stamp = (flat+arc)/2+offsets[j]-offsets[i]
        radii.append(max(abs(stamp-(d+offsets[j]-offsets[i])) for d in (flat,arc)))
    assert isclose(max(radii),(3*sqrt(2)-4)/2)
    assert max(radii) > 0.12


def quantum():
    # Any deterministic one-bit decoder guesses at most two of four labels.
    best = max(sum(decoder[encoder[x]] == x for x in range(4))
               for encoder in product(range(2), repeat=4)
               for decoder in product(range(4), repeat=2))
    assert best == 2
    # A joint Bell readout after transferring one half of a real pair.
    states = []
    for flip,sign in product(range(2), repeat=2):
        column = [(-1)**(sign*j)/sqrt(2) if i == (j ^ flip) else 0
                  for i,j in product(range(2), repeat=2)]
        states.append(column)
        for j,k in product(range(2),repeat=2):
            marginal = sum(column[2*i+j]*column[2*i+k] for i in range(2))
            assert isclose(marginal,0.5*(j==k),abs_tol=1e-14)
    for u,v in product(states,repeat=2):
        assert isclose(sum(a*b for a,b in zip(u,v))**2, float(u==v), abs_tol=1e-14)


def energy():
    # Two parallel branches of 2 and 6 ohms. One-second pulses.
    r = 1/(1/2+1/6)
    current = 2
    drop = current*r
    joules = drop**2/2+drop**2/6
    assert joules == r*current**2
    assert joules/4 == r*(current/2)**2
    # Positive-temperature Gibbs bath with levels 0 and log(3), kT=1.
    p,q = (0.75,0.25),(0.5,0.5)
    def entropy(law):
        return -fsum(v*log(v) for v in law)
    heat = (q[1]-p[1])*log(3)
    gap = heat-(entropy(q)-entropy(p))
    assert gap > 0 and isclose(gap,fsum(v*log(v/u) for u,v in zip(p,q)))
    # The retained bit predicts an exact copy. An independent fair bit
    # has the same marginal distribution but leaves log(2) uncertainty.
    def conditional(joint):
        retained = [fsum(row) for row in joint]
        return entropy([v for row in joint for v in row if v]) - entropy(retained)
    copy = ((q[0],0),(0,q[1]))
    independent = [[x*y for y in q] for x in q]
    assert isclose(conditional(copy),0,abs_tol=1e-14)
    assert isclose(conditional(independent),log(2))


if __name__ == "__main__":
    for case in (geometry, clocks, curvature, quantum, energy):
        case()
        print(case.__name__, "passed")
    print("EXAMPLES_CHECKED")
