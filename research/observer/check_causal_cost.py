"""Independent one-bit broadcast checks. Run python check_causal_cost.py with Python 3.8+ and assertions enabled."""
from heapq import heappop, heappush
from itertools import permutations, product
from math import dist, inf, isclose, sqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


CORNERS = [(0, 0), (0, 1), (10, 0), (10, 1)]
OFFSET = sqrt(3)/6
SITES = CORNERS + [(OFFSET, 0.5), (10-OFFSET, 0.5)]


def minimum(points, readers):
    """Search states of informed sites. Each call starts with only site 0.

    For two possible inputs a bit either separates them or is constant.
    A useful event thus goes from an informed site to an uninformed one.
    No restriction to a prescribed tree or order is needed.
    """
    if not points:
        raise ValueError("site 0 is required")
    target = 0
    for v in readers:
        if not 0 <= v < len(points):
            raise ValueError("unknown reader")
        target |= 1 << v
    best = {1: 0.0}
    queue = [(0.0, 1)]
    while queue:
        price, mask = heappop(queue)
        if price != best[mask]:
            continue
        if mask & target == target:
            return price
        for u, v in product(range(len(points)), repeat=2):
            if mask & (1 << u) and not mask & (1 << v):
                new = mask | (1 << v)
                total = price + dist(points[u], points[v])
                if total < best.get(new, inf):
                    best[new] = total
                    heappush(queue, (total, new))
    raise ValueError("unreachable target")


def simulate(points, edges):
    """Send a bit through a first-delivery tree listed in topological order."""
    if not points:
        raise ValueError("site 0 is required")
    ready = {0: 0.0}
    price = 0.0
    for u, v in edges:
        if not (0 <= u < len(points) and 0 <= v < len(points)):
            raise ValueError("unknown site")
        if v in ready:
            raise ValueError("duplicate delivery")
        if u not in ready:
            raise ValueError("uninformed sender")
        length = dist(points[u], points[v])
        price += length
        ready[v] = ready[u] + length
    for v, time in ready.items():
        assert time + 1e-12 >= dist(points[0], points[v])
    return price, ready


def timed_minimum(deadline):
    """Enumerate causal first deliveries on the four sites for a single bit."""
    best = inf
    for order in permutations(range(1,4)):
        sites = (0,) + order
        for parents in product(sites[:1], sites[:2], sites[:3]):
            cost, times = simulate(CORNERS, zip(parents, order))
            if max(times.values()) <= deadline:
                best = min(cost, best)
    return best


def checks():
    assert minimum(CORNERS, [1,1]) == minimum(CORNERS, [1]) == 1
    for points, readers in [([], []), (CORNERS, [-1]), (CORNERS, [4])]:
        try:
            minimum(points, readers)
        except ValueError:
            continue
        raise AssertionError("invalid placement accepted")
    for v in range(len(SITES)):
        assert isclose(minimum(SITES, [v]), dist(SITES[0], SITES[v]))

    # Claiming the old free copies as a causal protocol fails.
    try:
        simulate(CORNERS, [(0,1), (2,3)])
    except ValueError as exc:
        assert str(exc) == "uninformed sender"
    else:
        raise AssertionError("disconnected copy accepted")

    for points, edges in [([], []), (CORNERS, [(0, -1)]), (CORNERS, [(0, 4)]),
                          (CORNERS, [(0, 2), (2, 3), (0, 3)]), (CORNERS, [(0, 0)])]:
        try:
            simulate(points, edges)
        except ValueError:
            continue
        raise AssertionError("invalid first-delivery tree accepted")

    plain, time = simulate(CORNERS, [(0,1), (0,2), (2,3)])
    assert plain == minimum(CORNERS, range(4)) == 12
    assert max(time.values()) == 11

    relay, arrivals = simulate(SITES, [(0,4), (4,1), (4,5), (5,2), (5,3)])
    assert isclose(relay, 10+sqrt(3))
    assert isclose(relay, minimum(SITES, range(4)))
    assert 11 < relay < plain
    assert isclose(max(arrivals.values()), 10+sqrt(3)/3)
    # The direct star finishes sooner but uses more bit-distance.
    star, times = simulate(CORNERS, [(0,1), (0,2), (0,3)])
    assert star > plain and max(times.values()) < max(arrivals.values())
    assert timed_minimum(10) == inf
    assert isclose(timed_minimum(sqrt(101)), star)
    assert isclose(timed_minimum(11-1e-8), star)
    assert timed_minimum(11) == plain
    print("four corners", plain, "six sites", relay, "direct star", star)
    print("completion times", max(time.values()), max(arrivals.values()), max(times.values()))

    # The elementary shape predictions include a square and a long strip.
    for width, height in [(1,1), (3,2), (50,1)]:
        rectangle = [(x,y) for x in (0,width) for y in (0,height)]
        assert minimum(rectangle, range(4)) == width + 2*height
    print("EXAMPLES_CHECKED")


if __name__ == "__main__":
    checks()
