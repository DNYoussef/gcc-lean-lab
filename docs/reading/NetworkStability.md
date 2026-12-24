# Can one weak link tell you whether a network is stable?

A link can have positive coupling and still contribute negative curvature.
Can the rest of the network resist a movement that separates its endpoints?
Send one unit of current between them through the positive curvature weights.
The voltage drop is their effective resistance. It accounts for every
alternative route. These examples make no claim of priority.

## Two links can exploit the same movement

Take six oscillators equally spaced around a ring, numbered 0 through 5.
Couple neighbors with strength 2. Connect 0 to 3 and 1 to 4 with strength 3/5.
Neighbor pulls cancel and opposite points exert zero pull. At this equilibrium
each link's contribution to curvature is its strength times the cosine of the
phase difference, times the squared difference in the proposed movements.
That gives weight 1 around the ring and **negative 3/5** across each chord.
The original couplings are all positive.

For one chord, resistance in the ring is 3/2. Two paths of length three
share the current equally. Resistance also gives the largest squared drop
per unit of ring energy, since the unit-current voltage pattern attains
that ratio and Cauchy-Schwarz bounds every other pattern by it. One chord
can therefore cancel at most 9/10 of the energy.

Now move the six phases in the proportions **1, 1, 0, -1, -1, 0**.
Four ring edges change by one unit each. Both chords change by two.
Counting each edge once gives 4 minus 24/5, or **-4/5**. This rules out
a local energy minimum. The [second](../../parts/kuramoto/Kur/Stability.lean#L80-L82)
theorem supplies the necessary condition. The definitions of
[energy and stability](../../parts/kuramoto/Kur/Stability.lean#L58-L66) use ordered pairs.
For this symmetric coupling matrix, each edge contributes twice, so the
curvature in that convention is -8/5.

The [joint test](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/negative-edge-stability/joint-kuramoto-threshold.md?plain=1#L6-L14)
explains why. Current across either chord's endpoints in the ring produces
a drop of 3/2 there and 1/2 across the other pair. Thus the two-by-two
table of drops amplifies equal inputs by 2 and opposite inputs by 1.
Multiplying by 3/5 gives a largest factor of 6/5. Equal chord strengths
can reach 1/2 together before curvature turns negative, versus 2/3 alone.
Equality allows a flat direction. For more chords the proposed test uses
the whole weighted table. Checking pairs in isolation would need a separate
justification.

## A fixed population can change the comparison

Start afresh with all positive links. Wrap a four-by-four square grid around
both ways and give every edge weight one. Here the question is how much
energy it costs to sustain variation across a population. The resistance
diameter takes the largest resistance over pairs. The spectral gap takes
the smallest energy per unit of population variance over nonconstant
patterns.

The [positive_infimum](../../parts/discovery/Discovery/SharpRate.lean#L347-L351)
result lets the population law vary even when every site must have positive
weight. Its sharp dissipation-to-entropy ratio is 8 divided by the resistance
diameter. The [periodic grid calculation](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/research/torus-resistance/resistance-and-spectral-gap.md?plain=1#L4-L18)
compares this with twice the gap for a specified law, a ceiling for that
law. These two numbers need not coincide.

* With equal population at all 16 sites, the smallest nonzero Laplacian
  eigenvalue is 2. Population variance averages the squared deviations
  while energy sums over edges. The gap is therefore 16 times 2, or 32.
* The largest resistance is 2/3, attained by sites two steps apart in
  both directions. So the comparison is 12 against 64, a ratio of **3/16**.
  This does not establish that the fixed-law entropy rate equals 64.
* Give a quarter of the population uniform spread and split the remaining
  three quarters equally between that farthest pair. The same grid now
  gives a ratio of **at least 3/4**. Hold the pair at voltages 1 and 0.
  The minimum-energy pattern costs 3/2. The pair alone contributes at least
  three quarters of 1/4 to the variance, so the gap is at most 8.

The full pattern gives a sharper bound. Each endpoint gets mass 25/64
and each remaining site gets 1/64. The mean voltage is 1/2. Besides the
two endpoints, eight sites differ from the mean by 1/8 and six sit at it.
The variance is 101/512. This pattern shows that the gap is at most
768/101 and the ratio is at least **101/128**. A different pattern might
give a tighter bound.

Both linked research notes describe theorem targets. The small calculations
below check the examples. They do not formalize the general joint criterion
or the large-grid asymptotics.

## Replay with Python 3

Run with assertions enabled. The first check reconstructs the currents.
The second uses the grid note's Fourier formula. A quarter turn repeated
zero, one, two or three times gives squared distance from the starting
point of 0, 2, 4 or 2. The two coordinate contributions add for the
Laplacian. For a pair of sites the phase advance instead depends on the
displacement. Translation symmetry lets one site stay at the origin.

The last check builds the unit-drop voltage from the two resistance
profiles. To verify that it minimizes energy, check the two endpoint
values and zero net current at every other site. Any change that fixes
the endpoints then adds just the energy of that change. The cross term
vanishes because it pairs each change with the net current there.

```python
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

v = [F(x, 2) for x in (3, 2, 1, 0, 1, 2)]
w = v[-1:] + v[:-1]
def current(p):
    return [2*p[i] - p[i-1] - p[(i+1)%6] for i in range(6)]

assert current(v) == [1, 0, 0, -1, 0, 0]
assert current(w) == [0, 1, 0, 0, -1, 0]
assert [(p[0]-p[3], p[1]-p[4]) for p in (v, w)] == [
    (F(3, 2), F(1, 2)), (F(1, 2), F(3, 2))]
p = [a+b-F(3, 2) for a, b in zip(v, w)]
energy = sum((p[i]-p[i-1])**2 for i in range(6))
signed = energy - F(3, 5)*sum((p[i]-p[i+3])**2 for i in (0, 1))
assert F(3, 5)*F(3, 2) < 1 and signed == F(-4, 5)

q = (0, 2, 4, 2)
sites = list(product(range(4), repeat=2))
modes = {(i, j): q[i]+q[j] for i, j in sites if i or j}
res = {(x, y): sum(F(q[(i*x+j*y)%4], 16*value)
                   for (i, j), value in modes.items()) for x, y in sites}
diameter = max(res.values())
gap = 16*min(modes.values())
assert diameter == res[2, 2] == F(2, 3)
assert 4/(diameter*gap) == F(3, 16)

pair = ((0, 0), (2, 2))
h = {(x, y): (diameter + res[(x-2)%4, (y-2)%4] - res[x, y])/(2*diameter)
     for x, y in sites}
assert (h[pair[0]], h[pair[1]]) == (1, 0)
for x, y in sites:
    if (x, y) not in pair:
        assert 4*h[x, y] == (h[(x-1)%4, y] + h[(x+1)%4, y]
                             + h[x, (y-1)%4] + h[x, (y+1)%4])
cost = sum((h[x, y]-h[(x+1)%4, y])**2 + (h[x, y]-h[x, (y+1)%4])**2
           for x, y in sites)
law = {z: F(1, 64) + (F(3, 8) if z in pair else 0) for z in sites}
assert sum(law.values()) == 1 and min(law.values()) > 0
mean = sum(law[z]*h[z] for z in sites)
var = sum(law[z]*(h[z]-mean)**2 for z in sites)
assert cost == 1/diameter == F(3, 2) and mean == F(1, 2)
assert var == F(101, 512)
assert cost/var == F(768, 101) < 8
assert 4*var/(diameter*cost) == F(101, 128) > F(3, 4)
print("NETWORK_CHECKED", signed, diameter, gap)
```

Expect `NETWORK_CHECKED -4/5 2/3 32`. As controls, require nonnegative
signed energy in place of the negative result, or remove the factor 16
from the gap. The second mistake would give a ratio of 3, exceeding
the general upper bound of 1. To test the mixed law, replace it with
equal masses of 1/16. To test the voltage, set h[0, 1] to 1/2 before the
current check. Each change separately fails an assertion.
