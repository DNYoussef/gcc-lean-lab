# Recovering geometry from a bill

## Start by specifying the observation

In the local model a delivery carries one bit to one receiver. The link
prices add, with no discount for shared hardware. There are two experiments.

- **Controlled loop.** The bit goes from A to B, on to C, then back to A.
  Record only the total. All three labels must be different.
- **Minimum broadcast.** Find the lowest cost to get a bit from A to B
  and C. Allow the schedule to use any sites as relays.

[Optimum.lean](Optimum.lean) shows why the distinction matters. Give
every distinct pair price one except a single pair whose price is between
one and two, and give self-delivery price zero. This is a metric. For any
source and two other readers, two unit links suffice. Each reader needs
its own incoming transmission from another site, so even a different
encoding or relay schedule cannot do better. All such minima are two.
Forcing a loop through the exceptional link distinguishes prices one and
two with totals three and four. This counterexample uses general metric
tables. It does not assert a planar realization or hide single-reader prices.

## Inverting five labels

[Loop.lean](Loop.lean) proves a local schedule realizes each loop bill.
Assume symmetric additive prices. Choose any two target labels A and B
and three more C, D and E. Read all ten unordered triples once.

1. Add ABC, ABD, ABE and CDE and double this subtotal.
2. Subtract the six remaining bills.
3. Divide by six. The result is the price of AB.

For instance, if all ten bills are 90 the estimate is 30. Any common
absolute error allowance of three per bill gives a guaranteed interval
from 23 to 37. Both endpoints can occur even if every triple on a larger
set is measured. Start with 30 on all distinct pairs. Perturb AB by
seven, each pair joining one of A and B to an outsider by minus two,
and each outsider pair by one. Either sign of the whole perturbation
works. Both tables are metrics and every triple remains within three of
90. The worst-case error factor is seven thirds for general metric
tables. Extra geometric assumptions or independent errors change the
question. Sharpness for planar Euclidean data is open in this work.

With four labels, even Euclidean rectangles of sizes 15 by 20 and
10 by 24 give 60 for every triangle. Their diagonals are 25 and 26.
Five is a worst-case site threshold for recovery from complete distinct
triples. No minimum number of tests for a particular target is claimed.

## What this means physically

[Combined.lean](Combined.lean) connects the existing perimeter definition
to each three-position bill. With at least five labels, the complete set of triangle perimeters
determines every sampled Euclidean pair distance. The proof neither chooses
a coordinate frame nor constructs the unobserved space between sites.

For directed prices read both orientations. Their average gives the
triangle bill of the pairwise average prices. With at least five labels
and matching diagonal entries, the only remaining freedom is to add the
receiver's clock shift and subtract the sender's. [Timing.lean](Timing.lean)
shows why. This freedom preserves every direct arrival threshold after
shifting the local time labels consistently. This is a recovery theorem
for sampled sites. General costs need not obey physical causality.

The calibrated distance conclusion additionally assumes reciprocal travel
at a shared known speed and constant clock offsets, as in MetricRecovery.
Routing restrictions, congestion, variable speeds or waiting overhead can
break that interpretation. A measured effective distance alone cannot
identify a spacetime metric, its dimension or its field equations.

## Perimeter beyond finite sets

[Compact.lean](Compact.lean) extends [Polygon.lean](Polygon.lean) to every
nonempty compact planar set using the supremum of inscribed convex polygon
perimeters. The proof constructs a finite internal net of radius r.
The width error is at most twice r in every direction. The total
perimeter shortfall is at most twice pi times r. For a convex body this
is the polygonal approximation definition of perimeter. For a nonconvex
set the formula concerns its hull and misses holes. No separate identity
with parametric arc length or Hausdorff measure is formalized here.

## Prior work and checks

- [Gottlieb's rank theorem, Theorem 2 in Grosu, Person and Szabo](https://page.mi.fu-berlin.de/szabo/PDF/inclusionmatrices.pdf#page=2)
  covers the underlying exact linear identifiability of pairs from triples.
- [Cauchy's projection formula](https://mathworld.wolfram.com/CauchysPerimeterFormula.html)
  is classical. The local proofs specify which perimeter is formalized.
- [Minguzzi on clock synchronization](https://www.dma.unifi.it/~minguzzi/salamanca.pdf)
  gives physical background on clock conventions and closed paths.
  The finite table proof is independent of relativistic field equations.

[Polygon](Polygon.md) supplies both perimeter bounds. The inverse calculation
uses `triangle_hull` in [Combined](Combined.lean), which derives the three-point
perimeter identity from `polygon_cauchy`. Neither
transmission-cost bound is needed. See [verification](README.md#verification).
