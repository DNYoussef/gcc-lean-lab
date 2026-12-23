# Three claims from Synergetics and A Fuller Explanation, and two physical assumptions

The original ledger leaves these three entries unmapped. The models
below specify what is being counted, what an observer knows and what
must be supplied by a material or physical theory. They retain that
historical classification.

## Free edges and the missing half turns

Synergetics 1, section 224.40 (syn1_02-C26), proposes a 360-degree
deficit for a half-system. The surrounding discussion mentions joining
open edges. It does not identify monovalent bonds with a polygonal disk.
Here we test the disk interpretation.

[HalfAndLoad](HalfAndLoad.lean) counts every interior edge twice and
every rim edge once in the polygon side totals. Assuming ordinary planar
polygon angle sums and disk Euler characteristic, the raw face angles
fall short of 360 degrees per vertex by **360 degrees plus 180 degrees
per rim edge**. For a simple rim the edge and vertex counts agree.

Charge 360 degrees to an interior vertex and 180 to a rim vertex. With
that convention the deficit is exactly 360 degrees. With full charges
everywhere, the uncorrected claim would require zero rim edges.

| Cap | Sum of face angles | Rim edges | Raw deficit | Corrected deficit |
|---|---:|---:|---:|---:|
| Three triangular faces of a tetrahedron | 540 | 3 | 900 | 360 |
| Four triangular faces of an octahedron | 720 | 4 | 1080 | 360 |

Gluing two copies along a simple rim counts the rim vertices once.
The old [closed-surface theorem](../../parts/synergetics/Synergetics/Boundary.lean)
then gives 720 degrees. This is an incidence calculation. An embedding
or a chemical interpretation of a bond would require further evidence.

## Why 36 is a tempting answer

A Fuller Explanation, chapter 13, pages 200 to 203 (explainer_03-C28),
describes a square equator with a shorter polar axis. Each of eight
octants holds a Mite. The text proposes four arrangements for each of
nine possible numbers of positive signs. We retain just one sign per
position and allow all 256 assignments. We omit any internal orientation
beyond this sign.

[CouplerSigns](CouplerSigns.lean) reads the two square layers in the
same cyclic order seen from above. The generators for proper rotations
are simultaneous quarter turns and a horizontal half turn that swaps
layers and reverses their order. A reflection through the equator swaps
layers without reversing their order. The treatment of the sign matters.

| Listed transformations | Least codes |
|---|---:|
| Keep all eight positions labelled | 256 |
| Proper rotations of the two layers | 43 |
| Also allow reflection, keeping signs attached | 34 |
| Also allow reflection, reversing all signs on reflection | 26 |
| Instead allow cyclic shifts of one eight-position ring | 36 |

Lean counts codes no greater than every entry on their list of images.
Reading these counts as numbers of classes requires a separate argument
that the lists give the complete orbits. The two-layer model preserves
the short axis. An eight-cycle mixes the layers differently. Neither
calculation classifies the isometries of a physical Mite assembly.

| Positive signs | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Proper rotations | 1 | 1 | 6 | 7 | 13 | 7 | 6 | 1 | 1 |
| Also reflect with signs attached | 1 | 1 | 5 | 5 | 10 | 5 | 5 | 1 | 1 |
| Eight-cycle | 1 | 1 | 4 | 7 | 10 | 7 | 4 | 1 | 1 |

Even the ring fails the four-per-group claim. All-positive signs alone
give a counterexample. Additional internal labels could change the count.
No conclusion about isotopes or energy transport follows.

By [the capacity theorem](Belief.lean), 43 least-code labels require
six bits at fixed length. If both parties know the positive count, the
largest group has 13 labels and requires four bits. The bounds are sharp
because 32 < 43 <= 64 and 8 < 13 <= 16. Interpreting these as rotation
class costs requires complete orbits as explained above. The bits
encode a label. A sensor would also have to determine it.

## Which weight increases eightfold?

Synergetics 1, section 723.06 (syn1_07-C37), discusses carrying the
weight of added material. [HalfAndLoad](HalfAndLoad.lean) models a
fixed-length member with load capacity proportional to mass. A positive
payload and the member's own load are both multiplied by the requested
safety factor. The self-load per mass is nonnegative.

Subtract the factored self-load per mass from capacity per mass.
When this margin is positive, the minimum mass equals the factored
payload divided by the margin. At zero or negative margin no nonnegative
mass suffices. This is an idealized static strength law. Buckling,
fatigue, joints and changing geometry are outside it.

- At zero self-load, doubling the factor doubles total mass.
  Going from factor two to four triples excess mass above the factor-one
  baseline. At zero self-load, reducing four to two saves half the total.
- Doubling a feasible factor gives eight times the total mass exactly
  when the initial factored self-load per mass is three sevenths of the
  capacity per mass and the doubled factor remains feasible.
- Going from two to four gives eight times the **excess** exactly when
  self-load per mass is five twenty-sixths of capacity per mass. Here
  total mass grows by a factor of sixteen thirds. Returning to two saves
  thirteen sixteenths of the larger total.

The repeated eightfold rule fails as a general law. The quartering or
quadrupling of inefficiency still needs an independent definition.
These are mathematical examples, not guidance for sizing a structure.

## Two tests of the physical assumptions

[PhysicalInputs](../observer/PhysicalInputs.lean) extends the earlier
[reconstruction results](../observer/RECONSTRUCTION.md).

**Qubit tests.** Assume three coordinates and Euclidean radial symmetry
of feasibility. Require a feasible unit test, an upper bound of one on
the first coordinate and closure under fair mixtures. The ball follows.
Every feasible test can be moved to the first axis at its radius. For
the converse, two unit tests with opposite transverse components have
any desired axial midpoint inside the ball. The previous conditional
Born rule now applies given the central probability, nonnegativity and
fair mixing of the responses. A cube satisfies the cap, unit test and
midpoint conditions while admitting an edge midpoint outside the ball.

The Euclidean norm and dimension are inputs. Deriving the test domain
from symmetry is weaker than deriving this symmetry or selecting the
dimension. Compare [the role of composite systems and dynamics](https://arxiv.org/abs/1111.4060)
and [the reconstruction using purification](https://arxiv.org/abs/1011.6451).

**Gravity.** Given the nine local balances, a proposed constant term
works everywhere exactly when it equals the same local scalar at every
site. Compute this scalar from the curvature half trace minus the
time-axis discrepancy between curvature and scaled matter. This test
requires trace and time data beyond the balances.

The obstruction is sharp. Arbitrary site-dependent multiples of the
metric with zero matter pass all nine balances, yet a single constant
works only for a constant multiplier. Two sites with multipliers zero
and one already fail. The example uses abstract pointwise forms. It
does not assert that such data arise from a smooth metric satisfying
the Bianchi identity. [Jacobson's argument](https://arxiv.org/abs/gr-qc/9504004)
uses physical assumptions about entropy, area and heat flow.

These results isolate additional assumptions. They establish neither
scientific priority nor a derivation of fundamental physics from
information alone.
