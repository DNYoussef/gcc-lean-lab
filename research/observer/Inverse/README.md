# How much geometry does a bill reveal?

A controlled transmission can settle a question that every cheapest
broadcast to two readers leaves open. The gain depends on the measurement protocol.
All examples below are mathematical. There is no experimental dataset.

[Recovering geometry from a bill](Recovery.md) gives the five-label formula,
its clock interpretation and the compact perimeter result.
[Finite polygon perimeter](Polygon.md) explains how the side sum enters.

## 1. The price of learning one link

The source A must deliver one bit to B and C, all distinct. Every
nontrivial link costs one except the known undirected pair AB. Its price
is one of two specified values between one and two. All slot endpoints
are fixed before the experiment. The observer sees one total bill.

[Optimum](Optimum.lean) proves that the cheapest broadcast always costs
two. [Price](Price.lean) counts how many times a schedule uses AB in
either direction. Each such use increases the gap between the two
possible bills by the price difference. With a single bounded additive
error on the total, the gap must strictly exceed twice the error allowance.
Equality still permits a common reading.

To get the least number of uses, divide twice the allowance by the
price gap, round down, then add one. In the higher-price case the
minimum standalone cost is this count times the higher price. If the
experiment replaces a required broadcast, the minimum surcharge is one
unit less. Any schedule must also deliver to C. Send one slot to C and
the required number to B. This attains both the delivery and inference
goals. The lower bound allows any number of relay slots and local bit
encodings. See threshold, count_iff, standalone and broadcast.

| Candidate prices | Total error | Required AB uses | Standalone worst bill | Worst surcharge over two |
| --- | ---: | ---: | ---: | ---: |
| 1 and 2 | 0 | 1 | 2 | 1 |
| 1 and 2 | 0.5 | 2 | 4 | 3 |

[Consequences.half_unit](Consequences.lean) checks the second row. The
replacement bills are three or five. A budget that has already been
spent cannot be credited against a new standalone probe. If the error
allowance grows with every AB use, repetition cannot resolve a gap at
most twice the per-use allowance. See Price.per_use. Discovering which
link is exceptional, estimating an arbitrary continuous price, adaptive
probes and random measurement errors are separate problems.

## 2. Intrinsic geometry and its limits

[Loop](Loop.lean) recovers an individual pair from ten triangle totals on
five distinct labels, under symmetric additive pricing. Given such a
choice for each pair, [Consequences.loop_near](Consequences.lean)
turns a uniform error on the bills into a pairwise error bound of seven
thirds as much. The diagonal is set to zero. The chosen estimates do not
have to satisfy the triangle inequality.

[Intrinsic](Intrinsic.lean) transfers the resulting bounds to the sampled
metric. A Rips simplex is a set whose pairwise distances are at most the
chosen threshold. A uniform pair error moves the sufficient threshold
by at most that error. A gap on either side can certify the entire
complex at the original scale. The four-point hyperbolicity bound moves
by at most twice the pair error, and four_sharp exhibits equality.
Packing counts bracket the number of half-radius balls needed to cover
a given ball. This is a local test at a stated center and scale.

[HiddenShape](HiddenShape.lean) compares five labels with AB priced at
one or two. All three-site broadcast minima remain two. At A, the closed
unit ball needs five or four half-radius balls respectively. The edge AB
also disappears at threshold one, and the zero four-point bound fails in
the second metric. The two candidate metrics already differ on these
questions, so the binary experiment in section 1 can decide all three.
The global doubling dimension need not change.

[Hole](Hole.lean) establishes a separate topological obstruction. Four
labels have either all prices one or the shortest-path metric of a square
with unit sides. Every three-site minimum is again two. At threshold one,
the same four-edge cycle fills with two triangles in the first complex.
The second has no admissible triangles. The proof compares edge counts
modulo two. It does not compute all homology groups. The one-exceptional-link
cost formula does not automatically apply to this two-diagonal example.

Ambient geometry requires further assumptions. [Consequences](Consequences.lean)
checks that an observed interval has identical distances on the real line,
in the complex plane and under the angular formula for a unit equatorial
arc no longer than a semicircle. The ambient real vector-space dimensions
of the first two differ. The observed unit interval also sits inside either
a connected interval or a disconnected union under the same inherited
distance. The formal curvature diagnostic is four-point hyperbolicity.
No sectional curvature tensor or manifold reconstruction is provided.

## 3. Comparing clocks and quantum phases

[Timing](Timing.lean) describes changing each local clock origin. The
reported travel time gains the receiver shift and loses the sender
shift. The total around a loop is unaffected.

[Phase](Phase.lean) proves a corresponding classification for complex
overlaps. Choosing a phase for each state changes an overlap by the
receiver phase times the conjugate sender phase. Products around a loop
are unaffected. If one reference overlaps every state, the pair
probabilities and oriented triangle products through that reference
characterize the Gram table up to those phase choices. The theorem
does not identify the state vectors themselves.

[States](States.lean) gives three normalized complex vectors in three
dimensions. All off-diagonal pair probabilities are one quarter. The
oriented triple product can be any unit phase divided by eight. It can
therefore distinguish cases the pair probabilities never separate.

[Bridge](Bridge.lean) first exponentiates the antisymmetric part of a
timing table, turning clock shifts into phase changes. It then encodes
each anchored loop circulation into a separate three-state experiment.
The timing tables agree up to clock shifts exactly when two tests pass.
The reciprocal averages agree on every pair, including the diagonal.
At both angular frequencies one and the square root of two in chosen
units, the exact anchored records agree up to state rephasing.
See `clock_iff_quantum`.

One frequency confuses zero with a full turn. Two irrationally related
frequencies remove exact wrapping in this construction. The theorem
unstable proves a stronger caution. For any second frequency, two
nonnegative times can be arbitrarily far apart while their first phases
agree and their second phases are arbitrarily close. Hence no fixed
positive precision gives a uniform inverse on an unbounded time range.
For a numerical check, compare zero and 2,378 full turns at angular
frequency one. The separation in the chosen time units is about
14,941.41466. The first phases agree exactly. At the square-root-of-two
frequency the second phases differ by about 0.00093416 in complex
distance. This follows from 3,363 squared minus twice 2,378 squared
being one. The numbers are illustrative. Lean proves the unbounded
statement by compactness. A bounded-range resolution theorem would
address a different question.

The state preparation is an explicit encoding of a timing quantity.
It is not a derivation of either physical theory or evidence that these
states are naturally generated by gravity. In a reciprocal model with
only constant clock offsets the antisymmetric circulation already vanishes.
Independent reciprocal averages carry the distance information in that case.

## Prior work

- [Chien and Waldron](https://arxiv.org/abs/1312.5393) develop projective
  unitary invariants of finite frames. The overlap theorem here uses a
  nonzero reference row.
- [Oszmaniec, Brod and Galvao](https://doi.org/10.1088/1367-2630/ad1a27)
  describe cycle tests for quantum relational information.
- [Minguzzi](https://arxiv.org/abs/gr-qc/0204063) treats synchronization
  as a gauge problem in relativity. Our result is a finite table theorem.
- [Chazal, de Silva and Oudot](https://arxiv.org/abs/1207.3885) study
  stability of geometric filtrations. The proofs here compare the same
  labels directly.
- [Gottlieb's inclusion matrix theorem](https://page.mi.fu-berlin.de/szabo/PDF/inclusionmatrices.pdf#page=2)
  covers the linear identifiability behind the earlier five-label inverse.

## Verification

Use Lean 4.28 with the dependencies in the project manifest. From the repository root run

    lake build Research Discovery
    lake env lean research/Audit.lean

The [entry point](../Inverse.lean) imports the studies together. Modules in
this folder start with Inverse to distinguish the older timing and combined
models. The audit checks the named results, all the dependencies of the stored
proofs, the orientation of the triangular product and the two-frequency test.
It does not certify the interpretation of a clock or a payment in a physical system.
