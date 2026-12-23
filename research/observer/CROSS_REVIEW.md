# What changes when information has to travel?

## Read the triangle first

Suppose three observatories have the same preliminary record. A central
encoder knows the answer and the record. Each pair of sites can store a
packet on their shared edge. Each site sees only its two incident packets.
How much additional information would let every site recover the answer?
Assume the answer type is nonempty so a total decoder can return a
default even on impossible inputs.

[TriangleStorage](TriangleStorage.lean) gives a finite answer using
[GlobalRecovery](GlobalRecovery.lean) and [the bit capacity model in the Fuller library](../fuller/Belief.lean).

* With equal packet lengths, recovery works exactly when every record
  leaves finitely many distinct answers that fit in two packets.
  Count answers, not underlying worlds. No prior probabilities enter.
* Split the ordinary shared code in two. Put one half on each of two
  edges and their bitwise exclusive-or on the third. Any two packets
  recover the full code. Erasures must be known. An undetected wrong bit
  can change the answer.
* For unequal lengths, suppose one record still permits at least two
  to the power n distinct answers. Every pair of packet lengths must
  sum to at least n bits. Weight each pair inequality by half the sum
  of its two edge lengths minus half the opposite length. The triangle
  inequalities make these weights nonnegative. Adding gives a lower
  bound of n times half the perimeter, in bit-distance units.
* Four remaining answers on a unit equilateral triangle require at
  least three bit-distance units. The codewords 000, 011, 101
  and 110 (one triple per answer) attain it. Five answers are impossible
  with these packets. For a single binary answer, the bound is 1.5,
  while two copies on two edges cost 2. Integral rounding matters.

The record can matter more than the geometry. Suppose every possible
pair of objects from a catalogue of 1,024 can be the record. If everyone
including the encoder knows the pair, one bit per edge suffices. Hide
the pair from the encoder and even one corner needs ten incoming bits.
Every collision could be the pair selected by that record. With equal
lengths, five bits per edge now suffice by storing the full ten-bit
identifier with the same parity code. The Lean theorem `pair_contrast`
proves the shared case and the blind single-corner threshold. The last
construction applies the code to the full identifier. This example
charges for the packets, with the record provided for free.

## How close is this to arithmetic tensor geometry?

The [geometry paper](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026)
and the [arithmetic paper, introduction](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex)
distinguish exact local linear maps from approximate constructions.
In the geometry
paper a largest possible Euclidean dimension would exclude larger cube
configurations. That obstruction enables a compressed simulation and
ultimately a contradiction. These dimensions describe tensor conversion
costs. They are not a measurement of physical space.
A shared index costs half its convex hull perimeter times the number
of bits in its alphabet on a logarithmic scale. The arithmetic paper's
opening bound permits a sum of subexponentially many restrictions,
vanishing relative Euclidean error and a separate error divisible by
a power of two, with a restriction on fractional precision. Its lower
bound applies to some summand in the large-copy limit.

The triangle above reaches the same number in a different model. A
central encoder may coordinate all three classical packets. Its parity
relation is free. Independent tensor wires do not start with that
relation. Local linear maps, stochastic simulations and deterministic
storage codes have different allowed operations. Our proof neither
implements that tensor conversion nor proves the arithmetic theorem.
It also makes no spacetime, entanglement or novelty claim. Prior work
on this coding idea includes [Rabin's information dispersal](https://doi.org/10.1145/62044.62050)
and [Dimakis and colleagues on distributed storage](https://arxiv.org/abs/0803.0632).
The [release catalogue](https://github.com/openai/math) distinguishes
manuscripts from checked statements. We did not rebuild the external
Lean library.

## A four-site counterexample

Put sites at the corners of a rectangle ten units wide and one unit
high. Store the same answer bit on both vertical edges, leaving both
horizontal edges empty. Each corner sees one copy. The bit-distance
cost is two, while the half-perimeter is eleven. Repeat with any number
of independent bits and the gap scales with the message length.

This is an explicit counterexample to extending the triangle lower
bound to arbitrary classical placements with free coordinated writing.
The test in [check_local_recovery.py](check_local_recovery.py) exercises
both bit values. It does not conflict with the tensor bound. Our writer
can supply identical data at disconnected edges at no extra cost. To
study propagation, charge for getting data from a source to each edge.
[Single-source delivery](CAUSAL_COST.md) checks what that changes,
including the cost of requiring every site to finish by a deadline.

## A second research direction

For the binary experiments in [Comparison](Comparison.lean) and
[Translation](Translation.lean), compare single-copy simulation
with rates under independent products. [Perry, Vrana and Werner](https://arxiv.org/abs/2004.10587)
use Strassen's approach for pairs of quantum states. Check how their
asymmetric order differs from our uniform error over both states
before transferring any rate. Our detector example already separates
exact finite simulation from equality of local information.

## What changed in the five proofs?

[Local recovery](LOCAL_RECOVERY.md) covers the original five proofs.
[JoinedRecovery](JoinedRecovery.lean) uses the route structure from
[LocalAgreement](LocalAgreement.lean) to connect [FisherPath](FisherPath.lean)
along smooth pieces. Matching at one point fails in [TwoDetectors](TwoDetectors.lean).
Nonzero mass along the pieces matters. The excitation law below has
a zero entry, so the positive-path theorem cannot simply be applied.

[CrossRecovery](CrossRecovery.lean) checks two further connections.

* [CoherenceCost](CoherenceCost.lean) supplies the physical test and
  exact simulation from higher to lower visibility in the balanced
  two-state model. [EntropyRecovery](EntropyRecovery.lean) bounds the
  reconstruction error using the vacuum as a common reference. Together
  they force a loss of relative entropy of excitation against vacuum
  of at least one eighth the squared visibility drop, in nats.
  From full visibility to half, that is at least 1/32 nat. The 1/12
  probability error for trying to simulate in the reverse direction
  is a different quantity. The entropy bound need not be sharp.
* [BalanceData](BalanceData.lean) identifies a shift in each connected
  component given the assumed gradient kernel, fixed source and local
  equations. For two admissible solutions the shift difference is at
  most the largest discrepancy in their two normalized squared readings
  divided by baseline separation. If both fit the same measured values
  within a tolerance, the discrepancy can be twice that tolerance.
  The scalar construction attains the bound even with all intermediate
  baselines. It does not construct two general relativistic interiors.

[ModularGap](ModularGap.lean) and EntropyRecovery now share the two
expectation identities. [Sufficiency](Sufficiency.lean) exposes the
existing exact simulation lemma used by CrossRecovery.

## Review order

Start with the shared bounds and shell accounting, then the observer
and warp extensions, translation, entropy and comparison. Read the
five specialist results before the cross proofs and the triangle. Check the single-channel quantifier, positivity, the
factor of two for noisy records and who knows the candidate pair.

Run from the repository root with the pinned toolchain and dependencies.

    lake build Research Discovery
    lake env lean -DwarningAsError=true research/Audit.lean
    lake env lean -DwarningAsError=true parts/discovery/Audit.lean
    python research/observer/check_local_recovery.py
    python research/observer/observer_examples.py
    python research/observer/shell_check.py

The shell model check uses SymPy. The first two Python files use the
standard library. The Python experiments are independent of the Lean
kernel. None is experimental evidence for a physical device.
