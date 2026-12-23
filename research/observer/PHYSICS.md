# What can gravity reveal about a hidden quantum correlation?

There are two different questions. Can two models give the same expected
readings after calibration? Can a difference between quantum states cause
a measurable gravitational difference? The first is covered by
[UnifiedProbe](UnifiedProbe.lean). The second needs an explicit rule for
how matter enters the gravitational equation. We tested one class of
such rules in [SourceBridge](SourceBridge.lean).

## The most restrictive result

First restrict to the mixture family called Fiber in UnifiedProbe.
These are two real two-level systems, called rebits, with the nine
product readings of the maximally mixed state. Choose two complementary
mixture weights, giving opposite hidden correlations. Imagine
choosing whether to measure the first rebit in a fixed basis and discard
the result. We ask whether a candidate gravitational reading could reveal
the hidden sign at a distant laboratory.

For an expectation-valued source and a fixed lightlike direction, Lean
proves that inserting this measurement changes the predicted reading
by exactly **half the difference between the two opposite states**.
This follows because the discarded measurement prepares the equal
mixture on this family. If the reading must be independent of that
distant choice, the two opposite states give identical readings.
See `half_change` and `remote_limit`.

This excludes a specific use of a proposed instantaneous detector.
It assumes the same source rule and coupling in the three comparisons.
There is no spacetime separation predicate, dynamical field propagation
or detector model in this theorem. The operational independence premise
must be justified for the application. A joint interaction in the common
causal future is a different experiment. Compare [Beckman et al. on
causal operations](https://arxiv.org/abs/quant-ph/0102043).

## What survives for other local readings?

The halfway identity need not apply when the common local readings
differ from those of the maximally mixed state. The discarded measurement
can erase a shared feature too. There is a more general test.

For **any** two positive real two-rebit states with matching nine
product readings, discarding the first-bit measurement result produces
the same state from either input (SequentialProbe.erased). Suppose a
fixed scalar readout depends only on the supplied state. If its change
after that operation is bounded separately on each input, the
difference between its two original readings is at most the sum of
those bounds (SequentialProbe.remote_bound). For example, a difference
of 0.10 requires a change of at least 0.05 on one of the two inputs.
This also applies to nonlinear readouts. Exact independence on both
inputs forces equality. It does not cover a detector with additional
side information or a dependence on preparation history.

## What the quantum data can determine

[CopyProbe](CopyProbe.lean) considers independent copies. Each laboratory
can measure a real symmetric observable across all its own copies. The
observed joint expectation is that of their product. Given the original
nine single-pair readings, equality of **one two-copy match probability**
is equivalent to agreement on that entire family of finite-copy tests
(`complete_match`). For the specified mixture family, this leaves exactly
the same parameter or its complement (`fiber_iff`). This is a
distinguishability statement about exact expectations. Estimating one
probability can require many trials. Correlated copies or shared
oriented references change the question.

[SequentialProbe](SequentialProbe.lean) verifies the local projectors
and uses the nonselective Lueders update. The joint probability after
measuring the first bit and discarding the result is one half, whatever
its original value. The classical model can still reproduce both
protocol columns by choosing probe settings and baselines separately. The version requiring one unchanged classical
solution and the same final probe fails. Invasive classical instruments
remain possible. Relevant prior work includes [Hardy and Wootters on
limited holism](https://arxiv.org/abs/1005.4870) and [Zhang on copy
depth and orientation](https://zenodo.org/records/21926013).

## How a source can hide or expose the state

The algebra uses four orthonormal coordinates with a positive time
component. For each setting, assume the source contraction equals the
expectation of a specified matrix. This finite model is inspired by
[semiclassical source equations](https://arxiv.org/abs/2412.18213).
We have no derivation of that matrix from a renormalized stress tensor.

- `contrast` gives the source difference for any two states in the
  family. A product observable with a symmetric first factor cannot
  detect the hidden component (`product_zero`). A source that sees
  the sign has been given access to a joint correlation.
- With nonzero coupling and a lightlike setting that sees the hidden
  component, one exact reading identifies the state. One additional
  calibrated non-lightlike contraction fixes the free metric
  coefficient (`null_contrast`, `joint_recovery`). The coefficient can
  differ between hypotheses. `precision` bounds the remaining parameter
  ambiguity for two states consistent with the same noisy reading.
- If every lightlike setting is blind, the source difference is a
  multiple of the metric at each point (`null_kernel`). If both sources
  are conserved and a divergence-free metric multiple has constant
  coefficient, changing the cosmological coefficient can absorb the
  entire difference (`absorb`). Then even the same full Ricci field
  can fit either state. Fixing that coefficient independently removes
  this particular freedom. The vacuum shift is a known issue in
  [gravity and vacuum energy](https://arxiv.org/abs/gr-qc/0609012).

## A concrete local example

We postulate a fluid at rest whose density is the joint probability
in chosen units. Each principal pressure is the same known fraction of
the density. This makes the example explicitly sensitive to a joint
observable. Use the specific lightlike vector in SourceBridge.ray, with
time component one and spatial components one, zero, zero in the fluid
rest frame. Its contraction sees density plus pressure, multiplied by
the coupling. Rescaling the vector rescales the reading quadratically. Vacuum pressure cancels the density (`vacuum_iff`).

Take two unit timelike readings at the same event, one at rest and the
other moving along the first spatial axis. Subtract their readings.
The common instrument bias and the cosmological coefficient cancel.
The difference equals the lightlike reading times the square of the
moving observer's spatial four-velocity component. With known nonzero
coupling, nonzero relative motion and pressure different from minus the
density, the difference fixes the entire state in this family
(`motion`, `motion_recovers`).

For example, set the coupling to one and the pressure to one third
of the density. At three fifths of light speed the spatial four-velocity
component is three quarters in units where light speed is one. The
difference is then three quarters of the density. Two example states
with joint probabilities 0.8 and 0.2 predict differences of 0.60 and
0.15. After the local measurement and discard, the prediction is 0.375.
These numbers illustrate an assumed joint source, with no experimental
claim.

For archived measurements, `motion_iff` is an exact compatibility test.
Allow each reading an absolute error up to a stated bound and let the
two offsets differ by at most a stated mismatch. A candidate fits
exactly when its predicted difference is within twice the individual
error bound plus the mismatch of the observed difference. In the example,
0.01 of each kind gives a difference tolerance of 0.03 and a density
tolerance of 0.04, truncated to the allowed range.

## What the moving pair still cannot do

[GravityAccess](GravityAccess.lean) holds the source and coupling fixed
and asks for the unknown cosmological coefficient in a bounded interval.
Every unit timelike setting has the same sensitivity to that coefficient.
With an arbitrary shared bias, even unlimited such readings cannot improve
on the midpoint of the interval. With weights between zero and one
and both endpoints available, a null reference gives a measurement
bound of twice the reading error plus the mismatch. With opposite unit
weights and all absolute weights at most one, the measurement bound is
half that amount. In each case the sharp error is the smaller of the
measurement bound and half the interval width. A spacelike contraction
would require an additional measurement capability.

The two results have different targets. Relative motion can identify
matter in our fluid example while the common metric term remains
unidentifiable. The next physical question is whether a local,
conserved interaction can generate this dependence on the joint
observable in the shared causal future. The fluid example assumes only the joint
source dependence. It gives no local or conserved mechanism for
implementing it.
No unification of fundamental laws or scientific priority follows.

## What a conserving detector can learn

[Interaction](Interaction.lean) combines the causal deadline in
[Meeting](Meeting.lean) with the hidden two-rebit family and the
measurement rule in [SourceBridge](SourceBridge.lean). The nine local
product readings agree with those of the maximally mixed state. The
question is whether two real two-level inputs brought together can
transfer their invisible correlation to a detector.

Give each input a positive excitation energy. Use one real orthogonal
gate that preserves the sum of the two input energies and the apparatus
energy. The apparatus has finitely many levels, starts in a specified
energy basis state and reports a diagonal reading between zero and one.

- With unequal input gaps every such detector has zero contrast along
  this family. Conservation prevents the gate from mixing the relevant
  states of different total energy. The conclusion depends on the
  preparation and readout restrictions.
- Equal gaps leave two states of the same energy with one excitation.
  A gate exchanging their antisymmetric combination with an excited
  pointer and two ground-state inputs attains the largest possible
  contrast. Its click probability is half the mixture weight. This
  ranges from zero to one half. Discarding the earlier measurement
  bit as in the sequential model fixes the probability at one quarter.
- For the specified two-level pointer matched to the first gap,
  symmetric incoming sites and symmetric outgoing destinations,
  nonzero contrast is possible exactly when the input gaps match and
  the deadline covers both radii added together. This assumes unit
  signal speed, one destructive meeting, zero gate time and classical
  delivery. Detectable contrast does not guarantee a correct answer
  on one trial.

The mean energy gained by the pointer is its gap times the click
probability. **Total mean energy carries no such signal.** The energy
was redistributed. The last two theorems separately assume a rest-frame
source made from the detector deposit alone and, for the response, the
model field equation. They do not derive a conserved local stress
tensor for the inputs, apparatus and transport. A decisive next test is
to include the compensating depletion at its own location and check
whether a specified readout still has contrast under local conservation.

[Araki and Yanase](https://doi.org/10.1103/PhysRev.120.622) developed
Wigner's restriction on measurement under additive conservation laws.
[Ahmadi, Jennings and Rudolph](https://arxiv.org/abs/1209.0921) treat
the role of symmetry resources. Here we check a particular family,
a sharp detector bound and a causal deadline. We assume quantum
probabilities, the gate and the causal structure. No claim of priority
or derivation of gravity follows.

[Redistribution](REDISTRIBUTION.md) now checks the compensating input
losses, a discrete local balance law and the conditions under which a
weighted sensor can still recover the correlation.

## Check

From the repository root with the pinned Mathlib dependencies available

```sh
lake build Research Discovery
lake env lean -DwarningAsError=true research/Audit.lean
```
