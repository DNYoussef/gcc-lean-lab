# What survives a change of observer?

Two observers can agree on the best decision in a particular experiment
while one has lost information needed for other decisions. These proofs
ask whether one fixed randomized rule can reconstruct a missing record
well enough to reproduce every binary test, for all allowed inputs.

The starting point is [Translation](Translation.lean). It defines finite
laws, randomized tests and directed simulation error. All logs below are
natural. Probabilities are population values. The examples use idealized
models and do not establish priority, experimental validation or a
derivation of fundamental physics.

## A bridge between relative entropy and recovery

[Casini, Eqs. 16-20](https://arxiv.org/pdf/0804.2182#page=6) interprets a
vacuum-subtracted entropy bound through positivity of relative entropy.
For a finite reference law q, the modular energy assigned to outcome i is
-log q(i). The change in expected modular energy minus the change in
entropy is precisely the relative entropy of the new law p to q.

[ModularGap](ModularGap.lean) proves this identity and its nonnegative
sign using [Repricing.dominates](../entropy/Repricing.lean). The repricing
cost at each outcome is at least the squared difference between
the square roots of the two probabilities. The extra linear terms
cancel because both distributions sum to one. Interpret a log ratio
only when every positive p entry has positive reference mass. In
particular, Lean's total logarithm does not represent infinite divergence.

### A single reconstruction rule

Choose one reference and an observation channel. Given the observed
output, draw a replacement input from the reference posterior. The
reference must assign positive probability to every output in the model.
Remove unused outputs first. The rule uses neither the unknown state nor
the decision that will be made later.

* `deficit` identifies the drop in relative entropy with the divergence
  between the true joint record and the reconstructed joint record.
* `recover` bounds the square of every binary test's probability error
  by that drop. `translate` makes the bound simultaneous for all states.
  For example, a loss of at most 0.0001 nats per state suffices for
  probability error at most 0.01. This is a sufficient bound, with
  no claim of an optimal constant.
* [Sufficiency.equality_iff](Sufficiency.lean) gives a converse for zero
  loss. If the family includes the full-support reference and every
  output occurs under it, preserving relative entropy to this one
  reference for every state is equivalent to exact simulation back.
* [Sufficiency.remainder](Sufficiency.lean) gives a finite first-law estimate. For `p = q + t*v` with
  positive q, the gap lies between zero and t^2 times the sum of
  v(i)^2/q(i). This controls the error in a linearized calculation.

This is classical Bayesian reversal. See [Junge et al.](https://arxiv.org/abs/1509.07127)
for the much broader quantum recovery literature. The proof here
reuses the lab's existing finite test interface.

### Different bases and the cost of dephasing

Given two spectra and the squared overlaps of their bases, read the
first state in the reference basis. The overlap table K is assumed
doubly stochastic. [Sufficiency.spectral_cost](Sufficiency.lean)
rewrites the spectral modular gap as the sum of the old scalar repricing
costs over pairs of eigenvalues, weighted by K. `spectral_bound` gives
the square-root lower bound. `spectral_split` separates the observed
relative entropy from the entropy increase caused by reading in the
reference basis. `dephasing` proves the increase is nonnegative.
The proofs take the spectra and overlap weights as inputs, without
constructing an operator logarithm or assuming all such tables are
physically realizable. A pure two-level spectrum read in an unbiased
basis loses log(2) nats in this comparison.

## Three tests of sufficiency in the same experiment

[Combes et al., Eqs. 6, 22 and 30](https://arxiv.org/pdf/1309.6620#page=5)
distinguish the information in a selection flag from information in
the retained state. [FlagFisher](FlagFisher.lean) proves the classical
finite decomposition for supplied probability slopes, positive retained
masses and a single rejection outcome of positive mass. It does not
optimize quantum Fisher information.

At the [clock filter](ClockFilter.lean) midpoint, the full Fisher
information per attempt is 20/63. The keep/reject flag supplies 4/15,
or 84 percent. The conditional retained outcomes contribute 16/315 per
attempt after weighting by the 15/16 keep probability. A different bit,
yes versus everything else, has information 12/77. It can still achieve
the full equal-prior endpoint decision even though the best uniform
reconstruction error is 1/22. These quantities have different units.

For the affine split family at one full-support mixture point, the
following are equivalent by [FlagFisher.equal_iff_recover](FlagFisher.lean) and [Sufficiency.local_global](Sufficiency.lean).

1. Keeping the yes bit preserves Fisher information at that point.
2. One rule reconstructs the full distribution throughout the interval.
3. All relative entropies to the chosen mixture are preserved.

The local-to-global step uses the affine family. It is not a general
theorem about matching one derivative.

[Comparison.converse](Comparison.lean) takes another route using
convex separation. For finite states and a binary target, test every
signed weighting of the states. Allow a separate source decision for
each weighting. The target's weighted success may exceed the achievable
source score by at most the error budget times the sum of absolute
weights. Exactly when all these inequalities hold, one common randomized
simulator exists. For background see [Blackwell and Le Cam comparison](https://maxim.ece.illinois.edu/pubs/raginsky_ISIT11.pdf).
The binary restriction is essential to the proof.

## How much coherence helps

[Bruschi et al., Eqs. 63-71](https://arxiv.org/pdf/1007.4670#page=9)
supply the single-frequency occupation and interference terms.
[ModeAccess](ModeAccess.lean) adds a visibility v from zero to one
that scales the real even-sector off-diagonal of the measurement.
This interpolation is a modeling choice. Write t for the squared cosine
of the mixing angle, u for the right-mode weight, `A = t*u` and
`B = (1-t)*(1-u)`. The best excitation-minus-vacuum probability gap is

    (A+B+sqrt((B-A)^2+4*v^2*A*B))/2.

The proof constructs an attaining effect. With equal priors, success
is half of one plus the gap. The full gain in gap from zero to full
visibility is min(A,B). If both are positive, every increase in
visibility helps. At t = u = 1/2, success moves from 62.5 percent
through 68.75 percent at half visibility to 75 percent.

[Omkar et al., Eqs. 18-25](https://arxiv.org/pdf/1408.1477#page=7)
give the right-mode case u = 1. Here counting is optimal at every
visibility. For an equal input mixture its click probability is 1-t/2,
giving the published 3/4 at t = 1/2. This is a useful control against
claiming a universal coherence advantage.

## What two uncertain loss measurements can identify

[Martin-Martinez, Garay and Leon, Eqs. 54-63](https://arxiv.org/pdf/1006.1394#page=9)
supply a static near-horizon model. Under the [earlier derivation](Translation.lean)
the least reconstruction error is 1/(2+exp(x)), where x is a positive
shared scale times the square root of the local squared clock rate.

[HorizonError.fits_iff](HorizonError.lean) tests a candidate positive
mass m using known exterior radii r < s, one unknown positive scale and
closed loss intervals [a,b] and [c,d] strictly inside (0,1/3). Put
L(z) = log(1/z-2). The squared clock-rate ratio must lie between
L(b)^2/L(c)^2 and L(a)^2/L(d)^2. The interval condition also suffices.
`diameter` bounds the spread of feasible masses.

In geometric units, m = 1, r = 2.02, s = 2.08 and scale 5 give
losses near 0.274376 and 0.214316. With absolute tolerance 0.0001
on each exact central value, the model permits masses from about
0.99993426 to 1.00006526. The same tolerance can fail completely
at sufficiently small scale. Any two admissible masses can then fit
a report of 1/3 at both sites. Independent scales allow ambiguity
even with exact records. These are conditional population bounds.
No detector calibration, sampling coverage or error estimate for the
near-horizon approximation follows.

## What a small diamond determines

[Jacobson, Eqs. 16 and 19-26](https://arxiv.org/pdf/1505.04753#page=4)
supplies the leading fixed-volume first variations, including a scalar
correction for nonconformal matter. [Jacobson and Visser, footnote 28](https://arxiv.org/pdf/1812.01596#page=31)
correct a sign in the earlier Eqs. 24-25. [DiamondLimit](DiamondLimit.lean)
follows Eq. 23 and the correction. The reference and scalar correction
enter as a sum with the calibrated coupling. Changing them in compensating
directions leaves stationarity unchanged.

In four dimensions, ten specified unit timelike settings suffice at
each point and scale under the theorem's hypotheses. They are the rest
frame, six opposite axial boosts and three boosts in coordinate planes.
`to_nine` eliminates the common offset and reuses the older
[null-observer](Gravity.lean) and [conservation](Conservation.lean)
proofs. With metric compatibility, contracted Bianchi identity, stress
conservation and a constant kernel for the gradient, `conserved_iff`
gives an equation with one constant and a matching scalar calibration
across points and scales. Ten are sufficient here. Minimality is not
asserted. The area expansion, matter law and stationarity are physical
inputs. The proof does not establish maximality or nonlinear dynamics.

## When an area term cancels

[Jafferis, Lewkowycz, Maldacena and Suh, Eqs. 2.7 and 3.8-3.10](https://arxiv.org/pdf/1512.06431#page=6)
compare bulk and boundary relative entropies at leading semiclassical
order. [BulkRecord](BulkRecord.lean) models a finite boundary record
as a retained bulk label with an extra conditional edge label.
The expected entropy of that label plays the role of an area term.

If the conditional edge law is shared, the same area change enters
modular energy and entropy, so it cancels. When the laws differ, the
excess is exactly their average conditional relative entropy, weighted
by the input sector probabilities. Under support assumptions it vanishes
exactly when the laws agree in every occupied sector. The example in
`example_pair` has a nonzero area change of log(2)/4 with cancellation.
Changing one reference edge law gives an excess of log(2)/4 instead.
This finite identity assumes the sector remains observable. No
gravitational dual or continuum entanglement wedge is constructed.

## Reproduce

From the repository root, `python research/observer/observer_examples.py`
checks numerical examples with the standard library and assertions enabled.
Look for `EXAMPLES_CHECKED`. It does not certify data.

For the formal check, install the pinned Lean toolchain and fetch the Lake
dependencies. Run `lake build Research Discovery` to compile the modules,
then `lake env lean research/Audit.lean` to check names and axiom use.
