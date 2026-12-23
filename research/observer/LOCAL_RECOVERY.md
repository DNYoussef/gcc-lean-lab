# When does a local measurement keep the whole experiment?

The short answer depends on where equality holds. Matching Fisher
information at a single parameter value can conceal a permanent failure
of exact simulation. Matching it throughout an open interval does imply
exact recovery under the finite, fixed-channel and positivity assumptions
below. Moving between intervals requires a consistent way to connect them.

Recovery here means reproducing probability laws for every allowed
parameter with **one fixed randomized rule**. Even exact recovery in
this sense need not reconstruct a particular lost physical event.

## Try the counterexample first

[TwoDetectors](TwoDetectors.lean) uses independent binary readings at a
fixed parameter t between -1 and 1. Their click probabilities are

    x(t) = (2+t)/4
    y(t) = (2+t^2)/4

Only the first reading is saved. Its exact population rate determines
t. At zero the second rate has zero derivative, and both the full and
saved records have Fisher information 1/4. All outcome probabilities
are positive. Yet three different simulation questions have different
answers.

| Question | Answer |
| --- | --- |
| Can the exact first rate determine the second? | Yes, by recovering t first. |
| How closely can one saved bit reproduce a joint record? | Worst-case probability error exactly 1/8. |
| Can a fixed finite batch of independent saved bits reproduce even the second marginal exactly for every t? | No, regardless of batch size. |

The one-bit lower bound uses only t = -1, 0, 1. Every fixed rule has
an affine success curve. The second detector gives 3/4, 1/2, 3/4 at
these points. Copy the first bit and draw an independent second bit
with probability 5/8 to attain the bound for every randomized test.

For a finite batch, success is a polynomial. Agreement throughout the
interval forces a polynomial identity. At t = -2 the polynomial for
the first rate is zero. Only the all-false word contributes, giving
a value at most one, while the second polynomial is 3/2. This is an
algebraic check outside the parameter interval. The result leaves
approximation, unbounded sampling and access to exact means open.

## Geometry and topology together

[FisherPath](FisherPath.lean) starts with any fixed stochastic channel
between finite alphabets. Its Fisher loss is a weighted sum of squared
differences between input and output scores. At zero loss, the conditional
law of the input given the output has derivative zero. On a real interval
it is constant. A posterior computed at any reference point therefore
reconstructs the whole path. Both input and output laws must have positive
mass at every symbol, though individual channel transitions can vanish.

[JoinedRecovery](JoinedRecovery.lean) proves two connections.

* `path_iff` gives the converse as well on a nonempty open interval.
  Differentiate through the common reverse channel and apply Fisher
  contraction in both directions. Ordinary coordinate derivatives are
  enough. There is no derivative continuity requirement.
* `global_result` allows a network of paths with corners. Each vertex
  must be reachable from a root by directed pieces. Each piece has
  positive masses and preserves Fisher information throughout, with
  ordinary derivatives even at its endpoints. The channel and the
  meanings of the symbols stay fixed. A single reference posterior
  recovers all vertex laws, and every pairwise relative entropy between
  them survives. The paths may use intermediate laws outside the vertex
  family. This is a sufficient criterion.

Disconnected constant families show the limit. A fair output independent
of the input has zero Fisher loss on each constant family, yet simulating
the two original coin probabilities 1/4 and 3/4 costs exactly 1/4 in
the worst case. The same issue can arise with different directions at
one distribution. In `merge_control`, merging two symbols preserves all
four units of information in one direction and loses all nine in another.

For prior work see [Ay et al., Theorem 3.11](https://arxiv.org/pdf/1207.6736#page=15)
on Fisher metrics and sufficient statistics, and
[Pollard on the Kagan-Shepp counterexample](https://arxiv.org/abs/1107.3797).
The two-detector example loses equality away from the center. It is a
different obstruction from the changing-support examples.

[LocalAgreement](LocalAgreement.lean) treats a separate problem where
even the local labels can differ. Choose routes out from and back to
an anchor, with injective return maps. An anchor label extends uniquely
if and only if every loop returns it unchanged. One round trip per site
and one detour per directed edge suffice to check this, a finite list
for a finite graph. Two identity edges and a flip on a triangle admit
no global assignment. Three identity edges admit two binary assignments.
A noisy anchor reading must distinguish surviving labels. Existence must
still be checked separately.

## Three ways to quantify a missing observation

### Conservation

[BalanceData](BalanceData.lean) examines squared raw contractions in
the existing [algebraic gravity model](GravityNetwork.lean). Local null
tests, a fixed source and coupling and a prescribed gradient leave one
unknown shift per component, assuming the gradient kernel is exactly
the componentwise constants. For a non-null setting, dividing the raw
square by its squared metric weight gives the square of a known baseline
plus the shift, with the sum taken before squaring.

The whole contraction field and coefficient are recoverable for all
admissible inputs exactly when each represented component has two
non-null settings with distinct normalized baselines. With only one
baseline, reflection around its negative preserves every square.
At baselines zero and one, shifts 2 and -2 both give 4 at the first
setting, and 9 versus 1 at the second. This is exact algebra. Small
baseline separation can make the division sensitive to noise.

### Entropy

[EntropyRecovery](EntropyRecovery.lean) uses the finite Pinsker bound
with natural logs to strengthen the earlier [posterior rule](ModularGap.lean).
If every input loses at most twice the squared tolerance in relative
entropy to a common reference, one posterior achieves that tolerance
for every binary test. The reference supports each input and gives
positive probability to all final outputs. A loss of 0.0002 nats thus
suffices for one percentage point of probability error.

For two stages, the squared tolerances add when the entropy bounds use
the same propagated reference. For example, budgets of 0.03 and 0.04
give a final guarantee of 0.05. Two unrelated simulation error bounds
do not justify this calculation. The earlier clock example loses at
least 1/242 nat at its low endpoint relative to the midpoint reference.
This is a lower bound, not an evaluation of the exact loss.

### Quantum coherence

[CoherenceCost](CoherenceCost.lean) specializes [ModeAccess](ModeAccess.lean)
to the balanced vacuum and excitation pair. Both mixing weights are 1/2.
The visibility model scales the real even-sector interference term.
Source visibility is v and target visibility is w. The minimum worst-case
binary probability error is

    max(0, (w-v)/(4*(2-v))).

The proof matches all allowed binary effects with randomized tests in
one common eigenbasis. One randomized map of the four symbols suffices
for every target test. Exact simulation is possible just when the target
visibility does not exceed the available visibility. For half to full
visibility, the equal-prior success advantage is 1/16, but the uniform
cost is 1/12. A weighted decision detects the extra shortfall. This
does not reverse a physical channel on arbitrary quantum inputs.

## Checks and scope

Run `lake build Research Discovery`, `lake env lean research/Audit.lean`
and `python research/observer/check_local_recovery.py` in the checkout.
The script independently checks finite examples. Only the Lean proofs
cover the continuous families. No empirical detector performance,
fundamental dynamics or priority claim follows from these results.
