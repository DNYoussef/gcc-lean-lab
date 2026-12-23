# Information, prediction and recovery

[Physics and observability](observer/PHYSICS.md) connects measurement restrictions,
independent quantum copies, disturbance and gravitational source models.
[The radiating shell](observer/INTERIOR.md) checks which pulse durations
pass a surface pressure test and which hidden signals remain ambiguous.

[Scientific decision support](decision/README.md) includes a runnable experiment
planner, decision theorems, and the shared calibration problem in gravity
and quantum measurements. The [Kepler replay](decision/REPORT.md) compares
two prior timing forecasts against disjoint short-cadence readings.

[Recovery from incomplete observations](observer/RECOVERY.md) explains
when a global answer is determined, how many bits remove ambiguity, and
what error remains at finite precision in two physical models.

[Reconstructing geometry](observer/RECONSTRUCTION.md) covers measurement limits,
qubit probabilities and gravity. [Fuller and inversion](fuller/FullerRevisit.md)
uses the same error model to distinguish mirror positions.

[Three Fuller claims](fuller/OpenClaims.md) examines free boundaries,
Coupler symmetry, load margins and what physical assumptions can be relaxed.

From the repository root, run the following after fetching the Mathlib
cache. The first build covers the information results. The second
includes the first, builds the independent studies listed below and
provides the Discovery snapshots used by the audit.

```sh
lake build InformationTheory
lake build Research Discovery
lake env lean research/Audit.lean
```

Use `import InformationTheory` for the main observer, Fuller and
repricing proofs. Add `import Inverse` for the loop, hidden-shape and
phase studies. Use `import Research` for the wider collection.
The [audit](Audit.lean) checks imports, required theorems and axiom
dependencies. Its theorem count includes generated and private declarations.
Each numbered study has a DEDUCTION.md with the question digest on the
SOURCE line. Its REVIEW.md records the original review packet and the
SHA256 of the current text with LF line endings. The review status
belongs to the recorded answer. It does not certify subsequent edits
or any Lean target.

Three smaller studies reuse earlier geometry and calculus results.

- [OrbitConsensus.row_total](a00-n09/OrbitConsensus.lean) counts 60
  common orthogonal neighbors in each row under the stated isometry
  and quarter-turn hypotheses.
- [VacancyReading.collision_resolved](a08-n00/VacancyReading.lean)
  uses a coordinate-aware probe on a size-four crystal to distinguish
  two pairs tied by the quartic reading. That original reading still fails.
- [Warp.geometric_action](warp/Wall.lean) uses the public
  [Grossman-Katz derivative theorem](../parts/gk/GrossmanKatz/Geometric.lean)
  to change the radial coordinate. The wall functional is a separate
  problem from the radiating shell.

## Limits on three kinds of observation

[WarpAdvance](warp/WarpAdvance.lean) combines the finite wall, the flat
slice source in [Frames](warp/Frames.lean) and Grossman-Katz log radius.
Under the [supplied energy reduction](warp/README.md), at fixed nonzero
speed a bound on the most negative normal density in all directions is
equivalent to a bound on the radial slope magnitude. When that bound is
active, the best wall uses the maximum allowed slope magnitude first,
then an inverse square slope. The projection theorem shows that any deviation
costs at least its weighted squared distance from this design. On radii 1 to 2, limiting the slope to 8/7 leaves
16/49 of the previous peak magnitude and raises the minimum integrated
magnitude by 10/147 relative to the free optimum. The switch is at 3/2.
The wall still has corners if joined to flat plateaus. See
[Lobo and Visser](https://arxiv.org/abs/gr-qc/0406083) for the energy
expression and [Bobrick and Martire](https://arxiv.org/abs/2102.06824)
for the uncapped wall.

[ObserverAdvance](observer/ObserverAdvance.lean) extends the
[calibrated table equivalence](observer/UnifiedProbe.lean) to one
unknown common offset, e marked erasures and t arbitrary unmarked
faults. To beat midpoint guessing, every set surviving `e + 2*t` removals
must contain distinct gains whose combined error fits the requested
accuracy times their separation. For n slots with uniform error
bound s >= 0, optimize over placements with every gain in [-1, 1].
Let `d = n - e - 2*t - 1`. If d is positive the optimal worst error is
the smaller of 1/2 and s times floor((n-1)/d). In that case assign
equally spaced gains from -1 to 1 in blocks of d, shortening the last
block as needed. If d is zero or negative, the constant midpoint
estimate attains the optimum of 1/2 for any gain placement.
With one erasure, one fault and s = 0.10, the
optimal errors for four through eight slots are 0.50, 0.40, 0.20,
0.20 and 0.10. This is an existence result for bounded errors in
expectations on the specified two-rebit family or in normalized,
fixed-source gravitational contractions. It gives no sample counts.

[ClockFilter](observer/ClockFilter.lean) tests where that analogy ends.
Fix the [pulse](observer/Pulse.lean) calibration with nonnegative
background, a positive gap, a fixed emitted fraction above zero and at
most one, and two distinct radii outside the largest horizon. The raw
ratio of squared clock rates is a nonconstant fraction of two affine functions of the hidden mixture
weight. A fixed joint observable on any fixed finite batch of independent
copies has a polynomial mean, so it cannot match the ratio throughout
the interval. A fixed three-outcome measurement on one copy can match
it as the probability of yes among accepted outcomes. The best acceptance
probability at every weight equals the outer squared clock rate divided
by its low-mass value. For masses 2 through 5/2 and radii 8 and 12 the
same filter keeps all outcomes at the low end and 7/8 at the high end.
This bound applies to exact one-copy conditioning. It does not constrain
nonlinear processing of known means, approximation or adaptive sampling.
For related work on postselection with a different simulation target see
[Oszmaniec, Maciejewski and Puchala](https://arxiv.org/abs/1807.08449).

The two observer results concern different gravitational models. They
compare what can be measured under given assumptions. Neither supplies
field equations from information or a physical implementation.

## Can an observer translate one record into another?

[Translation.lean](observer/Translation.lean) uses a fixed randomized
rule to turn one record into a substitute for another. The rule cannot
use the hidden state. Measure error by the largest discrepancy in the
probability of any randomized yes/no decision, uniformly over states.
This is the finite, one-observation comparison of experiments in the
[Blackwell and Le Cam tradition](https://maxim.ece.illinois.edu/pubs/raginsky_ISIT11.pdf).
The direction matters. Errors add as an upper bound along a chain
(`compose`). The decision theorem turns a weighted testing advantage
into a lower bound on the simulation error.

### One calculation for two different records

Suppose a bit is positive with probabilities a and b at two endpoints,
where 0 <= a < b <= 1. A more detailed record tags part of the positive
outcomes, with tag probabilities 0 and c, where 0 <= c <= b. All three
outcome probabilities interpolate linearly between endpoints.

* Forgetting the tag costs zero. Rebuilding the full distribution has
  exact worst-case error `a*c/(a+b)`. Tag each positive with probability
  c/(a+b). The signed endpoint errors are negatives of one
  another. A decision using prior weights b on the low endpoint and a on the high endpoint
  certifies optimality against every randomized rule (`recover_iff`).
* In the [clock filter](observer/ClockFilter.lean) example the saved bit
  reports yes versus everything else. The tag distinguishes a rejection
  from an accepted no. With a = 1/4, b = 7/16 and c = 1/8, the best
  rule tags 2/11 of non-yes records. The irreducible error is 1/22.
  Equal-prior endpoint discrimination still reaches its full optimum
  (`equal_prior`). The tag matters for other priors. The 1/22 error
  and the earlier 1/8 rejection rate answer different questions.
* For one right Unruh mode, t is the vacuum probability of no particle
  in the accessible region. The bit is particle presence. Its two
  probabilities are 1-t and 1. The full ideal record uses the partner
  to separate vacuum clicks from input particles. Now c = 1, and the
  best reconstruction error is (1-t)/(2-t). The inaccessible record
  serves as a comparison target. It need not be physically available.

### From a mode probability to a gravitational clock

[Martin-Martinez, Garay and Leon](https://arxiv.org/pdf/1006.1394#page=9),
Eqs. 42, 54-56 and 60-63, supply the projected Dirac amplitudes and
near-horizon approximation. Count a pair as containing a spin-up.
The Lean input groups the squared amplitudes by spin up outside and
the spin-down partner in the other region (`partners`). In natural
units write `x = k*sqrt(1-2*m/r)`, with `k = 8*pi*m` times the positive
locally measured frequency. The paper's tangent law gives
t = exp(x)/(1+exp(x)). Our optimal reconstruction error becomes
d = 1/(2+exp(x)), so log(1/d-2) recovers x.

At one radius and any positive recovered x, an unknown k can compensate
for any positive mass with that radius outside the horizon (`compensate`).
This algebraic ambiguity has physical meaning only for candidates within
the near-horizon regime. At two distinct radii in that regime with the same
local frequency and mass, divide the two squared recovered values.
The common scale cancels, leaving exactly the squared clock-rate ratio
in [Pulse](observer/Pulse.lean). The existing `clock_pair` proof then
recovers mass (`two_radii`). Only the static clock algebra is reused.
The mode law is assumed near the horizon. The theorem needs exact
population probabilities, known radii and a shared scale. It supplies
no finite-sample guarantee, no propagation across the horizon and no
derivation of gravitational dynamics.

### What particle counting misses

[Bruschi et al.](https://arxiv.org/pdf/1007.4670#page=9), Eqs. 63-71,
give the amplitudes for a single Unruh frequency in the Grassmann
scalar model. Lean starts at the resulting region I occupation laws
and the real even-sector coherence. Put t = cos(r)^2, q = 1-t and
u = the squared right-mode weight. Here r is a mixing angle.
The probabilities for particle and antiparticle number are

| Input | 00 | 01 | 10 | 11 |
| --- | --- | --- | --- | --- |
| Vacuum | `t*t` | `t*q` | `t*q` | `q*q` |
| Excitation | `(1-u)*t` | 0 | `u*t+(1-u)*q` | `u*q` |

The excited branch has a negative 00 to 11 entry of magnitude
`sqrt(t*u*q*(1-u))` in the chosen real phase convention. At u = 1 the
particle reading agrees with the simpler model above (`right_view`).
For u = 1, t = 1/2 and an equally mixed input, the click probability is 3/4,
reproducing [Omkar et al.](https://arxiv.org/pdf/1408.1477#page=8),
Eq. 25. This is a limiting value.

For equally likely vacuum and excitation, let `A = t*u` and `B = q*(1-u)`.
The gap is the probability of saying excitation on the excited input
minus the probability of saying it on vacuum. Success is (1+gap)/2.

| Available measurement | Best gap | How to attain it |
| --- | --- | --- |
| Particle number | A | Say excitation on a click |
| Both numbers | max(A,B) | Use particle presence or antiparticle absence, whichever is better |
| Real coherent effect in the stated block | A+B | Accept 10 and project onto the even direction orthogonal to (sqrt(A),sqrt(B)) when A+B is positive |

The proofs bound all randomized occupation decisions and construct the
optimal real effect for the specified block (`coherent_best`). They use
quadratic inequalities in place of a general spectral calculation.
See [Watrous, Theorem 3.4](https://cs.uwaterloo.ca/~watrous/TQI/TQI.3.pdf#page=5)
for the general Holevo-Helstrom rule. At t = u = 1/2, best success rises
from 5/8 with both counts to 3/4 with coherence. Any count-only rule
imitating the optimal coherent outcome must miss one input probability
by at least 1/8 (`missing`). No arbitrary wave packet, detector model
or implementation of that projection is assumed to follow.

### Related questions with different hypotheses

[Combes et al.](https://arxiv.org/pdf/1309.6620#page=6) analyze flags
and postselection using Fisher information. [Casini](https://arxiv.org/abs/0804.2182)
uses relative entropy for a vacuum-subtracted entropy bound.
[Jacobson](https://arxiv.org/abs/1505.04753) studies first-order
entanglement equilibrium in small causal diamonds. The lab's existing
[conservation argument](observer/Conservation.lean) concerns a different,
earlier Jacobson argument. [Jafferis et al.](https://arxiv.org/abs/1512.06431)
compare bulk and boundary relative entropies at leading semiclassical
order.

[Relative entropy and observation](observer/MODULAR.md) connects the
finite versions of these arguments to the earlier recovery results.
It covers posterior reconstruction, the limits of partial coherence,
uncertain clock readings and the corrected scalar convention in
Jacobson's first variations. The continuum and dynamical assumptions
remain external. No priority claim is made.

[When does local information survive globally?](observer/LOCAL_RECOVERY.md)
connects smooth Fisher-preserving paths, a two-detector counterexample,
cycle consistency, squared gravitational readings, entropy budgets and
the exact cost of missing coherence.

[Three observers and the cost of sharing an answer](observer/CROSS_REVIEW.md)
connects exact recovery to triangle geometry. It also explains the
entropy cost of lost visibility and the effect of noisy gravity readings.

[What it costs to tell every observer](observer/CAUSAL_COST.md)
gives exact four-corner delivery costs, a bound with extra relays
and a deadline that forces direct transmission.

[What can communication reveal about space?](observer/SPATIAL.md)
connects the planar bound to clock calibration, a routing ambiguity,
entanglement-assisted communication and electrical dissipation.

## How much evidence would change a ranking?

Start with two hypotheses assigned probabilities 0.9 and 0.1. Allow any
strictly positive posterior on the same finite set. Measure the cost of
the update by relative entropy of the posterior against the prior, in
natural log units. The earlier [margin bound](fuller/Rank.lean) guarantees
that the leader stays ahead for costs below 0.16. The exact threshold
is about 0.511 nats. At the exact threshold a tie is possible.

[RankCost](fuller/RankCost.lean) treats any pair with a strict initial
lead for the first hypothesis, even when other hypotheses compete.
Assume a finite normalized prior with all weights positive.
Replace the two prior weights with their
geometric mean and renormalize all weights. This tie is a cheapest
update that loses the strict comparison. Its cost is the negative log
of the sum of the weights before renormalizing. The proof reuses
[Gibbs normalization](../parts/recon/Bridge/Dual.lean) and the
[square-root residual](../parts/recon/Bridge/Entropy.lean).
A strict reversal can cost more. Specific physical experiments may
exclude the minimizing posterior.

[RankExperiment](fuller/RankExperiment.lean) connects that threshold to
a finite experiment. Nonnegative report weights average the normalized,
positive posteriors back to the prior. The average drop in entropy equals
the expected update cost. Divide this drop by the tie cost to bound the
probability of losing the comparison, including ties. At 0.05 nats of
expected gain in the example, the bound is about 9.79 percent. It says
nothing about which particular report changes the ranking. The same
module shows why the [repricing correction](entropy/Repricing.lean)
sums to exactly the update cost on normalized distributions.

### How close can the experiment get?

The first estimate ignores what happens on reports where the leader
stays ahead. Those reports have to compensate for the others to keep the
average posterior equal to the prior. The comparison_bound theorem lets
us price every report against a different distribution that also ranks
the first hypothesis higher. Changing the benchmark adds exactly the
relative entropy of the prior against that benchmark to the average cost.
The attained_bound theorem gives equality for a mixture of the benchmark
and its cheapest tie.

[RankExample](fuller/RankExample.lean) uses the
[gasket logarithm estimate](gasket/LogBound.lean) to certify both ends
of a narrow interval. Keep the 90 to 10 prior and allow up to 0.05 nats
of expected information gain. A tie or reversal has probability strictly
below 8.31 percent. A two-report experiment reaches 8.30 percent. One
report gives an even split. On the other report the original leader has
probability 1717 divided by 1834, just over 93.62 percent. This second
posterior is also the benchmark in the upper bound. The example allows
any positive posteriors that average back to the prior.

## What does the network add?

[RankNetwork](fuller/RankNetwork.lean) treats hypotheses as vertices.
Give the edges nonnegative conductances and take the log of the posterior
to prior ratio at each vertex. The energy is the weighted sum of squared
differences across edges. For two vertices linked by positive conductances,
the initial log odds squared cannot exceed pair resistance times this energy
if the leader loses its place. Pair resistance is the smallest nonnegative
coefficient valid for every positive normalized update. To prove necessity,
rescale a potential to produce a tie and use Gibbs normalization. The
normalization adds the same constant to all log updates, so it cancels on
every edge.

A second test uses [network entropy production](../parts/discovery/Discovery/Uniform.lean).
On a connected graph, the leader stays ahead when the resistance diameter
times the production of the posterior to prior ratio is at most eight times
the tie cost. Equality is safe for this sufficient test. The exact relative
entropy threshold itself allows a tie at equality. Both graph tests assume a
given comparison network. Neither infers the network from the probabilities.

[RankNetwork](fuller/RankNetwork.lean) also accepts a supplied bound
on every pair through `certified`. The proof of `production_stable`
now uses this result. `nominal_stable` allows uncertain conductances
when each actual value exceeds or equals a known positive fraction of
the nominal value. It uses the nominal diameter and actual production.
The theorem `ranking_iff_pair` identifies the same admissible coefficients
for a bound on all ranking reversals and for the
[pair entropy test](../parts/discovery/Discovery/Pair.lean) on fields
whose two designated values sum to two.

[PackingDesign.packing_rank](observer/PackingDesign.lean) uses the
[240-point resistance bounds](../parts/discovery/Discovery/Code240.lean)
to protect rankings of positive normalized laws on the labelled slots.
Either the contact budget or the orthogonality budget suffices. Each
uses its own graph's entropy production. This gives no optimality claim
for measurement design.

## Which differences can an observer detect?

[Additive.threshold](../parts/discovery/Discovery/Additive.lean) is the
common test for [Snapshots](../parts/discovery/Discovery/Snapshots.lean)
and [Arrivals](observer/Arrivals.lean). Count the slots where predictions
differ by strictly more than twice that slot's error allowance. A common
record is possible exactly when this count is at most the number of
allowed erasures plus twice the outlier budget. Both explanations share
the erased positions. They can attribute outliers to different positions.
Equality of a gap with twice its tolerance means the intervals touch and the slot cannot separate
the explanations. Zero tolerances are allowed. The scalar snapshot API
returns the equivalent exceptional-set criterion through `Additive.outside`.

[Ambiguity.anchors_of_edges](observer/Ambiguity.lean) uses the same
positive-edge reachability relation as [Resistance](../parts/discovery/Discovery/Resistance.lean).
Each response is an affine function of a probability. Exact edge differences
and these readings determine all values if and only if each component has
an anchor with unequal endpoint responses (nonzero slope). This criterion also
applies to infinite networks. Quantitative energy estimates retain their
finite-network hypotheses.


Imagine receiving a table of calibrated readings. Some entries never
arrive. Some have known error bars. Others may be wrong by any amount.
Can the same table fit two different explanations?

[Directional](observer/Directional.lean) turns the question into one test
for all pairs at least a chosen distance apart. Test every direction on
the circle at that distance. Count the available slots where the predicted
difference exceeds twice the error radius. Each direction needs more
such slots than the number of allowed erasures plus twice the number of
allowed corruptions. The factor of two comes from the two explanations
being allowed to blame different entries. The erasure mask is shared.
At equality the guarantee fails.

The same proof applies to two distinct models.

- In [gravity calibration](observer/Calibration.lean) both the coupling
  and the metric offset may change. The source, frame, parameter units
  and contraction settings are fixed. Any two constants give an algebraic
  solution. Whether it comes from a realizable metric is a separate question.
- In [real two-level tomography](observer/StateSpace.lean) distance is
  measured between pairs of axial probabilities. The requested distance
  must be positive and at most one. Opposite responses on the state disk
  realize every direction needed for the converse. For any prior giving
  both candidates positive probability, a slot passes the test exactly
  when every pair of probabilities allowed by the error bars gives positive
  expected information gain. This uses [binary gain](fuller/Gain.lean).

[CausalDesign](observer/CausalDesign.lean) gives one explicit source where
a null reading measures the first constant and a time reading measures
the second. The resulting recovery test matches two perpendicular quantum
settings. Each axis needs enough copies to survive the faults on its own.
The requested separation must also exceed the diagonal of the rectangle
whose sides are the two error diameters. Repeating a measurement cannot
remove this worst-case uncertainty.

### Which reports can reach the observer?

Changing frame preserves the answer when the emission and reception
events transform together and the calibrated labels stay fixed. Changing
the receiver's trajectory can change the answer.

On the [unit hyperbola](observer/Survey.lean) in one spatial dimension,
an emission can reach the receiver at some finite time exactly when its
position is strictly greater than its emission time in these coordinates.
The reception theorem also tests a particular deadline. For a finite
schedule the set of available records eventually stops changing. The
ever theorem applies the direction test to exactly this final set.

In split_schedule both kinds of report are emitted at time zero. The
first comes from position one and the second from the origin. A stationary
receiver at the origin has the whole design by time one. The accelerated
receiver misses the entire second axis forever. The example assumes
ideal delivery inside the light cone and retention after arrival.

### What did sphere packing contribute?

[PackingDesign](observer/PackingDesign.lean) projects the 240 unit
vectors of an optimal eight-dimensional kissing configuration onto a
two-dimensional plane. The projections are valid quantum settings in
the real disk. Coincident projections keep separate report labels.
The [E8 construction](../parts/synergetics/Synergetics/PackingVolume.lean)
supplies such a configuration.

The [second, fourth and sixth projection moments](../parts/synergetics/Synergetics/KissingDesign.lean)
combine into a polynomial that contributes at most one per visible
difference and zero at an orthogonal projection. Its total is 114 for
every unit direction. For a plane containing one code vector the
[126 orthogonal vectors](../parts/synergetics/Synergetics/KissingEquality.lean)
show that 114 is attained. The exact fault threshold counts each erasure
once and each arbitrary corruption twice. Their combined cost must be
below 114. Permanently inaccessible slots can conservatively be charged
as erasures.

| Schedule of 240 labelled readings | Exact expectations with erasures alone | Error radius 0.005 and axial distance one |
|---|---|---|
| Packing projection with one axis along a code vector | Up to 113 erasures, sharp | Still tolerates 113 erasures |
| Distinct directions clustered near the center | Up to 238 erasures, sharp | A pair can be ambiguous with all reports present |

The second schedule is a deliberately weak control. This comparison
does not establish optimality among all designs. The guarantee theorem
also accepts unequal radii. Charge each available slot nine times the
square of its error diameter divided by the squared target separation.
If the total charge including missing slots and faults is below 114,
recovery at the requested resolution is guaranteed.

The average_gain theorem addresses another experiment. Choose one
setting uniformly, keep its label and consider a binary outcome. Average
information gain in nats is at least the product of the two prior weights
times the squared axial separation divided by eight. The bound concerns
one labelled test. The recovery results above require calibrated
probabilities or bounded estimates. A single outcome does not supply
such an estimate.

## Which results depend on each other?

| Question | Read in this order | Boundary |
|---|---|---|
| Does the surviving order give the magnitude of the original squared interval? | [Intervals](observer/Intervals.lean), [Chain](observer/Chain.lean), [UnknownCount](observer/UnknownCount.lean), [ShapeGap](observer/ShapeGap.lean), [TieBreak](observer/TieBreak.lean), [HeightLoss](observer/HeightLoss.lean), [LossCollision](observer/LossCollision.lean) | Unit rectangular grid and exact surviving order. From four survivors, one loss is allowed, including either extreme. |
| What does a local gravitational test leave undetermined? | [Gravity](observer/Gravity.lean), [Conservation](observer/Conservation.lean), [Anchor](observer/Anchor.lean), [Calibration](observer/Calibration.lean), [Prediction](observer/Prediction.lean), [GravityNetwork](observer/GravityNetwork.lean) | A known source and fixed frame enter the algebra. Consistency of local estimates needs an additional constraint. |
| Where does the disk enter? | [Settings](observer/Settings.lean), [Born](observer/Born.lean), [Tomography](observer/Tomography.lean), [StateSpace](observer/StateSpace.lean) | Gyro controls and midpoint closure constrain settings. Probability assignments separately require nonnegativity, center calibration and equal mixing. |
| What can a shared reference reveal? | [PairRecovery](observer/PairRecovery.lean), [Copies](observer/Copies.lean), [Reference](observer/Reference.lean), [ReferenceGain](observer/ReferenceGain.lean), [Sampling](observer/Sampling.lean) | Real two-level pairs, independent calibrated reference. The concentration bound assumes independent bounded readouts with the specified expectation. |
| When do observers agree? | [Records](observer/Records.lean), [Arrivals](observer/Arrivals.lean), [Resolution](observer/Resolution.lean), [Agreement](observer/Agreement.lean) | Shared source identity, common erasure mask, bounded errors and ideal retention. The overlap and the union answer different questions. |

## How the proofs work together

1. [Network resistance](../parts/discovery/Discovery/Resistance.lean) supplies
   the sharp multiplier for the squared difference between inferred
   gravitational offsets relative to weighted edge error. Weights must be
   nonnegative and the two distinct sites joined by a positive-weight path.
   Local null tests allow any offset pattern. Zero edge error propagates
   agreement only along positive-weight paths.
2. [Gyro phases](../parts/synergetics/Synergetics/Gyrovector.lean) generate
   all planar rotations with at most two steps. One unit seed, an upper
   bound of one on the first coordinate, closure under those phases and
   equal mixing characterize the closed setting disk. The available
   control pairs still range over the open gyro disk.
3. [Fuller information gain](fuller/Gain.lean) applies to the binary
   match-or-mismatch report. With both targets given positive prior weight,
   expected information gain is positive precisely when their contrasts
   differ and the common reference contrast is nonzero. The sampling bound
   applies to the signed correlation, scoring a match as one and a mismatch
   as minus one. A weak reference can require many independent preparations
   for this sufficient guarantee.
4. [Two linear readings](observer/LinearReading.lean) now supply the same
   interpolation and error bound in gravitational prediction and disk
   tomography. The coefficients must be known. Nearly dependent readings
   can amplify errors even when the determinant is nonzero.
5. [Remote calibration](observer/ReferenceNetwork.lean) applies the same
   resistance bound as the gravity work to the reference contrast. A bound
   on the weighted sum of squared edge differences is an extra input.
   Multiply that bound by the resistance and take the square root to
   obtain a calibration radius. The graph compares references, not the
   underlying target states.

## What if the reference is calibrated somewhere else?

For two targets of distinct contrast with positive prior weights, consider
all normalized positive semidefinite remote references within that radius
of the anchor contrast. Every such reference gives positive expected
information gain exactly when the interval excludes zero. At equality the
maximally mixed reference is a valid counterexample. This is an exact test
using the interval alone. A particular network may supply more information.

[RobustGain](observer/RobustGain.lean) also gives a lower bound in nats.
Subtract the radius from the absolute anchor contrast and clip at zero.
Multiply by half the difference in target contrasts, square the result
and multiply by the two prior weights. In the example below, equal prior
weights guarantee at least 0.04 nats per binary report with that prior.

For a decision using only the anchor, subtract the radius from half the
separation of the two predicted signed correlations. A positive remainder
gives an exponentially decreasing error bound under the sampling assumptions
above. Ties count as errors. This is a sufficient test for this decision
rule. Positive expected gain by itself gives no such error guarantee.

For example, take target contrasts of minus one and one, anchor contrast
0.5 and radius 0.1. The remainder is 0.4. The bound at 47 independent
trials is about 4.66 percent. This is an illustrative calculation from
the theorem, not an observed error rate or a minimum sample size.

## What remains distinct

- The square tie in [ShapeGap](observer/ShapeGap.lean) needs the order
  statistic in [TieBreak](observer/TieBreak.lean). The earlier known-count
  theorem remains useful with larger losses and surviving chains.
  With unknown original count and up to two losses, a complete two by
  two grid can look like a two by three grid missing its middle column.
  Even knowing the original count of six and both surviving endpoints
  leaves ambiguity after two losses. The same four-event chain fits a
  one by six grid and a two by three grid, with squared interval magnitudes
  zero and two. With an incomparable surviving pair and known count, we
  have an ambiguity example for three losses. Whether two losses suffice
  under those stronger conditions remains open here.
- The state disk restricts which solutions are physical in
  the quantum model. The gravitational algebra permits every real pair.
- [Rank](fuller/Rank.lean) bounds the evidence required to reverse a
  probability ordering. A positive information gain alone does not certify
  a ranking change.
- [Clock loops](clock/ClockLoop.lean) isolate travel-time differences.
  Converting those records to curvature contractions is still open.

## Two archive connections

[ResidueObservation](gap29/ResidueObservation.lean) uses the supplied
Gap29-Lean archive. Its site_gap29 theorem identifies scale 10 as the
unique scale whose face-centered cubic site count increases by a rational
square factor at gap 29. No fixed finite menu of positive moduli can
recognize the hit on unbounded scales. Arbitrarily large non-hits agree
with scale 10 on its residues and the residues of every future site count.
The proof shifts the scale by a multiple of three times the product of
the moduli, accounting for the denominator in the counting polynomial.
Given the scale modulo eleven, one bit saying whether the scale exceeds
ten suffices. In [the two-vacancy calculation](../parts/synergetics/Synergetics/TwistExact.lean),
the theorem `seven` gives 29 as the first walk length at which the
two total counts differ. That length plays no part in this scale gap.

[Repricing](entropy/Repricing.lean) isolates the tangent inequality from
Project13-Entropy-Lean, src/Reprice.lean. At a fixed price vector, assume
the tangent upper bound holds for every shift in all prices. A positive
rank at zero column mass would contradict that assumption. The optimized
correction per column is the generalized relative entropy of its rank
against its mass. This replaces the squared difference of square roots
and strictly improves it when both inputs are positive and unequal.
At zero rank both corrections equal the column mass. This is a conditional
bound. The arithmetic tangent, the number-field model and any improvement
to the final abc statement are outside this proof.

The archive and [our entropy library](../parts/recon/Bridge/Entropy.lean)
share the same residual. In [Gain](fuller/Gain.lean), channel_floor now
bounds expected information from below by the product of the two prior
weights times the sum of the two squared differences of square roots of
report probabilities. This includes zero likelihoods. The existing
channel_bound supplies an upper bound for strictly ordered interior
probabilities. Both use natural log units.

### Building the two additions

Compile Repricing against the repository libraries. The full Project 13
archive targets Lean 4.34.1 and stays separate from this Lean 4.28 build.
For ResidueObservation, build CrossMath.Cluster and compile the following
sources from Gap29-Lean.zip in order, using its src directory as a Lean
root and the repository versions of CrossMath, GrossmanKatz and Synergetics.
Make the resulting modules available on LEAN_PATH. The archive is an
external dependency.

    Gap29Pell Gap29General Gap29Local Gap29 Gap29Family Gap29Search
    Gap29Exact GapFamilies GapTwoAdic GapLocalGlobal GCCSiteCounts

## What the wider build includes

The [Research import](Research.lean) also brings these studies into the
same Lean environment.

| Question | Sources | Scope |
|---|---|---|
| Which crystal distinctions survive averaging or a change of coordinates? | [Orbit averages](a00-n09/OrbitConsensus.lean), [vacancy reading](a08-n00/VacancyReading.lean), [rank reading](a08-n00/RankReading.lean), [E8 modes](e8/Modes.lean) | The E8 mode relations are hypotheses. |
| Which entropy and fitting estimates can be certified on finite data? | [Gasket logarithm](gasket/LogBound.lean), [gasket witness](gasket/GasketWitness.lean), [score transport](coupling/Score.lean), [strict fit](student/StrictFit.lean), [ranking](ranking/Ranking.lean) | The gasket witness is finite. Ranking takes bounds from an external computation. |
| What can a clock loop or stationary shell constrain? | [Clock](clock/ClockLoop.lean), [frame](warp/Frames.lean), [wall](warp/Wall.lean), [matching](warp/Matching.lean), [flat family](warp/FlatFamily.lean), [slope budget](warp/SlopeBudget.lean) | The shell results are conditional model calculations. The warp module is `warp.Frames` and the observer module is `Frames`. |

## Recovering geometry from costs

[Loop totals, extra measurements and phase](observer/Inverse/README.md)
asks what can be learned from an entire table of labelled bills and what
can disappear if only the minimum price is reported.

## Studies that still require archive sources

These eleven studies need private inputs. They are outside the regular
build, CI and research/Audit.lean, including ResidueObservation. The
listed hashes identify inputs for readers with access to the archives.
There is no public download in this repository.

| Required module | Affected studies |
|---|---|
| `EdgeRemainder` and `PathFloor` | [Uniform network](resistance/UniformNetwork.lean), [entropy bridge](EntropyBridge.lean), [collapse](coupling/Collapse.lean), [split](coupling/Split.lean) |
| `EdgeRemainder`, `PathFloor` and `Warp.ExploreRegrid` | [Paired grid](PairedGrid.lean) |
| `Warp.Explorer` or `Warp.Robust`, respectively | [Rare cells](RareCells.lean), [frontier](frontier/Frontier.lean) |
| `Pair` | [Intake](warp/IntakeBound.lean), [stability](warp/Stability.lean) |
| `Pair` and `Warp.JointFlux` | [Return gap](warp/ReturnGap.lean) |
| `GCCSiteCounts` | [Residue observation](gap29/ResidueObservation.lean), with build order above |

### Private input checksums

SHA256 below is for each source file as stored, before any change in line endings.
The Fusion archive includes identical copies of both resistance files under Fusion/.
Use the [separate bridge recipe](warp/RETURN-GAP.md) for ReturnGap so that the
Bridge declarations enter the environment only once.

| Archive or recipe | Member or generated file | SHA256 |
|---|---|---|
| Lean-Research-Archive.zip | Lean-Research/05-Resistance/Project/EdgeRemainder.lean | 9e01cfe7642c8ddf2824e5af1d18f58642c621ef99503a5381ea043474f71a3b |
| Lean-Research-Archive.zip | Lean-Research/05-Resistance/Project/PathFloor.lean | 6a8eb99ae9079b2a582b8534fe3ba21423f41b24e3888499b816184a0c543f36 |
| Warp-Fusion-Lean.zip | Fusion/Warp/ExploreRegrid.lean | 2568c617f7568e9de3da95298e81acee94a75e70bdb1eaabb989be204559559a |
| Warp-Fusion-Lean.zip | Fusion/Warp/Explorer.lean | ecbe696ec43feaee6dc0561b6bec4c1a79b48d694a757c56e5971eb38d540608 |
| Warp-Fusion-Lean.zip | Fusion/Warp/Robust.lean | f5628c20a87e1b78517cf7bda7f0b69fe9ccf751cdcf05242d9a9c63b3c7dfa3 |
| Warp-Fusion-Lean.zip | Fusion/Warp/JointFlux.lean | 23aa1c8869992e3d66832c267e55b277db08ef9e1616786ce153fa560afbbf19 |
| Gap29-Lean.zip | Gap29-Lean/src/GCCSiteCounts.lean | 2d5e27848adc5959dc9473c56e9ceb6e8b6c641554fdeda8ca3d2c96927d6d5a |
| [Lab and Drive recipe](warp/INTAKE.md) | Pair.lean | 837372e279e28b066e2abe84e673ba28c773d745100e57743ef478d66d7e663c |

The [resistance helper](resistance/archive.py) accepts the resistance
ZIP path and an optional Lean 4.28.0 executable (default `lean` on PATH).
Run it in an empty directory with the pinned Mathlib on LEAN_PATH.
It checks both sources before invoking Lean. It needs hard-link support and
refuses to overwrite either output. The two files appear one at a time.
If the second link fails, the first can remain. Use the pair only after
a successful exit with ARCHIVE_READY. Retry in a new empty directory.
See the [coupling commands](coupling/README.md).

The Fusion ZIP digest is in [ReturnGap](warp/RETURN-GAP.md). The Gap29 ZIP digest is
9bd13272b6537fadc5dc97cb416fbdc08fbb2ba0fcecc5ca6162ce9c4a7ef485.
