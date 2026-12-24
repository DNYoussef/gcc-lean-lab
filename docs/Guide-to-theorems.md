# A guide to the theorems

**Can a measurement look decisive while missing the answer?** Try
[`collision`](/research/crystal-vacancies/VacancyReading.lean#L59). Two pairs of vacancies both give 1202. Check the
coordinates in [`collision_resolved`](/research/crystal-vacancies/VacancyReading.lean#L70). A different probe separates
those very pairs. The first reading still fails. For the conditions under
which a relabeling really does preserve the test, see [`transport`](/research/crystal-vacancies/RankReading.lean#L61).

**Starting with an old folder name?** Find the letter and number code in
the [lookup table for all 22 renamed studies](/research/study-index.md#look-up-an-older-study-id).
The table uses capitals. Its links open the current drafts. The folder
name in each path gives the new location. In the [same index](/research/study-index.md),
find the study title under its question to open the review beside it.
Each review record gives the SHA256 of the draft it covered. Compare
it with the current draft using LF line endings. Some drafts have
changed since review.

For example, the [orbit consensus draft](/research/orbit-consensus/balanced-block-consensus.md)
keeps its old identifier. Its closing link opens BOUNDARY.md, which points
to [joint observation and exact consensus](/research/orbit-consensus/e8-joint-observation-boundary.md)
for the full note.

Each code link goes to a declaration. Read its assumptions before the
conclusion. If a line moves, search the file for the displayed name.
The [original theorem map](/docs/THEOREM_MAP.md) covers the early calculus
and its historical tag.

## Where to look when a folder name gives little away

* **Decisions.** To plan a measurement, start with the
  [experiment planner in research](/research/decision/README.md). To
  study when to pay for the next reading, open the
  [decision models in studies](/studies/decision/README.md).
* **E8.** The [mode recovery draft](/research/e8-mode-recovery/contact-and-orthogonality.md)
  supplies five pairs of readings. In [the separate E8 module](/research/e8/README.md),
  [`interpolate`](/research/e8/Modes.lean#L55) fits any values on those
  pairs and [`not_affine`](/research/e8/Modes.lean#L61) rules out selecting
  a single mode with an affine formula. The proof takes the pairs as given.
  For rotated measurements use the [tensor study](/research/e8-tensor-readings/conditioning-and-orientations.md).
* **Track1A and HendrickxDeps.** For two linear rounds that deliver the
  exact average at all 240 nodes on every input, count the largest number
  of nonzero coefficients in any row in each round. In HendrickxDeps,
  [`two_round_240_budget`](/parts/connections/Connections/HendrickxDeps/SupportBound.lean#L154)
  shows that the two counts sum to at least 31. Track1A contains the
  [`hendrickx_two_round_budget`](/parts/connections/Connections/Track1A/HendrickxBound.lean#L57)
  arithmetic step assuming their product is at least 240.
* **Track1B.** A fourth-degree polynomial can vanish on every multiple
  of all 240 E8 roots ([`quartic_all_240`](/parts/connections/Connections/Track1B/Blind.lean#L158))
  and still take the value one elsewhere ([`quartic_witness`](/parts/connections/Connections/Track1B/Blind.lean#L167)).
  In the [Connections index](/parts/connections/README.md), "More questions
  with checked examples" links to reading guides. The next section,
  "Modules added on 2026-12-16", lists those additions and what each proves.
  Look there for `Track1B.Blind` and `Track1B.RingKick`.
* **`student`.** In the fitting problem, a weighted curvature sum is
  strictly positive under the sample, projection and nonzero direction
  assumptions in [`positive`](/research/student/StrictFit.lean#L92).
  The calculation starts from the given curvature formula.
* **`entropy` and `gasket`.** For a cost correction given a uniform tangent
  bound, see [`reprice`](/research/entropy/Repricing.lean#L53). For an example
  where projected entropy exceeds two twenty-sevenths of graph energy, see
  [`strict_gap`](/research/gasket/GasketWitness.lean#L129). The latter
  is a finite example. A continuum limit needs another argument.

## What can an observer recover?

**How many mistakes break a count?** On a rectangular event grid with
14 original sites and one missing, [`fourteen`](/research/observer/Damage.lean#L194) recovers the magnitude
of the squared interval from the number of reported incomparable ordered
pairs. At most 14 errors are allowed. More than 14 reports means six,
otherwise zero. At 15 errors, [`sharp`](/research/observer/Damage.lean#L223) exhibits both answers with
the same report count. The sign requires separate evidence. With a
trusted ordered subset, [`certified_chain`](/research/observer/Certificate.lean#L16) gives another test.
[`witness`](/research/observer/Certificate.lean#L50) is a concrete input to that test.

**When is a single bit enough?** Count common neighbors of each pair both
before and after including each vertex in its own neighborhood. An encoding
recovers every finite labelled simple graph exactly when it distinguishes
each count from the count two higher. Read [`classification`](/parts/recon/Recon/Universal.lean#L158) for
the test, then [`four`](/parts/recon/Recon/Universal.lean#L245) for the four Boolean answers. Parity fails.

**How many observations reveal a lattice position up to symmetry?**
[`sharp`](/parts/synergetics/Synergetics/WalkRefinement.lean#L135) gives the first refinement depth at which equal colors
mean exactly equal orbits. [`uniform_threshold`](/studies/connected/Adelic%20Evidence/InformationInRefinement.lean#L103) locates the same
transition by the disappearance of conditional entropy under uniform
sampling. [`crystal_threshold`](/studies/connected/Shtukas%20and%20Tensor%20Geometry/LocalRecords.lean#L83) gets it from a distance under explicit
laws. For the step that makes those laws useful, [`nested_distance`](/studies/connected/Shtukas%20and%20Tensor%20Geometry/NestedDistance.lean#L67)
equates squared distance with an entropy difference when one observation
refines the other. [The distance assumptions](/studies/connected/README.md)
still need justification in any proposed application.

**Can two calibrations explain one reading?** Use a positive value, first
derivative and second derivative. Multiply the value by the second
derivative and divide by the square of the first. [`orbit`](/parts/discovery/Discovery/Calibration.lean#L112) shows
when gain and time scaling explain the difference. With bounded relative
errors, [`fits_iff`](/parts/discovery/Discovery/Calibration.lean#L196) uses the square of the allowed stretch for one
model against a reading. [`ambiguous_iff`](/parts/discovery/Discovery/Calibration.lean#L243) uses its fourth power when
two models each get their own adjustment.

## Which changes of coordinates matter?

**Is the scale unique?** For continuous strictly increasing generators
of the same family of means, [`affine_unique`](/parts/gk/GKRelatives/QuasiArithmetic.lean#L853) leaves only a positive
rescaling and a shift. [`KN.normalized_unique`](/parts/gk/GKRelatives/QuasiArithmetic.lean#L1028) fixes two anchors
under the stated mean axioms. For continuous functions on intervals,
[`IsAverage.unique`](/parts/gk/GrossmanKatz/Averages.lean#L786) gives the related uniqueness test using positive
additive interval mass. That proof assumes the averaging laws.

**Can samples miss a whole change?** [`gradient_endpoint_iff`](/parts/gk/GrossmanKatz/Meta.lean#L685)
characterizes when endpoints determine the interval gradient for every
smooth path. The output weight must be constant there. Under a varying
weight, [`hidden_path`](/studies/connected/Matching%20equations/HiddenPath.lean#L119) constructs a smooth path whose value and
derivative vanish at every prescribed finite sample and both endpoints,
yet the weighted integral of its derivative can be any requested number.
Compare [`gradient_range`](/studies/connected/Matching%20equations/CommonScale.lean#L190) for what a common change of both weights
can do at fixed input mass.

**How could two clocks give the same midpoint calculation?**
[`sameStages`](/studies/flatten/Invisible/InvisibleClock.lean#L61) matches the states at every step and midpoint. The
field, state chart, signed clock span, sampled physical times and reciprocal
clock derivatives must agree as specified in the file. Matching time
samples alone omits a factor. Compare the cubic clock's
[`cubicSamples`](/studies/flatten/Invisible/InvisibleClock.lean#L186) and [`cubicSlope`](/studies/flatten/Invisible/InvisibleClock.lean#L189).

**Can a formula reverse which solver wins?** In the [power-law example](/studies/powers/costs/README.md),
one step with squared state competes with five ordinary steps. Under the
one-part-per-million acceptance rule, [`frontiers`](/studies/powers/costs/AllCounts.lean#L65) leaves exactly
these two work and size choices. [`optima`](/studies/powers/costs/AllCounts.lean#L70) identifies each switch
and its tie. At a size price of 18 the reduced bill favors five ordinary steps and the literal bill favors one squared-state step
([`opposite18`](/studies/powers/costs/AllCounts.lean#L76)). At 32 they both favor five ordinary steps
([`same32`](/studies/powers/costs/AllCounts.lean#L83)). The proof covers every positive integer step count
on the stated chart menu. An exact linearizing power lies outside it.

**What if the solver never returns an answer?** In a separate
[study of 23 failed trial pairs](/studies/powers/forecast/New%20equations/Domain%20failures/README.md),
one backward step proposed a negative state in the new coordinates
at the midpoint. Both implementations stopped before the second slope
calculation. The original continuous solution stayed positive.

## When is there enough evidence to stop?

**Knowing a price can leave a tie unresolved.** In the two-option
example [`hiddenTie`](/studies/powers/evidence/Price/PriceValue.lean#L59), seeing one pass at price seven determines the
price and leaves the other pass unknown. To know every cheapest winner
under all completions of the unseen pass labels, read [`necessary`](/studies/powers/evidence/Proof/PriceEvidence.lean#L43)
and [`enough`](/studies/powers/evidence/Proof/PriceEvidence.lean#L74) together. Every setting priced at or below the winning
price on any bill needs a label, even if it fails. If nothing passes
and at least one bill is requested, every setting needs a label.
[`shortest`](/studies/powers/evidence/Proof/PriceEvidence.lean#L228)
compares the length of a completed run with any sufficient list under
this information model.

**What if exact errors matter?** [`passBitsInsufficient`](/studies/powers/evidence/Strict/StrictEvidence.lean#L167) keeps
all pass decisions and the selected error unchanged while turning a
strict win into a tie. [`lostTies`](/studies/powers/evidence/Proof%20of%20a%20cut/Cut.lean#L66) shows how raising every acceptable
error to the tolerance can erase strict dominance. Decide which ties
matter before dropping an option.

**What does repeating a report buy?** [`repeated`](/studies/connected/Matching%20equations/RepeatedReports.lean#L14) gives the increase
in a smooth maximum as the positive smoothing parameter times the natural logarithm of
the number of copies. [`pooled`](/studies/connected/Matching%20equations/RepeatedReports.lean#L33) cancels the effect when copy groups
are known. Identifying which reports share a source remains a separate
task.

## What changes when one rule must work for everyone?

**Can every pair be distinguished?** Three worlds and two public answers
suffice to expose the problem. [`onePair`](/studies/passages/Voice.lean#L106) gives a rule for each
chosen pair. [`triangle`](/studies/passages/Voice.lean#L116) rules out one rule for all pairs together.
[`separateActions`](/studies/passages/Voice.lean#L88) gives a different obstruction when hidden worlds
require different actions to produce the same public response.

**How much overlap prevents conflicting decisions?** For two voting
rosters and a fixed bound on unreliable voters, [`threshold`](/studies/passages/Roster.lean#L155) says
the two required vote counts must sum to more than the size of the union
plus that bound. Equality can fail. The statement concerns consistency
under the model. It supplies no criterion of legitimacy.

**Can every history continue?** For a nonempty partial order of histories,
[`sharedIff`](/studies/passages/Continuing.lean#L16) characterizes common continuation by connectedness and
the ability to rejoin forks. [`everyRequest`](/studies/passages/Continuing.lean#L82) needs a stronger
response rule that also makes strict progress. The [reading guide](/studies/passages/README.md)
distinguishes these formal models from claims about the books.

## Which geometric conclusions survive a change of assumptions?

**Seven contacts or nine?** In a particular nine-contact assembly,
[`sharp`](/studies/passages/HalfConclusion.lean#L54) permits different sizes and excludes equal sizes. For
five congruent regular tetrahedra with no corner common to three,
[`maximum`](/studies/passages/HalfSeven.lean#L141) proves the seven-pair limit and realizes it. The
construction counts shared corners. Touching faces alone would define
a different question.

**Does moving one joint cause a flex?** [`rigid_iff`](/parts/crossmath/Observations/Joint.lean#L351) checks a cubic
for the stated twelve-joint framework as one placement changes. It tests
first-order rigidity. It allows the new placements to have different bar
lengths. A finite motion preserving the original lengths requires another
argument.

**What do E8 counts actually count?** [`contacts`](/parts/synergetics/Synergetics/PackingE8.lean#L405) gives 240 contacts
per member of the constructed packing. For 240 unit vectors in eight
dimensions, [`row_total`](/research/orbit-consensus/OrbitConsensus.lean#L90) counts 60 vectors
orthogonal to both a chosen vector and its quarter-turn image.
Distinct sites must have dot product at most one half. The turn must
permute the sites, preserve dot products and send each vector to its
negative when applied twice.
[`e8_four_orientations_needed`](/parts/connections/Connections/FisherOrientation/OrientationBound.lean#L180) asks how many orientations
can span all 330 dimensions of homogeneous quartic coefficients in
eight variables. Suppose each orientation supplies 120 vectors and
each span contains the same 36-dimensional subspace. Each can add at
most 84 dimensions beyond that common part. Three cover at most 288,
so at least four are necessary. The proof does not construct four
that suffice.

**Which direction does the volume move?** [`jitterbug_volume_not_antitone`](/parts/synergetics/Fuller/Counts.lean#L370)
and [`jitterbug_volume_not_monotone`](/parts/synergetics/Fuller/Counts.lean#L381) rule out both monotonicity
directions for the stated formula on the interval from one to eight
fifths. The source distinguishes verifying that formula's behavior from
deriving the formula from a physical object.

## Which physical statements are conditional?

**How far should a ring of four oscillators be perturbed?**
[`optimal_kick`](/parts/connections/Connections/Track1B/RingKick.lean#L345) maximizes the smallest normalized separation of
three predicted rates between zero and ninety degrees. The best angle
has cosine two thirds. With zero coupling the actual rates all vanish.
On a different question, [`big`](/parts/kuramoto/Kur/FineFlow.lean#L242) bounds a cluster by 65 percent of
the population if another cluster is present. It requires a local energy
minimum, symmetric weights between zero and one, row sums at least
70.8 percent of the population and offsets within 0.00005 radians of
quarter-turn phases.

**What does a wall bound say?** [`geometric_action`](/research/warp/Wall.lean#L111) retains a
radial weight after changing to log radius. [`source_tradeoff`](/research/warp/WarpAdvance.lean#L285)
relates a specified source floor to the constant-cap optimization.
For one specific increasing cap on radii from one to two,
[`realized`](/studies/warp/Proofs/Ramp.lean#L67) supplies the wall
and [`ramp_bound`](/studies/warp/Proofs/RampCost.lean#L45) gives a cost of at least 1114 divided by 375
plus a penalty for deviating from its slope. The [scalar models](/studies/warp/README.md)
leave physical realizability open. The [radiating shell](/research/observer/INTERIOR.md)
uses a different model.

**Can a wall with flat faces attain the same minimum?** For the radial cost
with fixed positive inner and outer radii, requiring zero slope at both
[flat faces](/research/warp/FLAT-FACES.md) makes every admissible wall
cost strictly more than the unrestricted minimum. The excess can be
arbitrarily small. An additional bound on how fast the slope can drop
from the inner face gives a positive lower bound on the excess.

**Which assumptions enter the clock and shape comparisons?** The
[clock loop](/research/clock/README.md) pairs two pulses on the same
stationary guide with equal optical density and opposite tilt density.
The calculation assumes that pairing. The separate
[ranking of shell shapes](/research/ranking/README.md) compares a fixed
menu using five peak scores. Lean checks the comparison given bounds
supplied by an external calculation.

## How to check what you read

Use the [lab build instructions](/README.md) for the main libraries,
[research audit](/research/README.md) for selected research results and
[companion check](/studies/README.md) for the studies. Each checks a
different source set. For a short filename such as Calibration or
Decision, keep the full path. The studies README lists the four
renamed imports used by its isolated checker. A passed proof establishes
the stated implication. Deciding whether its hypotheses fit an experiment
still takes evidence from that experiment.

### When the public build stops short

The [archive dependency table](/research/README.md#studies-that-still-require-archive-sources)
lists eleven studies outside the routine research build and audit.
Three short folder names are particularly easy to misread. The three
Lean files below are the only direct links in this guide to those eleven
studies. Rebuilding them needs the listed inputs. For other research links,
check the imports and audit entries before assuming a result is covered.

* **gap29** asks whether the ratio of two lattice site counts 29 scales
  apart is a rational square. Given the imported classification,
  [`one_more_bit`](/research/gap29/ResidueObservation.lean#L45) uses the
  remainder modulo eleven and whether the scale exceeds ten.
* **frontier** concerns a thin shell. For a feasible point and positive
  response floor, [`frontier`](/research/frontier/Frontier.lean#L29) gives
  a greatest feasible point where the response meets that floor.
* **resistance** uses a network with a distinguished path. With path
  energy at most one, [`excursion`](/research/resistance/UniformNetwork.lean#L23)
  bounds the squared change from the start to any site on that path by one.
  The [coupling argument](/research/resistance/COUPLING.md) explains
  how to compare masses on two trees. Its prose goes beyond the finite
  entropy estimates checked in Lean.
