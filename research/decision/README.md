# Which measurement is worth buying?

A bright spot could be a sky source, a detector ghost or a flare. In
[sky.json](sky.json), the observed brightness rules out the flare. The
two survivors predict exactly the same brightness. Another exposure of
that kind cannot resolve the question in this model. A telescope roll
costs two loss units and separates them. A spectrum would cost seven.
The best immediate action, deferring, has worst loss six. The planner
selects the roll and guarantees a saving of four against that baseline.

The sky and physics examples are synthetic. The [Kepler replay](REPORT.md)
uses archived flux measurements. The [eight-star follow-up](MULTISTAR_RESULTS.md)
fixes accuracy and coverage targets before choosing observation budgets.
It includes the full replay command and the failed confirmations. The software compares a supplied finite
set of explanations. It cannot detect a missing explanation that fits
the records equally well.

For the [claim sensitivity audit](OBSERVATORY.md), run
`python -B claim_check.py`. The apparent twofold budget advantage
depends on how stars are weighted. Both leading schedules passed at
16 readings on later events.

See [two published examples](PAPER_CASES.md) for an exact test of
sensitivity to one recorded choice and an Atari benchmark comparison.
Run `python -B paper_cases.py` to reproduce both from the counts.

## Data and credit

The Kepler mission collected the observations. We retrieved them through
the [Mikulski Archive for Space Telescopes](https://archive.stsci.edu/publishing/mission-acknowledgements)
at the Space Telescope Science Institute. NASA's Science Mission
Directorate funded US institutions on Kepler. AURA operates the institute
under NASA contract NAS5-26555. The FITS files stay at MAST. The file
lists and digests identify the inputs. The scores in results.json,
selection.json and curves.csv come from the local replays. Fetch into a
cache on a filesystem supporting hard links. A failed download can be
retried without replacing an existing entry.

The eight rows in [stars.csv](stars.csv) come from the
[Kepler Objects of Interest cumulative table](https://doi.org/10.26133/NEA4).
We used the NASA Exoplanet Archive, operated by Caltech under contract to
NASA through its Exoplanet Exploration Program. See
[Christiansen et al. (2025)](https://doi.org/10.3847/PSJ/ade3c2) and
[the selection query](MULTISTAR.md).

The game scores in [atari.csv](atari.csv) are measurements transcribed
from [Mnih et al. (2015), Extended Data Table 2](https://storage.googleapis.com/deepmind-media/dqn/DQNNaturePaper.pdf#page=11).
The loss tables and predicted readings in sky.json and physics.json
are invented examples.

## Sifting scientific archives

Use the planner to prioritize which existing measurements could separate
specific explanations, and to identify missing calibration information.
Keep all eligible studies in the review record, including those that
cannot resolve this particular question. A measurement can be valuable
for a different outcome. The tool does not replace experimental design,
risk-of-bias assessment, uncertainty estimation or meta-analysis.

Before inspecting outcomes, group studies by the same scientific target,
units, population and measurement model. Track shared samples and
systematic offsets. Two readings from the same instrument can cancel a
common offset. Independent instruments need a justified bound on their
relative calibration before applying that rule. See the
[worked observer comparison](../observer/PHYSICS.md). Unknown uncertainty
is a reason to flag a comparison for review.

Record every question and search attempted. A pattern discovered while
searching across many datasets is exploratory. Check it on untouched
studies with a frozen rule and appropriate control for multiple testing.
Keep contradictory results visible. For evidence synthesis, see the
[Cochrane Handbook on combining studies](https://www.cochrane.org/authors/handbooks-and-manuals/handbook/current/chapter-10).

## Workflow for reviewing an old paper

1. Record the exact scientific claim, data release, units and the
   decision it informed. Extract competing predictions and uncertainties
   from sources public before the observations. Have a second reader
   check each number against the original. Separate point forecasts
   from composite hypotheses and identify shared systematic errors.
2. Freeze the comparison before opening outcomes. Include the strongest
   simple rule, a no-data answer and an equal-cost control. Reserve a
   reference measurement that the strategy cannot use. Name all
   exclusions, abstentions and how mistakes are priced.
3. Encode targets, actions, losses and candidate readings. Use hard
   bounds only when justified. A standard deviation is not a hard bound.
   Test just below and at the limiting precision. If the model conflicts
   with the records, report the conflict before revising assumptions.
4. Replay on held-out records. Count attempted and usable observations,
   test both directions of the claim and report failures at the same
   cost. Keep later sensitivity analyses separate. Preserve identifiers,
   checksums, commands, exclusions and results.
5. State what still depends on the model. A smaller sample for a
   narrower question does not establish that the original experiment
   wasted data. Leave unmodeled questions open.

## Run the planner

From this directory with Python 3.12 and its standard library, run

```sh
python -B decide.py sky.json
python -B decide.py physics.json
python -B test_decide.py
```

For an existing table, append records with
`python -B decide.py sky.json --csv observations.csv`. An empty value
is missing. For example, this follow-up resolves the sky case.

```csv
test,value
roll,0.9
```

The command is stateless. After buying a measurement, append its result
and remove its name from `costs` unless another trial is available. Use
separate names for multiple future trials. Past costs are sunk.

### Data contract

- `targets` maps every candidate world to its answer. Multiple worlds
  can have the same answer.
- `loss` gives a row for each available action and a column for every
  world. Specify every entry as a finite nonnegative number, including
  the cost of deferral if allowed.
- `tests` gives each measurement a predicted center for each world in
  `means` and one nonnegative absolute `radius` for the entire row.
  The interval includes its endpoints. The field name `means` denotes
  model predictions. The radius is a hard bound on the reported value.
  Standard deviations alone are insufficient. A `difference` instead
  names two inline settings. The reported value is first minus second.
  Within that pair an identical additive offset cancels and radii add.
- `observed` lists previous test names and values. Use an empty list
  to start with only CSV records. Null values in JSON count as
  missing. An inconsistent history fails with the least common increase
  of all past radii required to admit any candidate. Check the model
  before accepting such a change.
- `costs` lists only future tests, with one nonnegative cost per use.
  Costs and losses use the same units. The planner minimizes worst-case
  total loss over deterministic adaptive strategies. A Bayesian expected
  loss objective would additionally need a prior and an outcome model.

Use comparable units for a uniform increase of past radii, standardizing
the inputs first if necessary. Numerical inputs may be decimals or
quoted fractions. Exact rational outputs appear as strings. The CSV is
streamed. Processing past rows is linear in records times worlds. The
search over future tests can grow exponentially. Use a small menu of
candidate experiments after extracting the desired measurements.

### Read the six outputs

| Output | Interpretation |
|---|---|
| recoverability | Which worlds and answers remain? Uniqueness needs just one distinct answer. |
| information_deficit | How many fixed-length bits could name any surviving answer if the sender knew the truth and the record? This counts labels, not samples. |
| evidence_stability | How much must past radii expand, or how many observations must be dropped, to admit a different answer? When does the best immediate action first cease to be optimal? |
| quality | For each future test, the radius must be strictly below the reported threshold to separate every cross-answer pair on its own. Zero means impossible. Null means no such pair remains. |
| next | Which experiment minimizes guaranteed total cost with optimal follow-ups? Each branch shows one example reading for a distinct surviving set. |
| stopping | Would any strategy strictly improve on acting now? The comparison includes test costs and later decisions. |

In the stability output, `entry` is the uniform increase needed by
each world and `violations` counts its incompatible rows. For a difference,
apply the increase once to the sum of the two radii. For example, a
weak contrast of 1 in [physics.json](physics.json) needs a further
1/2 of combined radius to admit the other answer. Increasing each
setting radius by 1/4 has that effect. A zero
different-answer margin means ambiguity already exists. Null means a
rival never enters or the action stays optimal. Action stability tests
all admission events, including ties. It concerns the original immediate
action, not the acquisition policy. Worlds sharing a label can have
different losses, so a decision may benefit from further observations
even when its scientific label is known. Conversely, high test costs can
make stopping optimal despite unresolved ambiguity.

## From a measurement to a stopping rule

[Decision.lean](../observer/Decision.lean) uses the same set of surviving
worlds for its decision and information questions. Each candidate reading
retains worlds inside its error interval. The next step can depend on that
reading. The following results apply to that mathematical recursion.

1. `stable_iff` tests whether every different answer still violates
   some earlier interval after expansion. `quality_iff` gives the sharp
   single-test threshold, half the smallest cross-answer prediction gap.
2. `refine_budget` proves that removing candidates or improving precision
   preserves any achievable guarantee. It holds the loss model, test menu
   and costs fixed.
3. `bellman` compares the immediate price with each test cost plus its
   worst reachable continuation price, assuming exact continuation prices
   and attained maxima. `stop_iff` characterizes the absence of a strictly
   cheaper feasible plan. Taking a measurement is optional.
4. `adaptive_iff` connects this search directly to information deficit.
   With unit loss for a wrong answer, nonnegative test prices and a total
   budget below one, success is equivalent to reaching only terminal
   records with enough remaining budget and enough bit strings to name
   every possible answer. A trustworthy sender knows the final record
   and the true world. At zero extra bits each terminal answer must be
   unique. The equivalence holds at every finite horizon. Arbitrary
   loss tables still use the decision recursion. Counting labels alone
   does not optimize those tables.

The Python implementation enumerates interval endpoints and one interior
point per gap. Between endpoints no candidate can enter or leave.
A test with an outcome retaining every world cannot improve the worst
case because acting without it preserves every later option. Tests with an outcome retaining every
world are discarded even when free. Among the remaining choices, ties
favor stopping, then alphabetical names. The code assumes independent freedom
to vary the bounded errors at successive tests, with one world fixed
along a path. It does not assume a probability distribution. Encode
persistent nuisance parameters as part of the world when necessary.

The [tests](test_decide.py) compare the planner with direct exhaustive
search on small integer examples. Another test uses two binary
measurements whose parity determines the answer. Neither alone justifies
its cost. Buying both does. Lean checks the mathematical results.
The Python implementation has separate tests, not a formal refinement
proof. See also [prior work on exact test sequencing](https://proceedings.mlr.press/r13/liu15a.html).

## A shared calibration problem in gravity and quantum measurements

[DualReading.lean](../observer/DualReading.lean) proves a stronger result
for a continuous scalar target. Suppose each channel responds linearly
to changes in the target, with known sensitivity and an arbitrary offset
common to all channels within a report. Different explanations can assume
different offsets. Each channel also has a bounded individual error.

With a finite design and attainable target gaps filling a sufficiently
long interval, the **best pair suffices**. Subtract two readings,
subtract their predicted difference at a known reference, divide by
their sensitivity difference and add the reference target. The worst
error guarantee for this estimator is the sum of their radii divided
by the absolute sensitivity difference. A requested error is possible
exactly when some distinct-sensitivity pair meets that bound, subject to
the range condition in `finite_iff`. No number of equal-sensitivity
channels removes an unrestricted common offset.

- For the fixed-source, fixed-coupling algebraic gravity solutions the
  target is the additive metric constant. The sensitivity is the metric
  evaluated on the probe direction. A normalized time-axis contraction
  has sensitivity one. A null contraction has zero, so it can act as an
  offset reference even though it carries no direct signal about the
  constant.
- For the [two-rebit mixture](../observer/PhysicalRecovery.lean), the
  target is a mixing probability. The joint expectation has sensitivity
  given by half the trace contrast against the hidden matrix direction.
  A chosen joint effect has sensitivity one and a product reference
  has sensitivity zero. A constant estimate of one half already attains
  error one half. Below this error the pair criterion is necessary and
  sufficient. Exact expectations are inputs, not individual outcomes.

[physics.json](physics.json) tests two possible normalized target values,
0.25 and 0.75. Known baselines have been subtracted. Each contrast is a
unit-sensitivity channel minus a zero-sensitivity reference. With radius
0.125 on each, the resulting intervals touch at 0.5. With 0.12 on each,
the combined radius is 0.24 and the cases separate. The example compares
two hypotheses. The continuous theorem separately handles every target
in the stated range. These models share an inference problem. This
does not identify their physical laws.

[UnifiedProbe](../observer/UnifiedProbe.lean) extends this comparison.
For the specified nine product readings on two real two-level systems,
the compatible states are exactly a one-parameter family of mixtures.
All binary measurement expectations on it produce the same set of
response tables as the calibrated gravity probes, and conversely.
This requires a known source and coupling, an imposed finite positive
range for the metric coefficient, and freedom to choose settings and
calibration baselines. Each column is a straight line in the normalized
parameter with freely chosen endpoint values between zero and one.

With an unknown offset shared across those normalized readings, two
complementary probes give the best worst-case absolute error. It is the
smaller of the per-reading error bound and half the normalized range.
Even infinitely many probes cannot beat it if all their errors can line
up adversarially. Quantum expectations are already inputs. The theorem
does not bound the number of particle detections needed to estimate
one expectation or equate the underlying dynamics.

## What the five investigations established

**Geometry and topology.** [PatchGeometry](../observer/PatchGeometry.lean)
recovers squared chord distances from disagreement frequencies when
visibility is known and positive. At unit visibility `planar_iff` tests
whether three correlations can be realized by planar unit directions.
It uses a vanishing Gram determinant with the specified correlation
bounds. Unknown visibility can hide different distances.
[ObservationTopology](../observer/ObservationTopology.lean) constructs
a topology from agreement on finite sets of discrete tests. For a
nonempty world type, full recovery of the world is equivalent to disjoint open neighborhoods for
distinct worlds. Infinite binary histories show that complete separation
does not ensure any finite record isolates a history. These results do
not determine ambient physical dimension or spacetime topology.

**Overlapping observers.** For three unbiased binary pair tables, matching
one-bit marginals can coexist with impossible joint data. The three
disagreement rates must satisfy all triangle inequalities and sum to at
most two. These conditions are sufficient as well. See the
[Joint Distribution Theorem of Suppes and Zanotti (1981), p. 197, equations 10 and 11](https://suppescorpus.stanford.edu/sites/g/files/sbiybj32751/files/media/file/when_are_probabilistic_explanations_possible_215.pdf#page=7).
For signs with mean zero, each pair correlation equals one minus twice
its disagreement rate. Substitution gives the same four inequalities
as [joint_iff](../observer/PatchGeometry.lean). Even compatible pairs
can hide opposite triple parities. In the stated disk preparation model
every triple admits a classical joint table precisely up to visibility
two thirds. Above it three directions separated by 120 degrees give a
counterexample. This is a joint per triple of separate experiments.
Neither simultaneous measurability nor a general quantum rule follows.
See [Kunjwal on joint distributions](https://arxiv.org/abs/1410.7760)
and [Hardy and Wootters on real quantum theory](https://arxiv.org/abs/1005.4870).

**Gravity.** Under nine local balances, the gradient of the inferred
term equals coupled source divergence minus the Bianchi defect. Assume
compatible linear differential operators, a zero gradient exactly on
constants, the contracted Bianchi identity and nonzero coupling.
Then one global constant exists exactly when the source is conserved.
The frame, local balances and differential identities are inputs.
This is not a construction of curvature or spacetime from raw information.
See [Jacobson's physical assumptions](https://arxiv.org/abs/gr-qc/9504004).

**Resistance.** [StableKnowledge](../observer/StableKnowledge.lean)
gives the exact open energy budget preserving a strict winner over
positive normalized updates. For every rival compare the squared
initial log-weight gap with the budget times effective resistance.
A tie counts as failure. This assumes a connected effective network and
a specified one-second resistive readout of log-odds changes. It is a
model of update cost, not a universal thermodynamic cost of belief.

**Persistence.** For an existing guarantee over all scalar prediction
families and questions, count each old slot lost or made less precise
once. Add new erasures and twice new corruptions. The sum must fit
inside the old allowance of erasures plus twice corruptions, except when
the old allowance already covers every old slot. The condition is sharp
for uniform transfer. Specific models can do better. The causal theorem
covers later observers retaining the old readings with no loss of
precision and no larger combined fault allowance.

These results address identifiability and worst-case decisions. They
do not provide a significance level, calibrate unknown systematics,
correct for searching many targets, or establish scientific priority.
