# Generator Coordinate Calculus in Lean

What changes when you change coordinates? What can you still recover when
a measurement throws information away? This library studies both questions
using generated calculus, geometry, finite networks and inverse problems.

Here is one distinction you can check immediately. Shift each integer up
by five, add in the shifted coordinates, then shift the answer back.
Adding 10 and 20 now gives **35**. The additive identity is **-5**.
The operation changed, but the identity law survived.

```sh
lean GCC_CanonicalCore.lean
```

With [Lean 4.28.0](lean-toolchain) installed, this runs without Mathlib.
Look for `35`, `-5` and `10` in the output. In the
[standalone core](GCC_CanonicalCore.lean), `razor_add` proves the
translation rule for any generator satisfying the stated assumptions.
The same file proves a discrete fundamental theorem of calculus and
gives a Pareto optimum that no weighted sum with positive integer
weights selects.

[Library map](#library-map) | [Carse's infinite games](#carses-infinite-games-in-lean) |
[Results we did not find in our sources](#results-we-did-not-find-in-our-sources) |
[Connections](#connections-between-subjects) | [Research examples](#research-examples) |
[Try a proof](#try-a-proof) | [Build and audit](#build-and-audit) |
[Review status](#how-the-reading-pages-were-reviewed)

## Library map

The first six Lake targets build by default. CI also checks the specialist and research targets.
Follow a source link for the definitions, hypotheses and proof.

| Lake target | Where to start | What you can use |
| --- | --- | --- |
| `GccLeanLab` | [Charts and flows](GccLeanLab/Capstone.lean), [operator layer](GccLeanLab/MetaCalculus.lean), [examples](GccLeanLab/Tests.lean) | Log and logit charts, bigeometric derivatives, and proofs or counterexamples for claims in the Python toolkit. |
| `GrossmanKatz` | [Calculus guide](parts/gk/README.md), [related calculi](parts/gk/GKRelatives), [research problems](parts/gk/GKResearchLab) | Generated arithmetic, differentiation and integration, weighted means, Jackson and time-scale calculus, Maslov limits and singular clocks. |
| `Synergetics` | [Geometry guide](parts/synergetics/README.md), [claim ledger](parts/synergetics/ledger/status.tsv) | Selected claims from Fuller's books, rigidity, packing, reflection groups and crystal defects. The ledger distinguishes proofs, partial results, corrections, counterexamples and unmapped claims. |
| `CrossMath` | [Topic index](parts/crossmath/README.md), [observations](parts/crossmath/docs/Observations.md) | Links between calculus and geometry, finite certificates for measurements, and topics from Clifford algebra to Rule 110. |
| `Connections` | [Module guide](parts/connections/README.md) | Exact charts for differential equations, spectral counterexamples, redshift tests, control costs and moving frameworks. |
| `Discovery` | [Measurement protocols](parts/discovery/Discovery), [references](parts/discovery/REFERENCES.md) | Experimental design under unknown calibration, missing data and corruption. Sharp entropy bounds on finite networks. |
| `Reconstruction` | [Graph recovery](parts/recon/Recon), [geometry and probes](parts/recon/Bridge) | Which counts, compressed readings and probe responses determine a labelled structure. |
| `Kuramoto` | [Synchronization results](parts/kuramoto/Kur/Frontier.lean), [references](parts/kuramoto/REFERENCES.md) | Energy minima for identical oscillators on weighted graphs, with explicit density and phase restrictions. |
| `InformationTheory` | [Prediction and recovery](research/README.md), [module imports](research/InformationTheory.lean) | Information gain, ranking stability, shared references and limits of observer agreement. |
| `Research` | [Combined imports](research/Research.lean), [audit](research/Audit.lean) | Includes InformationTheory, crystal readings, gasket bounds, fitting, clock loops and stationary shell models. |

## Carse's infinite games in Lean

James P. Carse's *Finite and Infinite Games* (1986) separates games played
to be won from play whose purpose is to keep going. It is a work of
philosophy. We wrote definitions for parts of it and proved what follows
from them. Each theorem is about our definitions. Whether they capture the
book is a matter of interpretation.

Game theorists also study infinite games, meaning games whose fixed rules
allow unbounded play. The question here is different: can anyone still take
a next step, and who has a say in it?

**Endless play does not fit inside a game that must end.** Start at a
viable position in an open game where every viable position has a move to
another viable position. Take a finite game that ends from every position,
however it is played. No translation can preserve every step while sending
every viable position to a position where the finite game has not ended.
The other direction works. Any finite game can run inside a larger process
whose clock can always tick. See `noSimulation` and `containing` in
[Foundations](studies/cooperation/Carse/Foundations.lean).

**When can play go on and still answer everyone?** Take at least one
history, and order histories by extension. One rule can always strictly
extend the present history and include any requested history exactly when
three things hold. All histories are linked by extensions, followed in
either direction. Any two extensions of a shared past have a common
extension. Every history can be strictly extended. See `responseIff` in
[Continuing](studies/passages/Continuing.lean). No final state is needed.

**People must act on what they can see.** Several people must choose the
same action, each from their own record, and at least one action exists.
Link two situations if somebody sees the same record in both, and group
everything connected by such links. A joint rule exists exactly when each
whole group has one action allowed throughout it. A group can join
situations that no single person confuses. See `agreementIff` in
[Cooperation](studies/cooperation/Carse/Cooperation.lean).

**Hiding a fact can cost 40 out of 100.** In one three-person example, two
people know which of two situations holds and the third does not. Payments
must total 100 and meet every individual and pair claim, and everyone must
independently name the same complete split. The largest payment that can be
guaranteed to the third person is 20. Tell them which situation holds and
it becomes 60. Telling them changes neither the pot nor the claims in
either situation. If each person names only their own payment, 60 is
possible without telling them. See `silent`, `disclosed` and `privateLimit`
in [SettlementInformation](studies/agency/SettlementInformation.lean).

**A safety test can pass while freedom is lost.** One toy system keeps its
survival flag at every step and clears its freedom flag from the first step
on. See `stasisBox` in
[Counterexamples](studies/cooperation/Carse/Counterexamples.lean). A
[revised model](studies/cooperation/Carse/Alignment_v2.lean) also asks
whether a person's choice reaches the outcome. It rejects a device that
replaces every vote with a fixed one (`ignoredCommand`).

**Two exits may not be enough.** One of two routes is blocked, you cannot
tell which, and you get one try. A working route always exists, yet neither
choice is safe in both cases. See `disjointFailsBlind` in
[Departure](studies/agency/Departure.lean).

**Related work.** Pierre Lescanne studied [infinite extensive
games](https://arxiv.org/abs/0904.3528) with the Coq proof assistant.
Sharing a payoff under private information has its own literature,
including [Wilson (1978)](https://doi.org/10.2307/1909750) and [Yannelis
(1991)](https://doi.org/10.1007/bf01211533). A brief web search on
2026-12-30 for a formal model of Carse's book found none. Several of these
proofs are elementary, and we have not searched for each theorem
separately.

Start with the [worked example](docs/reading/Carse.md), then [when can
someone actually leave?](docs/reading/AgencyAndExit.md) or [cooperation by
question](docs/reading/CooperationReference.md).

## Results we did not find in our sources

For each row, the linked file or its notes name the outside sources we read
and say what we did not find in them. The frame classification and the
matrix example were already in our private notes. The searches were
limited, so an earlier source may exist. If you know one, please open an
issue.

| Result | Known from the sources | What the Lean adds |
| --- | --- | --- |
| [Resistance and entropy](parts/discovery/Discovery/SharpRate.lean) | The sharp constant for one edge. Our [notes](parts/discovery/REFERENCES.md) also derive a weaker general bound from a published theorem. | Take a finite network with at least two vertices, connected by edges of positive conductance. Divide entropy dissipation by entropy, when the entropy is positive. Over all probability laws and positive densities of mean one, the greatest lower bound is exactly 8/R. R is the largest effective resistance. |
| [A fixed law does better](parts/connections/Connections/EntropyPath/Path3.lean) | An upper bound from the spectral gap. | On a three-vertex path with positive conductances, fix a probability law that gives every vertex positive weight. The greatest lower bound of the ratios for that law is strictly above 8/R. The proven margin depends on the law. |
| [Which readouts recover any graph](parts/recon/Recon/Universal.lean) | Different labelled graphs can share all their common-neighbor counts. | For each pair of distinct vertices, count common neighbors twice, the second time letting each vertex neighbor itself. Apply one encoding to both counts. This recovers every finite labelled simple graph exactly when the encoding separates counts two apart. Exactly four yes-or-no encodings work. |
| [Finding a missing atom](parts/discovery/Discovery/Crystal.lean) | How walk counts change after a deletion, and repetition codes. | Remove one site from a face-centered cubic crystal shaped like a truncated octahedron, of positive whole-number scale m. Total walk counts from length zero through length 3m/2, rounded down, identify the vacancy up to symmetry, and no shorter prefix always does. At that cutoff, with no ordinary noise and the same number of copies at each length, recovery works exactly when the number of copies per length exceeds the allowed losses plus twice the allowed corruptions. |
| [Zeros of symmetric recurrences](parts/connections/Connections/JaySkolem/SkolemParity.lean) | The Skolem-Mahler-Lech theorem in characteristic zero: finitely many exceptions plus repeating progressions. | Follow the same entry across successive powers of a real symmetric matrix. The powers where it is zero form a finite set together with up to two arithmetic progressions of period two. |
| [When the path matters](parts/gk/GrossmanKatz/Meta.lean) | Grossman's weighted calculus, and path independence for vector fields. | On an interval of positive length with positive continuous weights, endpoint values fix the average rate for all continuously differentiable paths exactly when the second weight is constant there. Otherwise, for any two endpoint values and any prescribed rate, there is a continuously differentiable path with those values and that rate. |
| [What moving a joint costs](parts/connections/Connections/SingularControl/Frame.lean) | Standard stress tests for bar frameworks. | For the studied approaches of positive index to one singular frame, brace commands fall into four classes. The least squared speed they need, in the Euclidean norm, grows at one of three rates or stays bounded. |
| [Every direction passes, the whole fails](parts/connections/Connections/Track1A/SpectralCounterexample.lean) | The joint positivity condition for matrix moments. | Three explicit matrices pass the moment test in every fixed direction and fail the joint condition. We did not search the lattice field theory literature for this one. |

## Connections between subjects

These proofs join parts of the library that began as separate topics.

- **Grossman and Katz's calculus and exact charts.** Some changes of
  variable make an equation advance at unit speed. If applying such a chart
  to the real value gives the Grossman-Katz output coordinate, then with
  ordinary time as input the solution has a constant Grossman-Katz
  derivative wherever its real value lies in the chart's domain. We did not
  find this combination in our sources. See
  [Generated](parts/connections/Connections/Generated.lean).
- **Electrical resistance and information.** The largest effective
  resistance R in a network sets the sharp constant 8/R in the first row
  above. This gives exact constants for [gasket
  graphs](parts/discovery/Discovery/GasketSharp.lean) with rescaled
  conductances and for the [240-vector contact
  graph](parts/discovery/Discovery/Code240.lean) with unit conductances.
  The values are [below](#how-does-resistance-control-entropy-dissipation).
- **Sphere packing, soft maximum and entropy.** Take two labelled sets of
  240 unit vectors in eight dimensions, with inner products of distinct
  vectors at most one half. Compare their tables of inner products, one
  soft-maximum reading at a specially chosen list of inputs, and the total
  entropy possible for each list of incoming weights when each vector
  spreads one unit of weight over its contacts. If the two sets agree on
  any one of these, they agree on all three. See
  [Carrier](parts/recon/Bridge/Carrier.lean).
- **Crystals and Carse.** The [two defects
  below](#when-can-two-defects-look-identical) leave the same record
  through length 28. We added a rule of our own: play continues for ever
  exactly when a forecast of the count at length 29 is close enough, and
  otherwise stops after a set delay. One forecast works for both defects
  exactly when the allowed error is at least 35,925,282,264,300, half the
  gap between the true counts. The rule says nothing about real crystals.
  See [FullerBridge](studies/agency/FullerBridge.lean).

## Research examples

The [research index](research/study-index.md) lists 22 questions and
the earlier folder codes. The [companion studies](studies/README.md)
cover human agency, cooperation, reading Carse and Fuller, and choosing
a mathematical representation. They have a separate proof check. After
the build job passes, CI runs that check on the 269 study files.

[Start with a question](docs/reading/README.md) and test an example.
[Find a theorem](docs/Guide-to-theorems.md) by question or folder name.
[Read the companion proofs](docs/CompanionReading.md) through worked examples.
The [Connections guide](parts/connections/README.md#more-questions-with-checked-examples)
lists 47 short reading pages. The sixteen newest each have their own
Lean file. Most of those sixteen ask which settings a search must test,
when an option can be dropped, or whether one ranking can explain
several choices. Others cover hinges, odds, rounding, tie-breaking
weights and future options.

### When does changing coordinates simplify an equation?

For a power law with positive input and coefficient, the slope in log-log
coordinates is exactly the exponent. See
[`bgDeriv_scaledPowFlow`](GccLeanLab/MetaCalculus.lean).
For unit-rate logistic growth strictly between zero and one, the logit
advances at unit speed. [`isExactChart_logistic`](parts/connections/Connections/ExactChart.lean)
lets you apply the Euler and fourth-order Runge-Kutta results to any
nonnegative step over which the solution stays in the domain. The
increment in the transformed coordinate is exact in real arithmetic.
Floating-point error is a separate question.

An invertible chart preserves information. The Cantor staircase assigns
the same value to both ends of a gap, so differentiation in this
coordinate can miss a jump. Suppose a function has a continuous mass
derivative at every point of the Cantor set and its gap increments are
absolutely summable. [Gap recovery](parts/gk/GKResearchLab/GapRecovery.lean)
recovers the difference between its values at two points of the set by
adding the intervening gap increments to the integral of the derivative
against Cantor measure.

### Can five measurements rule out a whole family of models?

The readings `41, 55/9, 1, 55/81, 41/81` decrease and pass every adjacent
strict log-convexity test. Yet no finite nonnegative mixture of geometric
sequences with positive bases fits them with less than **10%** relative
error at every point. At 10%, two terms suffice. The proof uses a squared
polynomial that gives a necessary inequality for every such mixture.
See [`passes_local`, `witness_square` and `threshold`](parts/gk/GKResearchLab/MixtureTest.lean).

A related trap occurs in [three matrix observations](parts/connections/Connections/Track1A/SpectralCounterexample.lean).
Every fixed direction passes the scalar moment test. The joint block
matrix still fails. The example explains why checking one direction at a
time can miss an obstruction.

### How much can a single bit tell you?

**Arbitrary graphs.** For each distinct pair of vertices, count common
neighbors twice. First use ordinary neighborhoods. Then include each
vertex in its own neighborhood. The count increases by two exactly when
the pair is adjacent. Apply the same encoding to both counts. These two
readouts per pair recover every finite labelled simple graph precisely
when the encoding distinguishes every count from the count two higher.
Parity fails. The repeating bit pattern `0, 0, 1, 1` works.
[Universal reconstruction](parts/recon/Recon/Universal.lean) proves both
directions and classifies all four Boolean encodings that work.

**A constrained geometry.** Take 240 unit vectors in eight dimensions
with distinct-pair inner products at most one half. Call two vectors
contacts when equality holds. For each distinct pair, record just
whether the number of common contacts is divisible by three. Those bits
determine the whole labelled Gram matrix among such configurations.
For a general fixed encoding, the decisive counts are 1 and 27.
See [`classification` and `one_bit`](parts/recon/Bridge/Coarse.lean).
The Gram matrix gives all pairwise inner products. Absolute orientation
remains free.

### How much evidence changes the leading explanation?

If two hypotheses have probabilities 90 and 10 percent, the cheapest
update that erases the lead is a tie. It costs about 0.511 nats of
relative entropy measured from the posterior against the prior. With more
hypotheses, equalize the selected pair at their geometric mean, then
renormalize all weights. This works for any strictly positive finite prior
and any pair with a strict initial lead.

The [exact cost](research/fuller/RankCost.lean) gives a
[probability bound](research/fuller/RankExperiment.lean) for a finite
experiment. With the 90 to 10 prior and at most 0.05 nats of expected
gain, [Lean checks](research/fuller/RankExample.lean) that a tie or reversal
can occur with probability 8.30 percent and must occur with probability
below 8.31 percent. The proof uses a logarithm estimate from the gasket work.
A [network version](research/fuller/RankNetwork.lean) uses
effective resistance to measure how much the log updates must vary across
edges. The [guide](research/README.md) explains the different assumptions.

### When can two defects look identical?

In a scale-seven face-centered cubic crystal, two different ways of
removing a pair of sites give nonisomorphic graphs. Their total walk
counts agree through length 28. At length 29 they differ by
**71,850,564,528,600**. The [exact calculation](parts/synergetics/Synergetics/TwistExact.lean)
and [results guide](parts/synergetics/RESULTS.md) separate this example,
the general lower bound and the open upper bound.

For one vacancy in a crystal of positive scale, measure the total number
of walks of each length in the graph left after deletion.
[The measurement theorem](parts/discovery/Discovery/Crystal.lean) identifies
the vacancy up to crystal symmetry. With unknown positive gain and zero
ordinary noise, repeat each measurement from length zero through the
sharp depth more times than the erasure budget plus twice the corruption
budget. Length zero fixes the gain. The same [fault model](parts/discovery/Discovery/Faults.lean)
applies to other profiles because each of two competing explanations can
discard its own corrupted readings.

### Which oscillator question are you asking?

- **Identify a hidden state.** In the [four-oscillator ring](parts/discovery/Discovery/Snapshots.lean),
  each trial starts from a fresh copy of one of three specified states.
  Advance one of two adjacent pairs and read squared coherence immediately.
  Each candidate explanation uses one constant gain across all trials.
  A half-turn is optimal. With a positive gain floor, the absolute error
  must be strictly below one quarter of that floor, and each pair needs
  more trials than erasures plus twice the corruptions. The
  [single-site protocol](parts/discovery/Discovery/Optimal.lean) instead
  reads the value and two time derivatives. [Wider pulses](parts/discovery/Discovery/Wide.lean)
  have separate guarantees.
- **Classify an energy minimum.** In [`Kur.sync708`](parts/kuramoto/Kur/Frontier.lean),
  weights are symmetric and lie between zero and one. Every row sum is
  at least 0.708 times the number of oscillators. A local minimum with
  centered offsets within 0.00005 radians of a quarter-turn configuration
  is synchronized. Global convergence from arbitrary initial conditions
  remains a different problem.

### How does resistance control entropy dissipation?

Take a finite network with at least two vertices and nonnegative
conductances. The positive-conductance edges must connect the network.
Let R be the largest effective resistance between vertices. Vary the
vertex probability law and a positive density of mean one under that law.

- [Sharp rate](parts/discovery/Discovery/SharpRate.lean) proves that the
  infimum of dissipation divided by positive entropy is **8/R**. Every
  individual ratio is strictly larger. The same infimum holds with all
  vertex weights positive and densities arbitrarily close to equilibrium.
- [Log-Sobolev inequality](parts/discovery/Discovery/SharpLSI.lean) gives
  **R/2** as the best coefficient uniform over full-support laws. The
  entropy of a squared function is at most this coefficient times the
  energy of the function. Each edge contributes its conductance times
  the squared difference of its endpoint values to the energy. The file
  also bounds the rate when edge conductances change.
- [Finite gasket graphs](parts/discovery/Discovery/GasketSharp.lean)
  have sharp rate **12** at every level with the specified renormalized
  conductances. [The 240-vector geometry](parts/discovery/Discovery/Code240.lean)
  gives **3248/15** for the unit-conductance contact graph and
  **53760/107** for the orthogonality graph.

These are results for the stated finite models. The
[prior-art notes](parts/discovery/REFERENCES.md) discuss earlier bounds.
A formal proof alone cannot establish priority.

## Try a proof

From the repository root, fetch the Mathlib cache and build two modules.

```sh
lake exe cache get
lake build +GrossmanKatz.Integral +Recon.Universal
```

Save the following as `TryLab.lean` in a temporary directory. From the
repository root, run `lake env lean /path/to/TryLab.lean` with its path.

```lean
import GrossmanKatz.Integral
import Recon.Universal

#check GK.secondFTC
#check Recon.Universal.classification

example : Recon.Universal.solves (Recon.Universal.pattern false false) :=
  (Recon.Universal.four _).2 rfl

#print axioms Recon.Universal.four
```

The example uses the Boolean classification to prove that the repeating
bit pattern above works for every finite labelled simple graph. Change
`pattern false false` to `pattern true false` to try a second encoding.
Use `#check` to see a theorem type, `#print GK.HasDOn` to unfold a
named hypothesis, and `#print axioms` to inspect axiom dependencies.

## Build and audit

[Lean](lean-toolchain) and [Mathlib](lakefile.toml) are pinned to 4.28.0.
After fetching the cache, run these commands from the repository root.
Public CI checks the standalone core and repository-backed research
targets. See the [separate instructions for the eleven studies requiring
private inputs](research/README.md#studies-that-still-require-archive-sources).
The audit commands below are examples from the full CI workflow.
The last command is the companion studies' own check. The
[studies guide](studies/README.md) gives its options.

```sh
lake build
lean GCC_CanonicalCore.lean
lake build Reconstruction Kuramoto Research FullerResearch ObserverResearch EntropyResearch InformationTheory CrystalOrbit VacancyReadings GasketResearch WallResearch
lake env lean research/Audit.lean
lake env lean parts/recon/Audit.lean
lake env lean parts/connections/Audit.lean
lake env lean scripts/StatementCheck.lean
lake build gccvectors
bash scripts/golden_gate.sh
lake env python -I -S -B studies/check.py
```

The [CI workflow](.github/workflows/lean_action_ci.yml) lists all eight
audit commands. The Connections audit also checks GccLeanLab. The audits
check for unexpected dependencies beyond `propext`, `Classical.choice`
and `Quot.sound`. A Lake target can include more modules than its umbrella
import. For example, [Connections.lean](parts/connections/Connections.lean)
imports five modules. Import a specific file such as
`Connections.Jitterbug.NonOverlap` for the
[equal-ball non-overlap criterion](parts/connections/Connections/Jitterbug/NonOverlap.lean).
When the ball diameter equals the bar length, the balls avoid overlap
through the icosahedral configuration along the prescribed motion.
Six pairs overlap afterward.

If the build job passes, a separate CI job checks the 269 companion
studies against those libraries, then four example files unless the
study step fails. The
[study checker](studies/README.md) continues past a failure and lists
every study as PASS, FAIL, BLOCKED, ERROR or UNREACHED. If Lean rejects
a study or an example and nothing else goes wrong, that job gives a
warning and does not yet fail the run. A rejected study also means the
studies' final axiom audit did not run, so no study was axiom-audited
in that run. Any other error fails the job. Read the job's lists before
relying on a study.

A proof can be correct while its statement says something else than was
meant. After the build job passes, a separate job runs the
[statement check](scripts/StatementCheck.lean): Batteries'
`unusedArguments` linter on the theorem declarations of the eight main
libraries. It fails when the set of theorem names and reported argument
positions differs from the [known cases](scripts/unused_hypotheses.txt),
and prints the findings. The linter skips private and other internal
theorems. The check does not read `Audit.lean`, `Examples.lean`, or the
research and studies folders. An unused argument is not always a mistake.

The study checker, the drift check and the text-only check each have
their own tests, which CI also runs. A branch whose whole difference
from main is Markdown files or the LICENSE skips the Lean jobs. Pushes
to main, tags and runs started by hand always run them.

## How the reading pages were reviewed

Lean checks the proofs in the Lean files. It does not check that a
reading page describes a theorem correctly. Two sets of pages have
review records: the [reading guides](docs/reading/review-record.md) and
[sixteen questions](parts/connections/review-record.md) in the
Connections guide. The other 31 pages in that guide have no published
review record.

The reviewers were AI models, two for each set, and a further AI model
audited their findings. The records name the models requested. The
identities actually served were not verified. The first reviewer
approved each packet of pages as it stood at that packet's last review.
Some reading guide files later changed in line endings or recorded
hashes and were compared, not reviewed again. The second reviewer still
had open requests for changes when the pages were published. Each record
gives the rule that allowed this and lists the open items. Read them
before relying on a page.

## Open questions

- In the [intact crystal](parts/synergetics/RESULTS.md), does the final
  ordinary site walk count at the optimal depth determine the site up to
  symmetry? The complete history works. The single-count result covers
  special cases. This question uses the crystal before any site is removed.
- For two vacancies, does the proposed depth always suffice? The
  counterexamples give a lower bound. The results guide lists the scales
  tested computationally and the cases proved for every scale.
- Which hypotheses can be weakened in the [oscillator results](parts/kuramoto/Kur/Frontier.lean)?
  Start with `remaining`, which isolates cases left by the local arguments.

## Using the results in software

The companion meta-calculus toolkit contains numerical code and
experiments. Its registry links formulas to specific Lean revisions.
The [theorem map](docs/THEOREM_MAP.md) covers the
original core and toolkit claims, including the registry work in
[Lane C3](GccLeanLab/LaneC.lean), [C4](GccLeanLab/LaneC4.lean) and
[C5](GccLeanLab/LaneC5.lean). For example, the C3 diagonal matrix pair
refutes a proposed lower bound on the spectral gap of a product.

The [vector generator](GccLeanLab/VectorGen.lean) and [drift check](scripts/golden_gate.sh)
compare fresh output with [the committed examples](golden_vectors.json).
Matching examples test agreement on those inputs. When reusing a result,
pin the commit, import the defining module and check the assumptions
against the application.

The first release, `v0.1.0-gcc-razor`, covers the original core, chart
laboratory and witnesses. The [development records](docs/) preserve the
early transcripts and corrections. This project uses AI assistance.
The Lean statements specify what the kernel checks.
