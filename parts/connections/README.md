# Connections

Theorems that join the other parts of this repository: the generated (non-Newtonian)
calculus part (`GrossmanKatz`, `GKRelatives`), the Synergetics part (`Synergetics`) and
the CrossMath part (`CrossMath`). It holds one general theorem, the exact chart for a
scalar autonomous equation, its six standard instances, and bridges that show the same
object appearing in two or three of the other parts.

The code was written with AI assistance; the kernel check is the evidence.

What was run, with Lean 4.28.0 and Mathlib v4.28.0, one module at a time against the
ported GrossmanKatz, Synergetics and CrossMath builds:

- Each of the five modules and the `Connections` root compiled with exit 0 and no errors.
- `#print axioms` on all 34 theorems in the five modules reported only `propext`,
  `Classical.choice` and `Quot.sound`. A planted `sorry` theorem checked in the same run
  reported `sorryAx`, so the check can fail.
- A word search of the `.lean` files for `sorry`, `admit`, `native_decide` and `axiom`
  found nothing; the same search found the planted control.
- Two wrong charts, stated with the proofs of the true instances, were rejected by Lean:
  `arctan` for `1 - y^2` (type mismatch, `1 / (1 + x^2)` against `1 / (1 - x^2)`), and
  the logit chart for `y (1 + y)` on `y > 0`.

In the assembled repository (Lean 4.28.0, Mathlib v4.28.0) `lake build` of all default targets,
this part included, exited 0 from an empty build folder, and an axiom audit over the 276 library
modules in the four new libraries (this part's six included) found only `propext`,
`Classical.choice` and `Quot.sound`. The six standalone `Audit.lean` and `Examples.lean` files
of the other parts were run separately and exited 0. Build this
part with `lake build Connections` from the repository root.

The paragraphs above describe the first five modules. The question guides
below precede the table of modules added on 2026-12-16.
The audit also loads the base library. From the repository root, run
`lake build Connections GccLeanLab` before `lake env lean parts/connections/Audit.lean`.
This audit checks the axioms of every module in this part, and CI runs it.

## More questions with checked examples

- [When two midpoint calculations agree](Connections/AffineTransfer.md)
- [How close can a shortcut come and still be safe?](Connections/ApproximateChoice.md)
- [Choosing a representation](Connections/Choice.md)
- [Which settings must a sound chooser inspect?](Connections/ChoiceQueries.md)
- [Who can supply the bit?](Connections/CollectiveObservation.md)
- [Can one scale explain both choices?](Connections/CommonScale.md)
- [When does a small chart error mean a small physical error?](Connections/Conditioning.md)
- [What changes when the guest answers?](Connections/Council.md)
- [When is a report enough to act?](Connections/Decisions.md)
- [How can one midpoint step follow a curved arc?](Connections/DecreasingArc.md)
- [Can the traveler skip the last test?](Connections/Departure.md)
- [When two changes together overturn a recommendation](Connections/DisjointQueries.md)
- [When may I drop a loser?](Connections/FixedScore.md)
- [A bad neighbor is a forecast. When can we skip a setting?](Connections/Forecast.md)
- [What a frontier choice guarantees](Connections/FrontierChoice.md)
- [Which power counts toward a funding threshold?](Connections/Funding.md)
- [Can an objection change tomorrow's ballot?](Connections/FutureOptions.md)
- [One step for the slope of a hanging cable](Connections/HangingCable.md)
- [How much do you need to see before turning a hinge?](Connections/HingeInformation.md)
- [Can the hinge get from one position to the other?](Connections/HingePath.md)
- [When one Newton step is enough](Connections/InverseCharts.md)
- [Does a surprising measurement help two people agree?](Connections/JointInformation.md)
- [Can the winner survive a change of scale?](Connections/MovingScale.md)
- [Why eight sets of scales fall short](Connections/NineScales.md)
- [When a midpoint looks informative](Connections/NoiseScale.md)
- [Three reports that fit in pairs](Connections/ObservationGeometry.md)
- [Which fixed odds multiplier comes closest to halving a probability?](Connections/OddsOptimum.md)
- [Which evaluations can an exact search avoid?](Connections/OrderedSearch.md)
- [Can both travelers leave if one owner withdraws?](Connections/OwnerOutage.md)
- [What happens when the step is zero?](Connections/RealCharts.md)
- [Can a refinement certify one answer?](Connections/Refinement.md)
- [Why keep a setting that never wins?](Connections/Regret.md)
- [What does one shared fact save?](Connections/RobustAgreement.md)
- [Two answers, one displayed value](Connections/RoundingTie.md)
- [Can the same three scales explain every choice?](Connections/ScalePeeling.md)
- [Can two people act on a fact neither one can name?](Connections/SharedEvidence.md)
- [Can one ordering explain both recommendations?](Connections/SharedOrdering.md)
- [When does a change of clock make the slope constant?](Connections/SlopeBridge.md)
- [Why positive work weights cannot break both ties](Connections/SumWeights.md)
- [What share can we promise before we know the game?](Connections/SurvivalShare.md)
- [Why ten sets of scales are necessary](Connections/TenScales.md)
- [Why two rankings cannot explain three choices](Connections/ThreeRankings.md)
- [When a later surplus comes too late](Connections/TransitionReserve.md)
- [What can a local bound tell us about a whole trip?](Connections/TripBounds.md)
- [When can you recommend a setting without trying its rival?](Connections/TwoSettings.md)
- [When priorities cannot change the answer](Connections/UniversalChoice.md)
- [What a matched clock bounds](Connections/WarpBounds.md)

## Modules added on 2026-12-16

Each file's header gives its source, its references and what it does not prove.

| Module | What is proved |
|---|---|
| `Track1A.HendrickxBound`, `HendrickxDeps` | Suppose two linear rounds give every node the exact mean for every vector of 240 real inputs. If every row has at most `a` nonzero coefficients in round one and at most `b` in round two, then `a * b >= 240` and `a + b >= 31`. A node's own previous value counts as a read when its coefficient is nonzero. |
| `Track1A.RedshiftWitness`, `RedshiftGeneral` | The test weights five samples of the squared Hubble rate `H(z)^2`. With `t = log(1 + z)`, the weighted sum is nonnegative for every finite mixture of terms `c * exp(p * t)` with `c >= 0` and real `p`. It vanishes for matter plus a cosmological constant (exponents 3 and 0). The first module gives weights for `z_i = (6/5)^i - 1` with `i = 0,...,4`. The second constructs weights for any five strictly increasing values of `t`. |
| `Track1A.SpectralCounterexample`, `JaySkolem.JayNorm` | Three moment matrices that pass every fixed-direction test and fail the joint block test, the smallest repair in operator norm (0.03), and a noise radius within which the failure persists. |
| `JaySkolem.SkolemParity` | For a real symmetric matrix `A`, the steps `k` at which `u . A^k v` is zero eventually repeat with period 1 or 2. |
| `JaySkolem.ParityBlock` | For an `n` by `n` real symmetric matrix and one parity `e`, `u . A^(2j+e) v` is zero for all large `j` exactly when it is zero at any `n` consecutive positive `j`. Textbook Vandermonde elimination. For `e = 0` the zero matrix shows why `j = 0` is excluded. |
| `Track1A.ShellSum` | A tail bound for sums with a shellwise decay inequality. |
| `Track1B.Blind` | A quartic that vanishes on all 240 E8 roots and is not the zero function. |
| `Track1B.Endpoint` | Endpoint work under a variation budget. |
| `Track1B.RingKick` | Response rates of three phase patterns on a four-oscillator ring after a single kick. |
| `EntropyPath` | Entropy decay on the three-vertex path at a fixed equilibrium law: two-sided bounds. |
| `FisherOrientation` | A block decomposition of the restricted Fisher matrix, and a dimension-count lower bound on the number of rotated copies. |
| `Jitterbug` | For `0 <= t <= 1`, the cuboctahedron moves continuously to an octahedron with all 24 bars of length `sqrt 2`. Balls of radius `sqrt 2 / 2` at the twelve labelled sites have pairwise disjoint interiors exactly up to and including the icosahedral stage `t = 1 - sqrt 2 / 2`. |
| `SingularControl` | Four growth classes for the minimum cost of a command near a singular frame, from one limit law (`LeadingLaw`), proved in `Leading` for the Euclidean norm and every `k >= 1`; for other norms it stays an assumption. |
| `FccTriality` | The mod-3 layer label on the FCC lattice. |
| `Briefs` | Single steps taken from longer arguments. |

## What is not claimed

- The exact-chart results are identities in exact real arithmetic. They do not bound
  floating-point error, step counts or tolerances, and they do not rank solvers.
- Transport of a derivative between calculi (the GK bridges) is a statement about
  derivatives in coordinates. It is not a statement about numerical accuracy.
- Nothing here identifies a finite difference on a geometric grid with a derivative in
  log time.

## ExactChart (Mathlib only)

`IsExactChart f z D` says that on `D` the field `f` is nonzero and `z` has derivative `1 / f`.
On an open interval where `f` is continuous and nonzero, integrating `1 / f` gives such a
chart. The theorems take `z` as given.

| Lean name | Statement |
|---|---|
| `IsExactChart.deriv_mul` | On `D`, `z' * f = 1`. |
| `IsExactChart.hasDerivAt_comp` | Along a solution of `y' = f y` that is in `D`, `z (y t)` has derivative `1`. |
| `IsExactChart.sub_eq` | If the solution stays in `D` on `[s, t]`, then `z (y t) - z (y s) = t - s`. |
| `IsExactChart.euler_exact`, `IsExactChart.rk4_exact` | In the chart the right-hand side is the constant `1`, so one explicit Euler step, or one classical Runge-Kutta 4 step, of any size `dt >= 0` lands exactly on `z (y (s + dt))`, provided `y` solves `y' = f y` and stays in `D` at every `r` in `[s, s + dt]`. |
| `IsExactChart.sub_eq_sub` | Two exact charts for the same field differ by a constant on any interval inside the domain. |
| `IsExactChart.add_const`, `IsExactChart.const_mul` | A chart plus a constant is a chart; scaling the field by a nonzero `k` divides the chart by `k`. |
| `sub_eq_mul_of_hasDerivAt` | A function with constant derivative `c` on `[s, t]` changes by `c (t - s)`. |
| `hasDerivAt_logRatio` | `log ((1 + y) / (1 - y))` has derivative `2 / (1 - y^2)` on `-1 < y < 1`. |

The six instances, each with its exact domain:

| Lean name | Field `f` | Domain | Chart `z` |
|---|---|---|---|
| `isExactChart_exp` | `exp y` | all `y` | `1 - exp (-y)` |
| `isExactChart_mul_one_add` | `y (1 + y)` | `y > 0` | `log (y / (1 + y))` |
| `isExactChart_arctan` | `1 + y^2` | all `y` | `arctan y` |
| `isExactChart_artanh` | `1 - y^2` | `-1 < y < 1` | `artanh y` (rapidity) |
| `isExactChart_power` | `k y^p`, `k` nonzero, `p` not 1 | `y > 0` | `y^(1-p) / (k (1-p))` (Box-Cox, exponent `1 - p`) |
| `isExactChart_logistic` | `y (1 - y)` | `0 < y < 1` | `log (y / (1 - y))` (logit) |

`not_isExactChart_arctan_one_sub_sq` is a rejected chart, proved false: `arctan` is not
an exact chart for `1 - y^2` on `-1 < y < 1` (at `y = 1/2` the two derivatives are
`4/5` and `4/3`).

## Generated (links ExactChart and GrossmanKatz)

| Lean name | Statement |
|---|---|
| `hasD_of_isExactChart` | Suppose `z` is an exact chart for `f` on `D` and `sigma.symm a = z (v a)` for every `a`. Put `x(s) = v (y s)`. If `x(t)` lies in `D` and `x` has derivative `f (x(t))` at `t`, then `y` has GK derivative `sigma 1` at `t` (classical input, `sigma` output). |
| `eq_uniform_of_isExactChart` | A global solution that stays in the domain is GK-uniform, `y t = sigma (t + c)`. |

## Tsallis (links ExactChart and GKRelatives)

| Lean name | Statement |
|---|---|
| `isExactChart_tsallis_decode` | The Tsallis decoder is the exact chart of the linear field `1 + (1 - q) x` on its realm, for every `q`. |
| `tsallis_linear_flow` | Every global solution of `x' = 1 + (1 - q) x` in the realm is uniform in the GK scale `Tsallis.chart q`. |
| `qlog_eq_power_chart` | For `q` not equal to 1 and a positive input, the q-logarithm equals the power chart for `y^q` plus the constant `-1 / (1 - q)`. Box-Cox with exponent `lambda`, the q-logarithm with `q = 1 - lambda`, and the exact chart of `y^(1 - lambda)` are one choice. |
| `qlog_flow` | For `q` not equal to 1, a positive-valued `y` and `s <= t`: if `y' = y^q` at every point of `[s, t]`, the q-logarithm advances from `s` to `t` by exactly `t - s`. (At `q = 1` the q-logarithm is the ordinary logarithm, a separate case.) |

## Rapidity (links ExactChart, GrossmanKatz and Synergetics)

| Lean name | Statement |
|---|---|
| `rapid_eq_artanh` | The gyrovector rapidity equals `artanh` on `-1 < x < 1`. |
| `sigmoidal_symm_eq` | The inverse of the GK sigmoidal scale is twice the rapidity. |
| `isExactChart_rapid` | The gyrovector rapidity is an exact chart for `1 - y^2`. |
| `isExactChart_sigmoidal` | The inverse of the GK sigmoidal scale is an exact chart for `(1 - y^2) / 2`. |
| `sigmoidal_flow` | Every global solution of `y' = (1 - y^2) / 2` in `(-1, 1)` is uniform in the sigmoidal scale. |
| `toDisk_add` | GK sigmoidal addition, `(x + y) / (1 + x y)`, is Moebius gyroaddition along every diameter of the unit disk. |
| `rapidity_flow` | The flow of `y' = 1 - y^2`: `y t = (y s + tanh (t - s)) / (1 + y s tanh (t - s))`. |
| `rapidity_flow_line` | The same flow on a diameter: the state at `t` is the state at `s` gyro-added to the point at rapidity `t - s`. |

## Elasticity (links GrossmanKatz and CrossMath)

| Lean name | Statement |
|---|---|
| `slope_hasDerivAt` | For a positive power mixture, the CrossMath slope is the derivative of the log of the mixture total in log input: the elasticity. |
| `bigeometric_eq_exp_slope` | The GK bigeometric derivative of the mixture is the exponential of that slope. |

The [review record](review-record.md) says how the questions added on
December 24, 2026 were reviewed and what is still open.
