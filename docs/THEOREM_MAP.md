# THEOREM MAP

The line locators in sections 1 and 2 refer to the historical
[v0.1.0-gcc-razor tag](https://github.com/DNYoussef/gcc-lean-lab/tree/00b6a9e91ccdb083b8e0f9b6bfa7becba0f63bdf).
Section 3 describes its witness examples. The later modules in sections 4
through 7 are indexed by declaration name. The notes describe the Lean
statements and distinguish their project interpretations. "Toolkit concept"
names a related implementation or test. The formula identifiers refer to an
external project registry. For the mathematical claims in sections 4-7,
read the declarations and hypotheses in
[MetaCalculus](../GccLeanLab/MetaCalculus.lean),
[LaneC](../GccLeanLab/LaneC.lean), [LaneC4](../GccLeanLab/LaneC4.lean)
and [LaneC5](../GccLeanLab/LaneC5.lean).

## 1. GCC_CanonicalCore.lean (zero imports, Lean >= 4.7.0)

### Transport (Czachor 2016 Eq. 18; Burgin-Czachor 2020 Ch. 2)

| Name | Line | Meaning | Toolkit concept |
|---|---|---|---|
| `Gen` | 51 | generator = bijection carrier -> base | `core/generators.py` alpha/beta generators |
| `CRing` | 61 | minimal commutative-ring class for the base | base arithmetic |
| `gadd/gmul/gneg/gsub/gzero/gone` | 99-104 | generated arithmetic `g.inv (g.to x (op) g.to y)` | generated arithmetic, `core/derivatives.py:120-145` |
| `gadd_comm` | 107 | transported commutativity | - |
| `gadd_assoc` | 112 | transported associativity | - |
| `gzero_add` | 117 | transported additive identity | coordinate-relative zero |
| `gadd_neg` | 122 | transported inverses | - |
| `gmul_comm` | 127 | transported mul commutativity | - |
| `gmul_assoc` | 132 | transported mul associativity | - |
| `gone_mul` | 137 | transported multiplicative identity | - |
| `gmul_gadd` | 142 | transported distributivity | - |

### The razor

| Name | Line | Meaning |
|---|---|---|
| `razor_add` | 155 | `g.to` maps generated + to base + (one step: conjugation is contentless) |
| `razor_mul` | 159 | same for * |
| `razor_zero` | 163 | same for 0 |
| `razor_one` | 167 | same for 1 |

### Discrete g-calculus

Background on generated calculus: Grossman (1981) and Burgin-Czachor
(2020), chapter 4. Here `gFTC` telescopes forward differences in
coordinates, and `const_gdiff_iff` proves the corresponding
constant-difference recurrence in coordinates.

| Name | Line | Meaning | Toolkit concept |
|---|---|---|---|
| `gdiff` | 180 | discrete g-derivative | meta-difference |
| `gsum` | 184 | generated running sum | meta-integral (discrete) |
| `gsum_zero/gsum_succ` | 188/191 | unfolding lemmas | - |
| `gFTC` | 199 | g-sum of g-differences telescopes, all generators at once | Fundamental Theorem II, `tests/test_fundamental_theorem_ii.py` |
| `aprog` | 212 | arithmetic progression in the base | - |
| `const_gdiff` | 227 | constant g-derivative -> aprog in coordinates | exponentials are geometric straight lines |
| `aprog_const_gdiff` | 246 | converse | - |
| `const_gdiff_iff` | 255 | the iff | - |

### Mean invariance (phi-demotion) and operation-wise certificates

| Name | Line | Meaning | Toolkit concept |
|---|---|---|---|
| `BMean/gmean` | 275/281 | transport of a symmetric idempotent binary operation | quasi-arithmetic midpoint as a special case, `scheme_robust_observables.py` |
| `gmean_idem/gmean_comm` | 284/288 | mean laws transport | - |
| `MeanAuto/recoord` | 294/302 | mean-compatible re-coordinatization | scheme change |
| `gmean_recoord` | 318 | a mean-compatible change of coordinates leaves that generated mean unchanged | chart dependence of means |
| `RingAuto/recoordRing` | 341/354 | ring-automorphism re-coordinatization | - |
| `gadd/gmul/gneg/gsub/gzero/gone_recoordRing` | 367-402 | all six constructions are invariant under the same full ring automorphism of the base | invariance under ring automorphisms |

An arithmetic midpoint transported through a continuous injective interval
chart is a quasi-arithmetic mean. Logarithm bases give the same generated
midpoint mean on positive reals because their coordinates differ by nonzero
rescaling (section 2, `gmean_scale_recoord`). Generated multiplication can
change under log-coordinate rescaling. The ring certificates require a full
ring automorphism, including preservation of the multiplicative identity.

### Pareto discipline

These results use two natural-number-valued objectives and two strictly
positive natural-number weights.

| Name | Line | Meaning | Toolkit concept |
|---|---|---|---|
| `Dominates/scalarize` | 421/425 | dominance; positive-weight scalarization | `multiscale_moo.py` |
| `scalarized_min_is_pareto` | 447 | scalarized minimizers are Pareto-optimal (soundness) | MOO selection validity |
| `Triad/bad_f1/bad_f2` | 481-494 | three-point nonconvex frontier | - |
| `middle_pareto` | 501 | the middle is Pareto-optimal | - |
| `middle_not_scalar_min` | 510 | the middle never minimizes the positive weighted sum for this pair (incompleteness witness) | Pareto frontier vs weighted sum |

(Names with subscript digits appear in source as Unicode subscripts.)

## 2. GccLeanLab/Capstone.lean (Mathlib v4.28.0)

### Charts and flows

| Name | Line | Meaning | Toolkit concept |
|---|---|---|---|
| `Chart` | 33 | chart = `Equiv` state space <-> coordinates | generator bijection |
| `nativeLine` / `apply_nativeLine` | 38/43 | straight motion in chart coordinates | linearizing coordinates |
| `chartEuler` / `apply_chartEuler` | 49/54 | Euler step taken in the chart | log-space integrator step |

### Transported arithmetic (Mathlib assumptions for each law)

`gadd..gone` (61-76), laws `gadd_comm` (104) .. `gmul_gadd` (146), simp-facing
`apply_*` razor lemmas (79-101) express the same transport laws as core
section 1 using sufficient Mathlib typeclass assumptions for each law.

### Discrete g-calculus

`gdiff/gsum` (154/158), `gFTC` (170), `aprog` (183),
`const_gdiff/aprog_const_gdiff/const_gdiff_iff` (193/213/221): same as core,
Mathlib classes.

### Means and re-coordinatization

`BMean/gmean` (232/238), `gmean_idem/gmean_comm` (243/248),
`MeanAuto/recoord/gmean_recoord` (252/257/262),
`midpointMean` (269), `scaleMeanAuto` (276),
`gmean_scale_recoord` (292) - the tombstone instance: nonzero rescaling
(e.g. by `1/log phi`) cannot change a generated midpoint mean.
`recoordRing` over `RingEquiv` + six `*_recoordRing` certificates (305-345).

### Pareto

The same scope applies: two natural-number-valued objectives and two strictly
positive natural-number weights.

`Dominates/ParetoOptimal/scalarize` (347-355),
`scalarized_min_is_pareto` (359), `Triad` witnesses (378-414).

### The analytic laboratory

| Name | Line | Meaning | Toolkit concept |
|---|---|---|---|
| `PosReal/logChart` | 416/419 | positive reals; log chart as honest `Equiv` | Exponential/Log generators |
| `geometricLine` / `geometricLine_logCoord` | 431/435 | exponential flow; additive in log coordinates | log-space transform |
| `multiplicativeEuler` / `multiplicativeEuler_pos` | 441/445 | geometric Euler step; positivity by type | positivity-preserving integration |
| `expFlow` / `logRate` / `logRate_expFlow` | 457/461/465 | exponential flow has constant log-rate | geometric derivative constancy |
| `geometricLine_eq_expFlow` / `logRate_geometricLine` | 481/489 | fork-collapse bridge; rate theorem on the canonical object | - |
| `OpenUnit/sigmoid/logit` | 497-504 | bounded states and their chart pieces | logit generator |
| `sigmoid_mem_openUnit/logit_sigmoid/sigmoid_logit/sigmoidToOpenUnit_logit` | 508-573 | the discharged round-trip obligations | - |
| `logitChart` | 579 | (0,1) ~= R as an honest `Equiv` | bounded-state coordinates |
| `logisticLine` / `logisticLine_logitCoord` | 586/591 | logistic straight lines | - |
| `logisticEuler` / `logisticEuler_mem` | 597/602 | bounded Euler step; cannot leave (0,1), by type | constraint preservation |

## 3. GccLeanLab/Tests.lean (concrete witness examples)

Sections: transported arithmetic under `shift5` (generated zero = -5 by
`decide`), discrete FTC concrete + at `logChart` (multiplicative FTC),
straight-line iff on an affine sequence, midpoint-mean values, the
phi-demotion rescaling tombstone, recoordRing certificates, Pareto Triad
numerics + soundness instantiation, log-chart values and flows, closed-form
multiplicative Euler, sigmoid/logit round trips, logitChart equivalence,
boundedness safety. A witness checks that the theorem applies to that
instance. Stronger assumptions can still pass whenever the instance
satisfies them.

## 4. GccLeanLab/MetaCalculus.lean (the toolkit operator layer)

### Gradient transform safe window (spec for the Python k-guardrail)

| Name | Meaning | Toolkit/agent-maker concept |
|---|---|---|
| `bgTransform` | `g * \|g\| ^ (2k-1)` (rpow) | `BigeometricTransform.transform` |
| `bgTransform_zero` | transform fixes 0 | - |
| `abs_bgTransform` | for `g /= 0`, `abs (bgTransform k g) = abs(g) ^ (2k)`; `bgTransform_zero` covers zero input | - |
| `bgTransform_pos_of_pos` / `bgTransform_neg_of_neg` | sign preservation | `test_bigeometric_merge_preserves_common_negative_sign` |
| `bgTransform_fixed` | unit magnitudes are fixed points | - |
| `bgTransform_contracts` | `0 < k < 1/2` and `abs(g) > 1` give `abs (bgTransform k g) < abs(g)` | `BigeometricConfig.k_max = 0.5` |
| `bgTransform_amplifies_of_k_le_zero` | `k <= 0` increases magnitude for `0 < abs(g) < 1` | `BigeometricConfig.k_min > 0` |
| `bgTransform_expands_of_half_lt_k` | `k > 1/2` increases magnitude for `abs(g) > 1` | guardrail upper bound |

### k(L) structural facts (shape only; fitted values stay empirical)

| Name | Meaning |
|---|---|
| `kOf` | `slope * logb 10 L + intercept` |
| `kOf_strictAntiOn` | negative slope -> strictly decreasing on L > 0 |
| `kOf_mem_Icc` | for negative slope and `L` in `[1, 10^12]`, the value lies in `[intercept + 12 slope, intercept]`; the production constants `-0.0137` and `0.1593` give the lower endpoint `-0.0051` (witnessed in Tests.lean) |

### Bigeometric derivative and Grossman-Katz constancy

| Name | Meaning | Toolkit concept |
|---|---|---|
| `powFlow` | `x ^ n` on PosReal | power-law test family |
| `bgDeriv` / `bgDerivMul` | log-log derivative; `exp` of it | `BigeometricDerivative` |
| `bgDeriv_powFlow` | `bgDeriv (powFlow n) = n` | log-log straight lines |
| `bgDerivMul_powFlow` | `D_BG[x^n] = exp n`, x-independent | `verify_power_law`, `constancy_analysis_v2.json` |

### F007 unified derivative (project definition)

Jane Grossman's *Meta-Calculus: Differential and Integral* (1981), section
2.8, p. 18, gives the argument-weighted meta-derivative. Registry entry F007
adds the nonlinear chart factors as part of the project definition.

| Name | Meaning | Toolkit concept |
|---|---|---|
| `f007Deriv` | `(v(a)/u(a)) * beta'(f a) * f'(a) / alpha'(a)`; weights read at the argument (corrected 2026-11-21 from the historical `v(f a)`, matching registry F007) | `UnifiedDerivative.__call__` (core/derivatives.py) |
| `f007_meta` | identity charts, any weights -> `(v a / u a) * f'(a)`; false under the historical reading, witness in Tests | registry F007 correction |
| `f007_classical` | identity charts, unit weights -> `deriv f` | classical specialization |
| `f007_geometric` | unit weights, identity input and log output give `deriv f a / f a` with Lean's total conventions. When `f` is differentiable at `a` and `f a > 0`, this is the logarithmic derivative | the F007-vs-NNC distinction in the module header |
| `f007_geometric_eq_deriv_log` | the unit-weight geometric specialization agrees with `deriv (log . f) a` for `f` differentiable at `a` and `f a /= 0` | chain-rule honesty |
| `f007_bigeometric` | unit weights and log on both axes give `a * deriv f a / f a` with Lean's total conventions. For differentiable `f` with `a > 0` and `f a > 0`, this is elasticity | L_BG elasticity |

### Registry sync (2026-11-21; meta-calculus-portfolio docs/FORMULA_CLAIMS.json)

| Name | Meaning | Registry entry |
|---|---|---|
| `metaDeriv` / `f007_eq_metaDeriv` | `D_{u,v}[f](a) = (v a / u a) * f'(a)`; equals F007 with identity charts | META_DERIVATIVE |
| `metaDeriv_add` / `metaDeriv_const_mul` | additivity and homogeneity for fixed weights, f and g differentiable at a | META_DERIVATIVE_LINEARITY |
| `geomDeriv` | `D_G[f](a) = exp (f'(a) / f(a))`, outer exponential included | GEOMETRIC_DERIVATIVE |
| `geomDeriv_eq_exp_f007` / `geomDeriv_eq_exp_deriv_log` | exp of the unit-weight F007 specialization with identity input and log output; exp of `deriv (log . f) a` when `f` is differentiable at `a` and `f a /= 0` | GEOMETRIC_DERIVATIVE |
| `geomDeriv_mul` / `geomDeriv_const` | `geomDeriv_mul` applies to factors differentiable at `a` with nonzero values there; `geomDeriv_const` sends constants to 1 | GEOMETRIC_DERIVATIVE |
| `scaledPowFlow` / `bgDeriv_scaledPowFlow` / `bgDerivMul_scaledPowFlow` | `D_BG[c x^m] = e^m` for every c > 0 | BG_SLOPE_POWER_LAW |

### The audit tombstone (AUDIT-2026-06-12, A1)

| Name | Meaning | Toolkit concept |
|---|---|---|
| `signSqrt` / `signSqrtInv` | odd square root and its genuine inverse | `SignedSqrt` (corrected generator) |
| `signSqrtChart` | the corrected odd sqrt IS a chart: both round trips proved - the proofs Python's old `Sqrt` silently failed | `test_generator_round_trip` |

## 5. GccLeanLab/LaneC.lean (Lane C3 registry entries, 2026-11-22)

Registry: meta-calculus-portfolio docs/FORMULA_CLAIMS.json (Kramers-Wannier:
docs/HONEST-STATUS.md section 8). Scope column = how the Lean statement
differs from the registry wording.

| Registry id | Declarations | Scope difference from the registry wording |
|---|---|---|
| F008 (refuted) | `Sym2`, `eigDisc`, `eigHi`, `eigLo`, `eigDisc_sq`, `det_sub_eigHi`, `det_sub_eigLo`, `gap2`, `F008Claim`, `F008HistoricalClaim`, `f008P1`, `f008P2`, `f008_mix`, `gap2_f008P1`, `gap2_f008P2`, `gap2_f008_mix`, `f008_sym`, `f008_refuted`, `f008_historical_refuted` | Claim stated for two symmetric 2x2 real factors whose product is also symmetric (the guarded normal scope); n-factor and n x n versions are not stated, but a two-factor counterexample already refutes the general claim. `gap2` is `spectral_gap` from simulations/spectral_gap_verification.py (second minus first of the sorted absolute eigenvalues) on 2x2 input, with eigenvalues in closed form; `det_sub_eigHi/Lo` check they are characteristic roots. Counterexample diag(1,2), diag(2,1): component gaps 1 and 1, composed gap 0. Not a Markov or Laplacian matrix pair; the grid's nine counterexamples are separate numerical evidence. Metric note (Keel review): `gap2` is the spacing between sorted absolute eigenvalues; it is not the subdominant-modulus (Markov) gap used by the triangle implementation, so this does not refute a claim restricted to Markov operators. Fair against the unrestricted registry formula, including the historical stronger bound. |
| META_FTC_I | `metaIntegral`, `meta_ftc_I` | Lean defines the meta-integral as the weighted interval integral `int_r^s u f`. Grossman (1981), section 2.12, p. 26, states that the sum over all partition cells of `f(a_i)` times the `u`-measure of cell `i` tends to the meta-integral as the mesh of the arithmetic partitions tends to zero. The Lean meta-derivative is `metaDeriv` from MetaCalculus.lean. Hypotheses: u continuous and positive everywhere (META_WEIGHT_DOMAIN; v needs none), f continuous on [r, s]; conclusion at every x in the open interval (r, s), matching "on the interior". Representation note (Keel review): `metaIntegral` is an ordinary weighted interval integral and `metaDeriv` the weighted ordinary derivative; equivalence with the partition-limit definition is not proved. The output weight v is arbitrary, which is weaker than the published domain requiring both weights continuous and positive (the theorem is therefore stronger there). |
| META_FTC_II | `metaChange`, `meta_ftc_II`, `metaChange_one` | Meta-change taken in the registry's integral form `int_r^s v h'` (META_CHANGE_ARGUMENT), so the two oriented integrals agree by pointwise cancellation of the positive input weight `u`. Mathlib's total derivative and interval integral allow the formal equality for every `h`, including cases without an ordinary derivative or integral. Grossman's partition-sum definition is outside this statement. For `v = 1`, `metaChange_one` recovers `h s - h r` assuming differentiability on the closed interval between the endpoints and interval integrability of the derivative. |
| LANE_EMDEN_N5_REGULAR | `laneEmdenN5`, `laneEmdenN5_pos`, `laneEmdenN5_hasDerivAt`, `laneEmdenN5_deriv_apply`, `laneEmdenN5_deriv`, `laneEmdenN5_sq_mul`, `laneEmdenN5_ode`, `laneEmdenN5_initial` | theta written as `(sqrt(1 + xi^2/3))^-1`. ODE `theta'' + 2 theta'/xi + theta^5 = 0` proved for every real xi /= 0 (registry: xi >= 0); at xi = 0 the 2 theta'/xi term is singular and is not formalized as a limit. Initial conditions theta(0) = 1, theta'(0) = 0 proved; uniqueness of the regular solution is not. |
| F005 | `NonzeroReal`, `recipChart`, `recipChart_apply`, `recipChart_symm`, `recipChart_involutive`, `recip_injOn`, `recip_hasDerivAt`, `logChart_recip` | Registry states only `alpha(x) = 1/x`; Lean adds what meta_calculus/core/generators.py `Reciprocal` implements: a chart (Equiv) on the nonzero reals that is its own inverse, injectivity on x /= 0, derivative `-(1/x)*(1/x)`, and negation in the log chart on positive reals. The Lean chart domain excludes zero. The toolkit's numerical reciprocal uses an epsilon guard near zero. |
| Kramers-Wannier dual map (HONEST-STATUS 8; no registry id) | `kwDual`, `kwDual_spec`, `kwDual_pos`, `kwDual_unique`, `kwDual_kwDual`, `kwDual_eq_self_iff`, `kwCritical`, `kwCritical_pos`, `sinh_two_kwCritical`, `kwDual_kwCritical`, `kwDual_eq_self_iff_critical` | `K* = arsinh(1/sinh 2K)/2` for K > 0: satisfies sinh 2K sinh 2K* = 1, is the unique such coupling, is positive, is an involution; self-dual iff sinh 2K = 1 iff K = log(1 + sqrt 2)/2. The Onsager free-energy duality is not formalized (research-level; stays a numerical check). |

Historical mutation check: six statement variants (wrong composed gap,
D g = f without v, u in place of v in the meta-change, theta^4 in place of
theta^5, derivative sign flipped, sqrt 3 in place of sqrt 2) were tried with
the unchanged proof scripts. All six scripts failed on the variants. This
reports sensitivity to the edits. Falsity of the variants and satisfiability
of the original hypotheses require separate evidence.

## 6. GccLeanLab/LaneC4.lean (Lane C4 registry entries, 2026-11-22)

Registry: meta-calculus-portfolio docs/FORMULA_CLAIMS.json, the agreed
PROVABLE_NOW queue of laneC/TRIAGE.md. Scope column = how the Lean statement
differs from the registry wording, including the Mathlib conventions a proof
relies on. File is ASCII only, so focusing bullets are written `next =>`.

| Registry id | Declarations | Scope difference from the registry wording |
|---|---|---|
| F002 | `idGen`, `idGen_apply`, `idGen_symm_apply`, `idGen_hasDerivAt`, `gadd_idGen`, `gmul_idGen` | `alpha(x) = x` as the chart `Equiv.refl` on R with what generators.py `Identity` implements: inverse is itself, derivative 1, and identity-generated arithmetic is ordinary arithmetic. The chart, inverse and arithmetic identities are definitional; the derivative statement is an analytic theorem supplied by Mathlib (Keel review). |
| F003 | `expGen`, `expGen_apply`, `expGen_symm_apply`, `expGen_hasDerivAt`, `range_expGen`, `logChart_apply`, `gadd_logChart`, `gmul_logChart`, `gzero_logChart` | `alpha(x) = exp(x)` as a chart from R onto the positive reals (`logChart.symm`), inverse log, derivative exp, range exactly (0, inf). Adds the generated arithmetic: exp-addition is multiplication, exp-multiplication is `x ^ log y`, exp-zero is 1. |
| F004 | `logGen`, `logGen_apply`, `logGen_symm_apply`, `logGen_hasDerivAt`, `expGen_eq_logGen_symm`, `gadd_logGen_symm`, `gmul_logGen_symm` | `alpha(x) = ln(x)` as a chart on its domain (0, inf), inverse exp, derivative 1/x for x > 0. Its domain is not all of R, so it is a generator only in the chart sense, not in the NNC_GENERATOR sense (its inverse exp is). ln-addition is log-sum-exp; ln-multiplication is ordinary addition. Uses the inherited ordinary addition and multiplication on the positive reals for `+` and `*` there (positive reals with ordinary addition are not a field; Keel review). |
| NNC_GENERATOR | `nncGen`, `nncGen_apply`, `nncGen_add`, `nncGen_mul`, `id_isGenerator`, `exp_isGenerator`, `sqrtAbs_not_isGenerator` | A one-to-one `alpha : R -> R` gives `Equiv.ofInjective : R ~ range alpha`, so A = range alpha and alpha carries + and * to alpha-addition and alpha-multiplication (the other arithmetic laws transport by Capstone.lean section 2). The source's examples I and exp are one-to-one; the audit's old `sqrt |x|` is not. Order on A is not formalized here. |
| NNC_STAR_ISOMORPHISM | `gdiv`, `apply_gdiv`, `iota`, `iota_apply`, `b_iota`, `iota_nncGen`, `iota_bijective`, `iota_gadd`, `iota_gsub`, `iota_gmul`, `iota_gdiv`, `iota_gzero`, `iota_gone`, `iota_lt_iff` | Stated for arbitrary charts `a = alpha^-1 : X ~ R`, `b = beta^-1 : Y ~ R`, with `iota = a.trans b.symm`; `iota_nncGen` recovers `iota(alpha t) = beta t`, i.e. `iota(x) = beta(alpha^-1 x)`. One-to-one and onto B, preserves add, sub, mul, div, zero, one. Order preservation is for the chart-induced orders (`x <_alpha y` iff `a x < a y`), which makes it immediate; that these coincide with the real order on A and B for increasing generators is not proved. |
| NNC_STAR_DERIVATIVE | `starQuot`, `b_starQuot`, `coordRep`, `StarTendsto`, `starDeriv`, `starTendsto_quot_iff`, `starTendsto_starDeriv`, `starTendsto_unique`, `starDeriv_gadd`, `starDeriv_gmul_const`, `starDeriv_classical`, `starDeriv_geometric`, `starDeriv_bigeometric` | The *-limit is defined through the charts: the argument tends to x0 in the topology transported by a (punctured) and values converge in the topology transported by b. Main theorem: the beta-quotient has *-limit L iff `beta^-1 o f o alpha` has classical derivative `b L` at `a x0`. The value lies in B by its type. beta-additivity and beta-homogeneity need differentiability of the coordinate representatives. f is total on X (source: defined on an alpha-interval around a). "Only *-uniform functions have constant derivative" is not formalized. Specializations: identity charts give `deriv`, (id, log) gives `geomDeriv`, (log, log) gives `bgDerivMul`. Totality note (Keel review): `starDeriv` is a total definition; at a non-differentiable coordinate representative Mathlib's derivative defaults to 0, so `starDeriv` then returns the codomain chart's inverse at 0. The substantive content is the limit characterization and the existence theorem under differentiability, not the definition's value everywhere. |
| BG_DERIVATIVE | `starQuot_logChart`, `bgDeriv_eq_elasticity`, `bgDerivMul_eq_exp_elasticity` | For `f : PosReal -> PosReal` agreeing with a real F that is differentiable at x: `D_BG[f](x) = exp(x F'(x) / F(x))`. The limit definition is covered by `starDeriv_bigeometric` plus `starTendsto_quot_iff` at (logChart, logChart), and `starQuot_logChart` identifies the quotient with Grossman-Katz's `(f(x)/f(a))^(1/(ln x - ln a))`. Hypothesis is differentiability of F at x, not existence and positivity of the limit; positivity of f is carried by the type. |
| META_WEIGHT_DOMAIN | `IsWeight`, `isWeight_one`, `isWeight_exp`, `IsWeight.mul`, `IsWeight.div`, `not_isWeight_id`, `metaDeriv_pos_iff`, `metaDeriv_eq_zero_iff`, `meta_ftc_I_of_weight` | `IsWeight w` = continuous and positive on all of R. Defining consequences: 1 and exp are weights, weights are closed under product and quotient (so v/u is a weight), the identity is not one, under a weight pair the meta-derivative has the sign and zeros of the classical derivative, and META_FTC_I applies to every weight u. |
| META_MEASURE_ARGUMENT | `metaMeasure`, `metaMeasure_eq_metaIntegral_one`, `metaMeasure_one`, `metaMeasure_pos`, `metaMeasure_add`, `metaMeasure_exp` | Meta-measure taken in the registry's integral form `int_r^s u` (interval integral, endpoints in either order). Proved: it is the meta-integral of 1, unit weight gives s - r, a weight gives positive measure for r < s, additivity over adjacent intervals, the value for u = exp. Grossman's limit over n-fold arithmetic partitions (Riemann sums of `u(a_i)`) is not formalized. Totalized integral (Keel review): a non-integrable integrand gives 0; genuine weights are integrable on finite intervals, so the stated results do not rely on that default. |
| META_CHANGE_ARGUMENT | `metaChange_def`, `metaChange_eq_metaIntegral`, `metaChangeAtValue`, `metaChange_ne_atValue` (with `metaChange`, `meta_ftc_II`, `metaChange_one` from LaneC.lean) | Meta-change in the registry's integral form `int_r^s v f'`, i.e. the v-meta-integral of f'. The point of the entry (v read at arguments, not at values) is proved by a witness: v = exp, f(x) = x + 1 on [0, 1] gives `e - 1` against `e^2 - e` for the value reading. Uses Mathlib's `deriv`, which is 0 where f is not differentiable (the registry assumes f smooth), and the totalized integral, which is 0 for a non-integrable integrand; the unrestricted meta-change identities do not establish integrability (Keel review). The argument-versus-value witness is substantive. Partition-sum definition not formalized. |
| CZACHOR_TRANSPORTED_ARITHMETIC | `czachorField`, `czachor_add`, `czachor_mul`, `czachor_map_add`, `czachor_map_mul` (with `gadd`, `gmul` and their laws in Capstone.lean) | For a bijection `f : X ~ R`, Mathlib's `Equiv.field` transports the whole field structure, and its + and * are definitionally Czachor's `f^-1(f x + f y)` and `f^-1(f x * f y)`; f is additive and multiplicative for it. For example, `logChart` maps positive states onto all of R and transports the real field to that carrier. In the opposite direction, `expGen` uses the positive reals as coordinates. Their ordinary addition and multiplication are closed, and each Capstone law uses its own assumptions on the coordinate type. The registry's general closure condition for a proper range is outside the field theorem. |
| BH_ENTROPY_CHART | `bhSRef`, `bhSRef_pos`, `le_bhSRef`, `bhEntropyChart`, `bhEntropyStar`, `bhEntropyStar_apply`, `bhEntropyChart_strictMono`, `bhEntropyChart_add`, `bhEntropyChart_hasDerivAt` | `S -> exp(S / S_ref)` is a chart R ~ (0, inf) with inverse `S_ref log`, for any S_ref > 0; `S_ref = max(k_B, S_BH(M0)) >= k_B > 0`. "Not new dynamics": strictly monotone, additive entropies become products, and along any differentiable history `dS*/dt = S* S'/S_ref` has the sign of S'. S_BH(M0) is a free real parameter here; units are not modeled. |
| SCHWARZSCHILD_RADIUS | `schwarzschildRadius`, `schwarzschildRadius_pos`, `schwarzschildRadius_mul`, `schwarzschildRadius_add`, `mass_of_schwarzschildRadius`, `schwarzschild_factor_eq_zero_iff` | Definition `2 G M / c^2` with: positive for G, M, c > 0, proportional (and additive) in M, with `M = r_s * c^2 / (2 * G)` for nonzero `G` and `c`, and the metric factor `1 - r_s/r` vanishes exactly at r = r_s (r /= 0). The metric itself and its derivation from the Einstein equations are not formalized. |
| SHANNON_NORMALIZED_ENTROPY | `shannonH`, `shannonNorm`, `IsProb`, `shannonH_eq`, `zero_mul_log_zero`, `IsProb.le_one`, `shannonH_nonneg`, `shannonH_single`, `shannonH_uniform`, `shannonH_le_log`, `shannonNorm_mem`, `shannonNorm_uniform`, `shannonNorm_card_one` | Over any finite index type, N = its cardinality, natural log. `0 log 0 = 0` comes from Mathlib's `log 0 = 0` (via `Real.negMulLog`). For a probability vector (`IsProb`: all entries nonnegative and summing to one), `0 <= H <= log N` and, for `N > 1`, normalized entropy lies in `[0, 1]`. A certain outcome has `H = 0`. For `N > 0` the uniform distribution has `H = log N`, and for `N > 1` its normalized entropy is 1. At `N = 1` Mathlib's real division by zero gives normalized entropy 0, matching the project convention. Not proved: uniqueness of the maximizer, or that H = 0 only for certain outcomes. |
| STM_FERMI_DERIVATIVE | `fermi`, `stmKernel`, `fermi_hasDerivAt`, `stmKernel_pos`, `stmKernel_neg`, `stmKernel_zero` | `K(E) = sech(E/(2kT))^2/(4kT)` with sech written `(cosh)^-1` and kT = k_B T > 0 one parameter. Proved: K = -df/dE for the Fermi function `1/(1 + exp(E/kT))`, K > 0, K even, `K(0) = 1/(4kT)`. Not proved: normalization `int K dE = 1`. The voltage-to-energy conversion is outside the statement. |
| AMPLITUDE_FOUR_POINT_ASSOCIAHEDRON | `fourPoint_pullback`, `fourPoint_canonical`, `fourPoint_pos`, `fourPoint_symm`, `fourPoint_residue` | One-forms are not formalized; the pullback of `ds/s - dt/t` to `t = C - s` is stated as the derivative of `log s - log(C - s)` on 0 < s < C, which is `1/s + 1/t`. Adds: canonical form `C/(s t)`, positivity on the interior, s <-> t symmetry, and the positive endpoint coefficient limit 1 at s = 0 (the theorem concerns a scalar coefficient; for the differential form, changing from s to t reverses orientation, so the upper-boundary residue has the opposite sign; Keel review). |
| BH_RADIATION_ENTROPY | `bhEntropy`, `hawkingTemp`, `bhEntropy_eq`, `bhEntropy_hasDerivAt`, `radEntropy`, `closureEntropy`, `radEntropy_add_closure`, `bhEntropy_mono`, `radEntropy_nonneg`, `radEntropy_hasDerivAt` | S_BH (r_s form) and T_H enter as the registry definitions, not derived. `bhEntropy_eq` gives `S_BH = 4 pi k_B G M^2/(hbar c)` for nonzero `c`, `G` and `hbar`. `radEntropy_add_closure` gives `S_rad + S_closure = S_BH(M0) - S_BH(M)`. The signs `S_rad >= 0` and `S_closure <= 0` hold for `0 <= M <= M0`, `kB >= 0` and positive `c`, `G`, `hbar`. For nonzero `kB`, `c`, `G`, `hbar` and `M`, the first-law derivative is `c^2/T_H` and `radEntropy_hasDerivAt` gives `dS_rad/dM = (4/3)(-c^2)/T_H`. The model assigns entropy `4/(3 T_H)` per unit of energy emitted at the instantaneous Hawking temperature. The 4/3 coefficient is stipulated in the model. "No unitarity" is a physics remark with no formal content. |
| BH_BLACKBODY_EVAPORATION | `stefanBoltzmann`, `bhPower`, `evapK`, `evapK_div`, `bhPower_div`, `evapMass`, `evapTime`, `evapMass_hasDerivAt`, `evapMass_zero`, `evapMass_evapTime`, `evapMass_solves` | sigma and `P = 4 pi r_s^2 sigma T_H^4` are definitions with the registry's formulas. For nonzero `kB`, `hbar`, `c`, `G` and `M`, `P/c^2 = hbar c^4/(15360 pi G^2 M^2)`. For nonzero `kB`, `hbar`, `c`, `G` and positive radicand `M0^3 - 3Kt`, the explicit history `M(t) = (M0^3 - 3Kt)^(1/3)` (real rpow) solves `dM/dt = -P/c^2`. It starts at `M0` for `M0 >= 0`, and is zero at `t_evap = 5120 pi G^2 M0^3/(hbar c^4)` for nonzero `hbar`, `c` and `G`. Not proved: uniqueness of the ODE solution. `information_recovery_time` (the plotting midpoint) is not covered. |
| COSMOLOGY_REGULATED_VACUUM | `vacuum_prefactor`, `regulated_vacuum` | Bochner integral over (0, inf) for E_c > 0, evaluated with Mathlib's Gamma integral (`Gamma 4 = 3! = 6`); the phase-space prefactor `(1/2) 4 pi/(2 pi)^3 = 1/(4 pi^2)` is a separate identity. Mathlib's integral is 0 for a non-integrable function, so the nonzero value also certifies integrability. SI conversion and the naturalness caveats are outside the statement. |
| QUANTUM_PROJECTIVE_ANGLE | `projAngle`, `projAngle_smul`, `projAngle_comm`, `projAngle_self`, `projAngle_nonneg`, `projAngle_le_pi_div_two`, `projAngle_of_inner_eq_zero` | Any complex inner product space (registry: finite vectors). Proved: invariance under nonzero complex rescaling of either vector (the phase quotient), symmetry, angle 0 for a ray with itself, range [0, pi/2] (from nonnegativity and Mathlib's totalized arccosine, which returns 0 above 1; it does not establish that the normalized overlap is at most 1; Keel review), pi/2 for orthogonal vectors. For a zero vector Mathlib's `x/0 = 0` gives pi/2; the registry excludes zero vectors. Not proved: the triangle inequality (metric on projective space) or the stacked-real-coordinate equivalence. |
| QUANTUM_STATIONARY_STATE | `stationaryPhase`, `stationaryPhase_eq`, `stationaryState`, `stationaryState_zero`, `stationaryPhase_hasDerivAt`, `stationaryState_schrodinger`, `norm_stationaryState` | Complex normed space, Ham a continuous linear operator, eigen-equation `Ham psi0 = E_n psi0` with E_n real. Proved: `psi(t) = exp(-i E_n t/hbar) psi0` (phase written with a real angle; `stationaryPhase_eq` gives the registry form) has `psi(0) = psi0`, satisfies `i hbar psi' = Ham psi` (hypothesis hbar /= 0), and keeps its norm. Not proved: uniqueness of the Schroedinger solution with that initial value. |
| QUANTUM_SPECTRAL_FUNCTION | `specFun`, `inner_basis_sum`, `specFun_basis`, `specFun_one`, `specFun_mul` | f(H) is a spectral-sum construction `sum_n f(E_n) <n|v> |n>` from an arbitrary orthonormal basis and real labels (finite index set); no independently supplied Hamiltonian is connected to those data, and the basis identity verifies the construction (Keel review). Proved: `f(H)|n> = f(E_n)|n>`, the constant 1 gives the identity, and `(fg)(H) = f(H) g(H)`. Taking `H` to be the construction for the identity label gives powers for monomials. The defining sum evaluates a polynomial by combining those powers with its coefficients. Not related here to Mathlib's continuous functional calculus. |
| BH_STATE_ENTROPY | `vonNeumann`, `matLog`, `neg_trace_mul_matLog`, `density_isProb`, `vonNeumann_bounds` | rho a complex Hermitian matrix; S_vN defined from Mathlib's eigenvalues; `log rho` defined on the eigenbasis as `U diag(log p) U*`, with Mathlib's `log 0 = 0` giving `0 log 0 = 0` on the kernel. Proved: `-Tr(rho log rho) = -sum p log p`; for positive semidefinite trace-one rho the eigenvalues form a probability vector and `0 <= S_vN <= log N`. Uses `open scoped ComplexOrder` for positive semidefiniteness. The entanglement-entropy interpretation is not formalized. |
| MULTIMETRIC_DIFFUSION_COORDINATES | `diffusion_stationary`, `diffusion_power_eq`, `diffusion_distance` | Finite chain. Assumes a complete pi-orthonormal right eigenbasis: `P Psi = Psi diag(lam)` and `Psi^T diag(pi) Psi = 1` (columns of Psi are the psi_j), pi > 0. From these: `P^t = Psi diag(lam^t) Psi^T diag(pi)` and the squared distance of rows `i` and `k` is `sum_u (P^t(i,u) - P^t(k,u))^2 / pi_u`. It equals the squared Euclidean distance of the vectors with all N coordinates `lam_j^t psi_j(i)` and `lam_j^t psi_j(k)` (signed powers allowed, nonnegative integer `t`). See [Coifman and Lafon 2006, Appendix A, p. 21, after eq. (A.1)](https://www.math.ucdavis.edu/~strohmer/courses/270/diffusion_maps.pdf#page=17). The assumed real basis already implies symmetry of `diag(pi) P`, which is detailed balance for a Markov matrix. The statement uses neither a separate reversibility assumption nor connectedness. It assumes the basis exists. `diffusion_stationary` separately proves `pi_u = d_u / sum d` is stationary for `P_uv = W_uv / d_u` when `W` is symmetric and each `d_u = sum_v W_uv` is positive. These are conditional matrix identities: stationarity does not need nonnegative weights, and the distance theorem's weights are not automatically connected to that construction (Keel review). Truncation to fewer modes is not covered. |
| QUANTUM_REAL_MATRIX_EMBEDDING | `realEmbed`, `realJ`, `realEmbed_re_im`, `map_re_mul`, `map_im_mul`, `realEmbed_mul`, `realEmbed_add`, `realEmbed_one`, `realEmbed_I`, `realJ_mul_self`, `realEmbed_conjTranspose`, `realEmbed_mul_realJ`, `realEmbed_injective` | Square matrices over any finite index type, block form via `Matrix.fromBlocks` on `n + n`. Proved: the registry form `Gamma(A + iB) = [[A, -B], [B, A]]`; Gamma is additive, multiplicative, unital and injective; `Gamma(i 1) = J`, `J^2 = -1`, adjoint goes to transpose, Gamma commutes with J. Multipartite composition is not covered (as the registry says). |
| AMPLITUDE_BCFW_CROSSING | `spinorMomentum`, `spinorMomentum_det`, `bcfw_crossing`, `spinorMomentum_littleGroup`, `bcfw_crossing_alt` | Momenta as 2x2 bispinors `p = lambda lambdatilde^T` (outer product), which are null (det 0). Proved: `(i lambda, i lambdatilde)` is a spinor decomposition of -P. Also proved: for nonzero complex `s`, the little-group rescaling `(s lambda, s^-1 lambdatilde)` leaves P fixed and `(-lambda, lambdatilde)` also gives -P, so the registry rule is a valid convention, not a forced one. Helicity and sewing-sign conventions are not formalized. |

Historical mutation check: 26 statement variants were tried with the unchanged
proof scripts (identity-addition read as multiplication, exp-addition
as addition, ln-multiplication as multiplication, alpha carrying + to *, iota
carrying + to *, the *-limit read as minus the derivative, elasticity without the
factor x, the weight sign reversed, unit meta-measure r - s, meta-change different
from e - 1, Czachor + read as *, entropy chart additive, horizon at 2 r_s,
H <= log N / 2, kernel = +df/dE, coefficient 1/s - 1/t, radiation entropy rising
with M, evaporation rate doubled, Gamma(4) dropped, a ray orthogonal to itself,
Schroedinger without i, f(H)|n> = (f(E_n) + 1)|n>, trace sign dropped, square
dropped on the diffusion side, Gamma reversing products, crossing giving +P). All
26 scripts failed on the variants. This reports sensitivity to the edits.
Falsity of the variants and satisfiability of the original hypotheses require
separate evidence. The recorded `#print axioms` run on 92 main declarations
reported only propext, Classical.choice, and Quot.sound.

## 7. GccLeanLab/LaneC5.lean (Lane C5 registry entries, 2026-11-22)

Registry: meta-calculus-portfolio docs/FORMULA_CLAIMS.json, the eight entries
the owner resolution of laneC/TRIAGE.md (section "Resolution") moved to
PROVABLE_NOW under the rule "classify by the narrowest precise statement the
entry makes; record the broader claim separately". Each row proves only the
narrow statement. The last sentence of each scope note names the broader
claim, which is NOT covered by these declarations and keeps the category the
resolution gave it. File is ASCII only.

| Registry id | Declarations | Scope difference from the registry wording |
|---|---|---|
| BEKENSTEIN_HAWKING_ENTROPY | `horizonArea`, `bhEntropyArea`, `planckArea`, `bhEntropyArea_horizon`, `bhEntropyArea_planck`, `bhEntropyArea_natural` | The area form `k_B c^3 A/(4 G hbar)` with `A = 4 pi r_s^2` equals the r_s form `bhEntropy` (LaneC4, r_s = `schwarzschildRadius`); the area form equals `k_B A/(4 l_P^2)` with `l_P^2 = G hbar/c^3`, and is `A/4` in units k_B = c = G = hbar = 1. Pure algebra with no hypotheses: at c = 0 or G hbar = 0 both sides are 0 by Mathlib's `x/0 = 0`, so the identities say nothing physical there. Units are not modeled. Not covered: the entropy-area law itself (that a black hole has this entropy), which stays RESEARCH_LEVEL. |
| F006 | `f006`, `f006Pos`, `f006Slope`, `f006Pos_hasDerivAt`, `f006_of_nonneg`, `f006_of_nonpos`, `f006_neg`, `f006_zero`, `f006Slope_pos`, `f006Slope_continuous`, `f006Neg_hasDerivAt`, `f006_hasDerivAt`, `f006_deriv`, `f006_contDiff_one`, `f006_strictMono`, `f006_ge_self`, `f006_surjective`, `f006Chart`, `f006Chart_apply` | The registry formula with Mathlib's `Real.sign` (sign 0 = 0, as numpy) and scale l. Proved for l /= 0: alpha is odd, has derivative `p'(abs x)` at every x including the junction x = 0 (where the two branches are glued by one-sided derivatives), and is C1. For l > 0: the slope is positive (generators.py's own argument via `exp t >= 1 + t`), alpha is strictly increasing, `alpha(x) >= x` for x >= 0 (the bracket generators.py `inverse` uses), and alpha is onto R, so `f006Chart` is a chart R ~ R. C2 is not claimed (the slope has a corner at 0). The float64 clipping at s = 40, the overflow behavior and the brentq inverse are implementation details outside the statement. Not covered: the physical reading as a quantum-classical interpolation, which stays NUMERICAL_ONLY. |
| NR_1PLUSLOG_SLICING | `onePlusLogRHS`, `onePlusLog_invariant`, `onePlusLog_alpha` | The Lean result is a scalar implication for real functions of `t`. It assumes `alpha' = -2 K alpha`, `gamma > 0` and `(log sqrt gamma)' = -alpha K` for every real `t`. The direct ADM reading is zero shift at a fixed spatial point ([Alcubierre, section II.A, eqs. (9)-(10), (14)](https://arxiv.org/pdf/gr-qc/0210050v2#page=3)). In the original spatial coordinates along `dx/dt = -beta`, the derivative of `log sqrt gamma` also includes the shift-divergence term `sum_i partial_i beta^i`. Applying the same scalar volume equation in flow coordinates uses the pulled-back volume density, including the Jacobian. Proved: `alpha - log gamma` is constant, so `alpha(0) = gamma(0) = 1` gives `alpha = 1 + log gamma` (the "1+log" relation). The Lie derivative, the shift, the 3+1 split, the volume equation and the gauge's behavior near singularities are not formalized. Not covered: slicing on a full 3+1 spacetime, which stays RESEARCH_LEVEL. |
| COSMOLOGY_FLAT_FRW | `decelParam`, `cosmoLambda`, `friedmann_lambda`, `vacuum_of_cosmoLambda`, `frw_decel`, `frw_decel_single` | Algebra at one instant with scale factor and its first two derivatives as real numbers `a, a1, a2`. Both Friedmann equations are hypotheses: `(a1/a)^2 = 8 pi G rho/(3 c^2)` and `a2/a = -(4 pi G/(3 c^2))(rho + 3p)` with `rho = rho_m + rho_r + rho_vac`, `p = rho_r/3 - rho_vac` (w = 0, 1/3, -1). Proved: `q = -a a2/a1^2 = (rho_m/2 + rho_r - rho_vac)/rho` (hypotheses G, c, a, rho nonzero); the vacuum part of `8 pi G rho/(3 c^2)` is the `Lambda c^2/3` term with `Lambda = 8 pi G rho_vac/c^4`, and rho_vac is recovered from Lambda; single-component values 1/2, 1, -1. The normalized reference power laws and any observational inference are outside the statement. Not covered: deriving the Friedmann equations from the Einstein equations and the perfect-fluid FRW geometry, which stays RESEARCH_LEVEL. |
| DIFFUSION_RG_HEURISTICS | `IsStochastic`, `IsStochastic.mulVec_one`, `isStochastic_one`, `IsStochastic.mul`, `IsStochastic.pow`, `markovIter`, `markovIter_succ`, `cplx`, `pow_mulVec_eigen`, `IsStochastic.norm_eig_le_one`, `specGap`, `IsStochastic.specGap_mem`, `decayExp`, `decayExp_nonneg`, `norm_pow_eq_decay`, `eigenmode_decay`, `flipP`, `flipP_isStochastic`, `flip_unit_modulus_not_fixed` | Finite index type, real row-stochastic P (P >= 0, rows sum to 1). Proved: constant vectors are right eigenvectors with eigenvalue 1 (automatic, as the registry says); stochastic matrices are closed under products and powers; `X_(k+1) = P X_k` for `X_k = P^k X`; complex eigenpairs of the complexified P (`cplx`) satisfy `P^k v = lam^k v` and `abs lam <= 1`, so `gap = 1 - abs lam` lies in [0, 1] and the decay exponent is >= 0; for lam /= 0, `abs lam ^ k = (2^k)^(-d)` with `d = -log(abs lam)/log 2`, so each eigenmode amplitude decays as a power law in the scale 2^k. The flip chain `[[0,1],[1,0]]` has eigenvalue -1 of modulus 1 whose mode changes sign each step, so unit modulus alone is not a fixed mode. `specGap` is stated for any eigenvalue: the ordering that picks lambda_2 (second largest modulus) and the existence of eigenvalues are not formalized; the spectral gap is not shown to bound finite-time contraction (the registry says it is not one), and feature survival and cluster separation are not covered. At lambda = 0, Mathlib's log 0 = 0 makes decayExp return 0; this is not a physical decay exponent. The power-law theorem excludes zero. Constant-one preservation gives a nonzero eigenvector only for a nonempty index type. Not covered: the renormalization-group reading of these diagnostics, which stays NUMERICAL_ONLY. |
| TRIANGLE_CANONICAL_NORMALIZATION | `triL1`, `triL2`, `triL3`, `tri_sum`, `tri_vertices`, `tri_reconstruct`, `triJac`, `triJacInv`, `tri_affine`, `tri_affine_inv`, `triJac_det`, `triJacInv_det`, `triJacInv_mul`, `tri_density` | `L1 + L2 + L3 = 6`, so `b_i = L_i/6` are barycentric coordinates of the triangle with vertices (-2, 0), (2, 2), (0, -2) (each L_i is 6 at its vertex and 0 at the other two, and `(x, y) = sum b_i V_i`). The substitution `(x, y) -> (b1, b2)` is affine with linear part `triJac`, determinant -1/12; the inverse substitution has linear part `triJacInv`, determinant -12, and `triJacInv * triJac = 1` (the independent barycentric check). Coefficient: `abs(det)/(b1 b2 b3) = 18/(L1 L2 L3)` as a pointwise identity of real functions (both sides 0 where some L_i = 0, by Mathlib's `x/0 = 0`). The determinants are -1/12 and -12. Absolute normalization gives 18. The ordered simplex form using db1 wedge db2 would instead pull back with coefficient -18; +18 requires reversed orientation. That orientation choice and the canonical-form/residue theorem are not formalized. Graph feature weights and transition-row PCA are project choices outside the statement. Not covered: the differential-form statement (that Omega is the canonical form of the triangle, with wedge products and residues), which stays RESEARCH_LEVEL. |
| LANE_EMDEN_EQUATION | `laneEmden_radial`, `laneEmden_equation` | Hypotheses on an interval 0 < r < R: theta has first and second derivatives theta1, theta2 (explicit functions, not Mathlib's `deriv`), theta > 0, `rho = rho_c theta^n`, `P = K_c theta^(n+1)` for an independent positive constant `K_c`. When `n /= 0`, writing the conventional polytrope with `K` gives `K_c = K rho_c^(1+1/n)`. The remaining hypotheses are `m' = 4 pi r^2 rho`, `P' = -G m rho/r^2`, with G, K_c, rho_c > 0. n is any real index with n > -1 (needed so n + 1 > 0 and the scale a^2 is positive); theta^n and theta^(n+1) are `Real.rpow`, used only where theta > 0, so real polytropic indices such as n = 1.5 are covered (a natural index k is the case n = (k : Real), and `Real.rpow_natCast` converts those powers to Mathlib's `x ^ k`). Proved: `theta'' + 2 theta'/r + (4 pi G rho_c^2/((n+1) K_c)) theta^n = 0` on (0, R), and with `a^2 = (n+1) K_c/(4 pi G rho_c^2)`, `Theta(xi) = theta(a xi)` has derivatives `a theta1(a xi)`, `a^2 theta2(a xi)` and satisfies the registry ODE for 0 < xi < R/a. The center xi = 0 (singular term), the surface theta = 0 and existence of an equilibrium are not formalized; the regular n = 5 solution is LANE_EMDEN_N5_REGULAR (section 5). Not covered: the solver-behavior claims (power-coordinate integration, stopping at the first zero), which stay NUMERICAL_ONLY. |
| CZACHOR_OSCILLATOR_SPECTRUM | `czachorEnergy`, `czachorEnergy_apply`, `czachorEnergy_gform`, `czachorEnergy_transported`, `czachorEnergy_succ`, `czachorEnergy_spacing`, `czachor_power_level`, `czachor_power_spectrum` | For a bijection `f : X ~ R` (Capstone `Chart`), `E_n = f^-1(f(alpha) f(beta)(2n+1))` is `(alpha (*) beta) (*) ((2_f (*) n_f) (+) 1_f)` in Czachor's operations `gadd`/`gmul` with `m_f = f^-1(m)`, and equals `alpha * beta * (2 * n + 1)` in the transported field `czachorField f` (LaneC4), whose numerals and casts are definitionally `f^-1` of the real ones; consecutive levels satisfy `E_(n+1) = E_n (+) (2_f (*) (alpha (*) beta))`, i.e. spacing `2 f(alpha) f(beta)` in chart coordinates. The project's positive power chart is stated directly on reals: for alpha, beta > 0 and kap < 1, `(alpha^p beta^p (2n+1))^(1-kap) = alpha beta (2n+1)^(1-kap)` with `p = 1/(1-kap)` (real rpow); it is not packaged as a `Chart X R` because x^p maps (0, inf) onto (0, inf), not onto R. No positivity of `f(alpha) f(beta)` or ordering of levels is claimed for general f. Not covered: that the ordinary harmonic oscillator has spectrum (2n+1) hbar omega/2 (the unbounded eigenproblem the transport starts from) and the full composite weight/geometry model, which stay RESEARCH_LEVEL. |

Historical mutation check: eight statement variants were tried with the unchanged
proof scripts (horizon area 2 pi r_s^2, F006 even instead of odd,
alpha = 1 + 2 log gamma, rho_r coefficient 1/2 in q, stochastic eigenvalue
modulus strictly below 1, triangle coefficient 36, Lane-Emden without the factor
2 on theta'/xi, Czachor numeral 3 in place of 2). All eight scripts failed on
the variants. This reports sensitivity to the edits. Falsity of the variants
and satisfiability of the original hypotheses require separate evidence. The
recorded `#print axioms` run on 43 main declarations reported only propext,
Classical.choice, and Quot.sound.
