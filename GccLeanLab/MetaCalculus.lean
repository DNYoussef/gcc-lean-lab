/-
# Meta-calculus operator layer

Formalizes the operator core of the meta-calculus toolkit
(the meta-calculus toolkit, `meta_calculus/core/derivatives.py`):

* the gradient transform `g * |g| ^ (2k-1)` and its safe window (0, 1/2] -
  pointwise bounds that motivate the Python k-guardrail
  (`BigeometricConfig.k_min/k_max` in the-agent-maker);
* the affine k(L) form's structural facts (monotonicity, range bounds) -
  never the fitted coefficients, which are empirical;
* the bigeometric derivative through log charts and the Grossman-Katz
  power-law constancy `D_BG[x^n] = e^n` (the toolkit's `verify_power_law`,
  checked numerically there, proved here);
* the F007 unified derivative `(v(a)/u(a)) * beta'(f a) * f'(a) / alpha'(a)`
  (registry formula attributed to Grossman 1981 meta-calculus weights, not checked against the book)
  with specialization lemmas recovering the classical and fixed-weight meta derivatives and the
  formulas for the geometric and bigeometric log-slopes (`f'/f` and `a f'/f`);
* registry sync (2026-11-21): the registry's fixed-weight meta-derivative and
  its linearity, the geometric derivative with its outer exponential and
  multiplicative product rule, and the bigeometric power law for any
  positive coefficient.

Published anchors (in the toolkit's references/ tree): Grossman & Katz 1972,
Grossman 1981 *Meta-Calculus*, Grossman 1983 *Bigeometric Calculus*,
Bashirov et al. 2008. Design note: F007 is stated over plain functions, not
`Equiv`s - the derivative formula needs differentiability, not bijectivity,
and the toolkit's `UnifiedDerivative` likewise just evaluates the formula.

## What this file proves, in plain words

1. The gradient transform `g -> g * |g| ^ (2k-1)` keeps the sign, sends 0 to 0, and for g nonzero has
   magnitude `|g| ^ (2k)`. The stated bounds give contraction for `|g| > 1` and `0 < k < 1/2`,
   amplification for `|g| > 1` and `k > 1/2`, and amplification for `0 < |g| < 1` and `k <= 0`. The
   magnitude formula gives the wider comparisons by monotonicity in the exponent. Gradients of size 1
   are fixed for every k.
2. With negative slope, `k(L) = slope * log10 L + intercept` is strictly decreasing for `L > 0`; on
   `[1, 10^12]` its values lie in `[intercept + 12 * slope, intercept]`.
3. For positive x and c, `x ^ n` has slope n in log-log coordinates (multiplicative form `e ^ n`), and
   `c * x ^ m` has slope m (multiplicative form `e ^ m`).
4. With unit weights, F007 gives the ordinary derivative (identity generators), `f' / f` (log output
   generator) and `a * f' / f` (log generators on both axes); with identity generators and general
   weights it gives `(v a / u a) * f'(a)`. These are identities of the Lean formula, junk values included.
5. For f and g differentiable and nonzero at a point, the geometric derivative `exp (f' / f)` of the
   product is the product of the geometric derivatives. The Lean formula gives 1 for every constant,
   including the zero constant.
6. The odd square root `sign x * sqrt |x|` is a genuine chart (invertible both ways).

## Idea of the argument

Everything is elementary real analysis. The gradient bounds of part 1 compare exponents with the
base `|g|` held fixed; part 2 uses that the base-10 logarithm is increasing on positive inputs.
Part 3 writes `log (x ^ n)` as `n * log x`, so in the chart `u = log x` the function is a straight
line, whose slope is the ordinary derivative of a linear map. Parts 4 and 5 unfold the definitions
and use the rule `(log |t|)' = 1 / t` for `t != 0` (with Lean's zero convention for `deriv Real.log 0`)
and the sum and product rules; the field algebra at
the end is the common-denominator identity `f'/f + g'/g = (f' g + f g') / (f g)`. Part 6 is a case
split on the sign.

## Comparison with the published route

(A) [BH2016, Sect. 5.1] computes the constant `e ^ n` for the bigeometric derivative of
`x ^ n` with n a positive integer. [BR2011, Sect. 2] relates the real multiplicative limit to
`exp (f'/f)` for positive differentiable functions; for nonvanishing complex functions, Sect. 3
Example 1 gives the constant case and Sect. 4 (b) states the product rule. Earlier notes on [GK1972]
point to its treatment of the bigeometric and two-generator calculi. We did not open a source
stating the F007 weight formula (the 1981 meta-calculus book was seen as a catalogue entry only), and
we did not find the gradient-transform window or the affine k(L) bounds stated in the sources
consulted; these two concern the toolkit's own parameters. Grossman 1983 and Bashirov et al. 2008,
named in the anchors above, were not opened for this file.

(B) Route. For the power law, [BH2016, Sect. 5.1] substitutes `x ^ n` into the ratio of the limit:
for h > 0, h != 1, the ratio `f(h x) / f(x)` is `h ^ n`, and raising it to `1 / ln h` gives `e ^ n`.
The Lean proof instead changes coordinates to `u = log x`, differentiates the line `u -> n * u`,
and exponentiates the slope. Both calculations use that a power law is rescaled by a change of
scale. Lean rewrites the log-log function as `u -> n * u` and differentiates it; in the published
calculation, setting `s = ln h` turns the logarithm of the limit expression into the difference
quotient `n * s / s = n` of the same line. For the product rule,
[BR2011] states it and says it follows directly from the definition; the published proof steps are
not available for comparison. The Lean proof applies the ordinary product rule, uses
`exp (p + q) = exp p * exp q`, and
clears denominators in the equality of exponents. Our `geomDeriv` is a formula; [BR2011, Sect. 2]
starts from the limit `(f(t+h)/f(t)) ^ (1/h)` and states that it equals the formula for positive
differentiable f.

## References

* [BH2016] Khirod Boruah and Bipan Hazarika, "Bigeometric Calculus and its applications",
  arXiv:1608.08088, 2016 (HTML version, first half read in full; Sect. 5.1 Eqs. 5.1-5.2 and Examples).
* [BR2011] Agamirza Bashirov and Mustafa Riza, "Complex Multiplicative Calculus",
  arXiv:1103.1462, 2011 (HTML version; Sect. 2, Sect. 3 Eq. 3 and Example 1, Sect. 4 (b) used).
* [GK1972] Michael Grossman and Robert Katz, "Non-Newtonian Calculus", 2006 printing, isbn:0912938013
  (authors' site only; section and page numbers Sect. 4.3 pp. 26-27 and Sect. 6.8 are from earlier
  batches and were not rechecked here).
* [Gro1981] Jane Grossman, "Meta-Calculus: Differential and Integral", 1981, isbn:0977117022
  (catalogue entry only).
-/

import GccLeanLab.Capstone

noncomputable section

namespace GCC

/-! ## 1. The bigeometric gradient transform and its safe window

`bgTransform k g = g * |g| ^ (2k-1)`, so `|bgTransform k g| = |g| ^ (2k)` for g nonzero.
The Python optimizer path (`BigeometricTransform.transform`) clamps k to
[0.05, 0.5]. The bounds below compare the input and output magnitudes for one application of the
transform.

Undergraduate fact used throughout: for a base b > 1, `t -> b ^ t` is strictly increasing, and
for a base 0 < b < 1 it is strictly decreasing; here the base is `|g|`. -/

/-- The k-weighted gradient transform `g * |g| ^ (2*k - 1)` (a power with a real
exponent). It keeps the sign of g; for g
nonzero its magnitude is `|g| ^ (2k)` (see `abs_bgTransform`). At g = 0 the factor g makes it 0. -/
def bgTransform (k g : ℝ) : ℝ :=
  g * |g| ^ (2 * k - 1)

/-- The transform sends 0 to 0 (the factor g is 0). -/
@[simp]
theorem bgTransform_zero (k : ℝ) : bgTransform k 0 = 0 := by
  simp [bgTransform]

/-- Magnitude law: for g nonzero, the transform raises the magnitude to the power 2k, that is
`|g * |g| ^ (2k-1)| = |g| ^ (2k)`. Why: `|g| * |g| ^ (2k-1) = |g| ^ (1 + (2k-1))` by adding exponents. -/
theorem abs_bgTransform (k : ℝ) {g : ℝ} (hg : g ≠ 0) :
    |bgTransform k g| = |g| ^ (2 * k) := by
  -- |g| is strictly positive, which the exponent-addition law for real powers needs
  have habs : (0 : ℝ) < |g| := abs_pos.mpr hg
  -- |a * b| = |a| * |b|, and a real power of a nonnegative number is nonnegative so its |.| is itself
  rw [bgTransform, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg g) _)]
  -- |g| = |g| ^ 1, then add exponents: 1 + (2k - 1) = 2k
  calc |g| * |g| ^ (2 * k - 1)
      = |g| ^ (1 : ℝ) * |g| ^ (2 * k - 1) := by rw [Real.rpow_one]
    _ = |g| ^ (1 + (2 * k - 1)) := (Real.rpow_add habs 1 (2 * k - 1)).symm
    _ = |g| ^ (2 * k) := by rw [show (1 : ℝ) + (2 * k - 1) = 2 * k by ring]

/-- Sign preservation, positive case: g > 0 gives a positive value (product of two positives). -/
theorem bgTransform_pos_of_pos (k : ℝ) {g : ℝ} (hg : 0 < g) :
    0 < bgTransform k g :=
  mul_pos hg (Real.rpow_pos_of_pos (abs_pos.mpr (ne_of_gt hg)) _)

/-- Sign preservation, negative case: g < 0 gives a negative value (negative times positive). -/
theorem bgTransform_neg_of_neg (k : ℝ) {g : ℝ} (hg : g < 0) :
    bgTransform k g < 0 :=
  mul_neg_of_neg_of_pos hg (Real.rpow_pos_of_pos (abs_pos.mpr (ne_of_lt hg)) _)

/-- Unit-magnitude gradients are fixed points for every k: if `|g| = 1` then `1 ^ (2k-1) = 1`, so the
transform returns g. -/
theorem bgTransform_fixed (k : ℝ) {g : ℝ} (h : |g| = 1) :
    bgTransform k g = g := by
  rw [bgTransform, h, Real.one_rpow, mul_one]

/-- THE anti-explosion theorem: inside the safe window 0 < k < 1/2, the
transform strictly contracts every large gradient. Why: the magnitude becomes `|g| ^ (2k)` and,
as the base `|g|` exceeds 1 and `2k < 1`, this is below `|g| ^ 1`. (The hypothesis 0 < k is not
used by this proof; only k < 1/2 and `1 < |g|` are.) -/
theorem bgTransform_contracts {k g : ℝ} (hk0 : 0 < k) (hk : k < 1 / 2)
    (hg : 1 < |g|) : |bgTransform k g| < |g| := by
  -- |g| > 1 forces g to be nonzero, so the magnitude law applies
  have hgne : g ≠ 0 := by
    intro h
    rw [h, abs_zero] at hg
    linarith
  rw [abs_bgTransform k hgne]
  -- for a base above 1, t -> base ^ t is strictly increasing; compare exponents 2k < 1
  calc |g| ^ (2 * k) < |g| ^ (1 : ℝ) := by
        rw [Real.rpow_lt_rpow_left_iff hg]
        linarith
    _ = |g| := Real.rpow_one _

/-- Below the window (k <= 0), every gradient with 0 < |g| < 1 is strictly
amplified (pointwise; the divergence of `|g| ^ (2k)` as g -> 0 for k < 0 is
the limit-level reading, not proved here). At k = 0 every nonzero input has output magnitude 1;
for k > 0 the output magnitude tends to 0 as the input tends to 0 (informal remarks). Why it holds:
the base `|g|` lies in (0, 1), where `t -> |g| ^ t` is strictly
decreasing, and the exponent 2k <= 0 is below 1, so `|g| ^ (2k) > |g| ^ 1`. -/
theorem bgTransform_amplifies_of_k_le_zero {k g : ℝ} (hk : k ≤ 0)
    (hg0 : 0 < |g|) (hg1 : |g| < 1) : |g| < |bgTransform k g| := by
  -- positive magnitude means g is nonzero, so the magnitude law applies
  have hgne : g ≠ 0 := abs_pos.mp hg0
  rw [abs_bgTransform k hgne]
  -- decreasing power for a base in (0, 1): exponent 2k < 1 gives the larger value
  calc |g| = |g| ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ < |g| ^ (2 * k) :=
        Real.rpow_lt_rpow_of_exponent_gt hg0 hg1 (by linarith)

/-- Above the window (k > 1/2) large gradients are strictly amplified:
the explosion reading returns (pointwise: one output magnitude is compared with one input magnitude;
no optimizer dynamics are modelled). This gives a pointwise reason to cap k at 1/2 when the aim is
to avoid amplifying inputs of magnitude above 1. Why it holds: base `|g| > 1`
and exponent `2k > 1`, so `|g| ^ (2k) > |g| ^ 1` (increasing power). -/
theorem bgTransform_expands_of_half_lt_k {k g : ℝ} (hk : 1 / 2 < k)
    (hg : 1 < |g|) : |g| < |bgTransform k g| := by
  -- |g| > 1 forces g to be nonzero
  have hgne : g ≠ 0 := by
    intro h
    rw [h, abs_zero] at hg
    linarith
  rw [abs_bgTransform k hgne]
  -- increasing power for a base above 1, with exponent 2k > 1
  calc |g| = |g| ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ < |g| ^ (2 * k) := by
        rw [Real.rpow_lt_rpow_left_iff hg]
        linarith

/-! ## 2. Structural facts about the affine k(L) form

Only the SHAPE is mathematics; the fitted coefficients (-0.0137, 0.1593,
R^2 = 0.71 on 8 points) are empirical and live in the toolkit's
identifiability tests, not here. -/

/-- The affine-in-log10 k formula: `k(L) = slope * log10 L + intercept`. Here `Real.logb 10 L` is the
base-10 logarithm for L > 0. At negative L it uses `|L|`, and at L = 0 it returns 0 (so
`kOf slope intercept 0 = intercept`); the theorems below restrict to L > 0 or L >= 1. -/
def kOf (slope intercept L : ℝ) : ℝ :=
  slope * Real.logb 10 L + intercept

/-- Negative slope makes k strictly decreasing on positive scales: log10 is strictly increasing,
and multiplying an inequality by a negative number reverses it. -/
theorem kOf_strictAntiOn {slope intercept : ℝ} (h : slope < 0) :
    StrictAntiOn (kOf slope intercept) (Set.Ioi 0) := by
  intro a ha b hb hab
  -- a < b (both positive) gives log10 a < log10 b
  have hlog : Real.logb 10 a < Real.logb 10 b :=
    Real.logb_lt_logb (by norm_num) ha hab
  -- multiply by the negative slope: the inequality flips
  have := mul_lt_mul_of_neg_left hlog h
  simp only [kOf]
  linarith

/-- Range bound: across scales L in [1, 10^12] the affine form stays inside
[intercept + 12*slope, intercept]. Instantiated at the production constants
this interval EXITS the transform's safe window: with the quoted constants the value at
`L = 10^12` is `0.1593 - 12 * 0.0137 = -0.0051`, below the positive range. (That instantiation is a
numerical remark about the toolkit's constants; the theorem assumes a strictly negative slope and
allows any intercept.)
Why: log10 L lies in [0, 12] for L in [1, 10^12]; with a negative slope the product
`slope * log10 L` lies between `12 * slope` and 0. -/
theorem kOf_mem_Icc {slope intercept L : ℝ} (h : slope < 0)
    (hL1 : 1 ≤ L) (hL2 : L ≤ (10 : ℝ) ^ (12 : ℝ)) :
    kOf slope intercept L ∈ Set.Icc (intercept + 12 * slope) intercept := by
  -- L >= 1 implies L > 0
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le one_pos hL1
  -- log10 L >= 0 because L >= 1
  have hlog0 : 0 ≤ Real.logb 10 L :=
    Real.logb_nonneg (by norm_num) hL1
  -- log10 L <= 12 because L <= 10^12 and log10 is increasing and log10 (10^12) = 12
  have hlog12 : Real.logb 10 L ≤ 12 := by
    have h2 : Real.logb 10 L ≤ Real.logb 10 ((10 : ℝ) ^ (12 : ℝ)) := by
      -- base 10 is greater than 1, so its logarithm preserves order on positive inputs; the build
      -- reports that the last two fallback alternatives below are never executed
      first
        | exact Real.logb_le_logb (by norm_num) hL2
        | exact Real.logb_le_logb_of_le (by norm_num) hL0 hL2
        | exact Real.logb_le_logb_right (by norm_num) hL2
        | (gcongr <;> first | assumption | norm_num)
    -- log base 10 undoes the power of 10
    have h12 : Real.logb 10 ((10 : ℝ) ^ (12 : ℝ)) = (12 : ℝ) := by
      rw [Real.logb_rpow] <;> norm_num
    linarith
  constructor
  -- lower bound: (-slope) * (12 - log10 L) >= 0, a product of two nonnegative numbers; expanding it
  -- gives `intercept + 12 * slope <= slope * log10 L + intercept`, which nlinarith checks
  · simp only [kOf]
    nlinarith
  -- upper bound: (-slope) * log10 L >= 0, a product of two nonnegative numbers, which nlinarith
  -- checks as `slope * log10 L + intercept <= intercept`
  · simp only [kOf]
    nlinarith

/-! ## 3. The bigeometric derivative and Grossman-Katz power-law constancy

The bigeometric derivative reads a positive-to-positive map through log
charts on BOTH axes; its multiplicative form is `D_BG[f](x) = exp (bgDeriv f x)`.
The toolkit checks `D_BG[x^n] = e^n` numerically (`verify_power_law`,
`constancy_analysis_v2.json`, CV = 0.0000); here it is a theorem.

Relation to the published definition [BH2016, Eq. 5.1]: the limit
`lim_{h->1} (f(h x) / f(x)) ^ (1 / ln h)`. Writing `h = exp s`, the logarithm of the expression
inside is `(H(log x + s) - H(log x)) / s` with `H(u) = log (f (exp u))`. When H is differentiable at
`log x`, continuity of `exp` makes the limit `exp (H'(log x))`; if f is differentiable at x the chain
rule gives `H'(log x) = x f'(x) / f(x)`. Our `bgDeriv` takes `H'(log x)` as the definition; the
comparison with the limit is not proved in Lean. If H is not differentiable at `log x`, the limit
cannot be finite and strictly positive, since its logarithm would then give a finite derivative of
H; the ordinary limit can still be 0, and then `bgDeriv` is 0 by convention and `bgDerivMul` is 1. -/

/-- Power flow `x ^ n` on positive reals (real exponent n). `PosReal` stores a real number together with
a proof that it is positive; for x > 0, `x ^ n = exp (n * log x) > 0` for every real n. -/
def powFlow (n : ℝ) (x : PosReal) : PosReal :=
  ⟨x.1 ^ n, Real.rpow_pos_of_pos x.property n⟩

/-- Log-log (additive) form of the bigeometric derivative: the ordinary derivative of
`u -> log (f (exp u))` at `u = log x`, that is, the slope of f drawn on log-log paper. It is an
ordinary slope wherever that function is differentiable at the point; elsewhere Mathlib's `deriv`
returns 0 by convention. -/
def bgDeriv (f : PosReal → PosReal) (x : PosReal) : ℝ :=
  deriv (fun u : ℝ => Real.log (f (logChart.symm u)).1) (Real.log x.1)

/-- Multiplicative form: `D_BG[f](x) = exp (bgDeriv f x)`, the form Grossman and Katz call the
bigeometric derivative; for differentiable positive f its chain-rule form is `exp (x f'(x) / f(x))`,
as recorded in earlier notes on [GK1972]. -/
def bgDerivMul (f : PosReal → PosReal) (x : PosReal) : ℝ :=
  Real.exp (bgDeriv f x)

/-- Power functions have constant bigeometric log-derivative `n`: in log-log
coordinates `x ^ n` is the straight line of slope n. Why: `log ((exp u) ^ n) = n * u`, and the derivative
of the linear map `u -> n * u` is n at every point (any real n, any x > 0). -/
theorem bgDeriv_powFlow (n : ℝ) (x : PosReal) :
    bgDeriv (powFlow n) x = n := by
  unfold bgDeriv
  -- the log-log function is u -> n * u, because `log ((exp u) ^ n) = n * log (exp u) = n * u`
  have hfun : (fun u : ℝ => Real.log ((powFlow n) (logChart.symm u)).1)
      = fun u : ℝ => n * u := by
    funext u
    change Real.log ((Real.exp u) ^ n) = n * u
    rw [Real.log_rpow (Real.exp_pos u), Real.log_exp]
  rw [hfun]
  -- derivative of a constant multiple of the identity: (n * u)' = n
  have h : HasDerivAt (fun u : ℝ => n * u) n (Real.log x.1) := by
    simpa using (hasDerivAt_id (Real.log x.1)).const_mul n
  exact h.deriv

/-- Grossman-Katz constancy: `D_BG[x ^ n] = e ^ n`, independent of x (any real n, any x > 0).
[BH2016, Sect. 5.1] computes the constant for a positive integer n by a direct limit. Ours is the
derivative route and covers every real n. -/
theorem bgDerivMul_powFlow (n : ℝ) (x : PosReal) :
    bgDerivMul (powFlow n) x = Real.exp n := by
  unfold bgDerivMul
  rw [bgDeriv_powFlow]

/-! ## 4. The F007 unified derivative

`D*_w f(a) = (v(a) / u(a)) * beta'(f a) * f'(a) / alpha'(a)`
(registry entry F007 in meta-calculus-portfolio docs/FORMULA_CLAIMS.json;
toolkit `core/derivatives.py`; Grossman 1981). Both weights are read at the
argument a (toolkit registry entry F007; we did not verify the convention against Grossman's book,
which was consulted as a catalogue entry only). Reading v at f(a) instead would give a different
formula for non-unit weights. Unit-weight
lemmas cannot tell the two apart; `f007_meta` below can. The specialization
lemmas recover the ordinary and fixed-weight derivatives and the formulas for the geometric and
bigeometric log-slopes (a separate theorem recovers `geomDeriv` by exponentiating the geometric one);
this is what the Python `UnifiedDerivative` implements. -/

/-- The F007 weighted unified derivative.

Stated over bare `deriv`: where a function is not differentiable, Mathlib's
`deriv` is 0 and the formula degrades accordingly (0-division yields 0 in
real-field convention). The specialization lemmas below are
unconditional identities about the formula itself - the honest analytic
statement under hypotheses is `f007_geometric_eq_deriv_log`.

The formula uses the values of the weights u and v at a. Suppose f and alpha are differentiable at a,
beta is differentiable at `f a`, and alpha has a differentiable local inverse at `alpha a`. If
`alpha'(a) != 0` and `u a != 0`, the chain rule gives the derivative of `t -> beta (f (alpha^(-1) t))`
at `t = alpha a`, scaled by `v a / u a`; the inverse contributes the factor `1 / alpha'(a)`. Outside
such hypotheses the Lean definition still returns a value (undefined `deriv` is 0, division by 0 is
0). The formula comes from the toolkit registry; the source book was seen as a catalogue entry only. -/
def f007Deriv (u v alpha beta : ℝ → ℝ) (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  (v a / u a) * deriv beta (f a) * deriv f a / deriv alpha a

/-- Classical specialization: unit weights, identity generators. Why: `1 / 1 = 1`, `deriv id = 1`
(so the factors `deriv beta (f a)` and `deriv alpha a` are both 1), leaving `deriv f a`. -/
theorem f007_classical (f : ℝ → ℝ) (a : ℝ) :
    f007Deriv (fun _ => 1) (fun _ => 1) id id f a = deriv f a := by
  simp [f007Deriv]

/-- Geometric specialization: with unit weights, the identity input generator and `Real.log` as output
generator, F007 gives `f' / f`, the log-derivative whose exponential is the geometric derivative.
An unconditional FORMULA identity (`deriv f a` appears on both sides, junk
values included); see `f007_geometric_eq_deriv_log` for the version with
differentiability hypotheses. Why: `deriv log t = inv t` (`Real.deriv_log`, an identity for every real t,
with `inv 0 = 0`), so the formula reads `inv (f a) * deriv f a`; `ring` rewrites that as the quotient. -/
theorem f007_geometric (f : ℝ → ℝ) (a : ℝ) :
    f007Deriv (fun _ => 1) (fun _ => 1) id Real.log f a
      = deriv f a / f a := by
  simp [f007Deriv, Real.deriv_log]
  ring

/-- The geometric specialization agrees with the honest chain-rule object
`deriv (fun s => log (f s))` wherever f is differentiable and nonvanishing. Why: chain rule for the
logarithm,
`deriv (fun s => Real.log (f s)) a = deriv f a / f a` when f is differentiable at a and `f a != 0`
(`deriv.log`); for negative inputs `Real.log` takes the logarithm of the absolute value. -/
theorem f007_geometric_eq_deriv_log {f : ℝ → ℝ} {a : ℝ}
    (hf : DifferentiableAt ℝ f a) (hfa : f a ≠ 0) :
    f007Deriv (fun _ => 1) (fun _ => 1) id Real.log f a
      = deriv (fun s => Real.log (f s)) a := by
  rw [f007_geometric, deriv.log hf hfa]

/-- Bigeometric specialization: with unit weights and `Real.log` on BOTH axes, F007 gives
`a * f'(a) / f(a)`, the log of `D_BG[f](a) = exp(a f'/f)`. Unconditional
formula identity, same caveat as `f007_geometric`. Why: with log generators on both axes the formula
is `inv (f a) * deriv f a / inv a` (using `deriv log t = inv t`); `inv_inv` and `ring` turn this into
`a * deriv f a / f a`. At a = 0 or f a = 0 both sides are 0 under `inv 0 = 0`, so no case split is
needed. For f differentiable and positive near a positive a, `a f'(a) / f(a)` is the log-log slope
(the elasticity); this theorem proves only the algebraic specialization. -/
theorem f007_bigeometric (f : ℝ → ℝ) (a : ℝ) :
    f007Deriv (fun _ => 1) (fun _ => 1) Real.log Real.log f a
      = a * deriv f a / f a := by
  simp [f007Deriv, Real.deriv_log, div_eq_mul_inv, inv_inv]
  ring

/-! ## 5. The audit's tombstone: signSqrtChart

The toolkit's original `Sqrt` generator mapped x to sqrt|x| while inverting
as y^2 - silently wrong for x < 0 (AUDIT-2026-06-12, finding A1). That
object is unconstructible here: a `Chart` is an `Equiv`, and Lean demands
the two round-trip proofs below. The corrected Python class `SignedSqrt`
cites this chart as its formal counterpart. -/

/-- Odd square root `sign(x) * sqrt |x|`, written piecewise: `sqrt x` for x >= 0, `-sqrt (-x)` below. -/
def signSqrt (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.sqrt x else -Real.sqrt (-x)

/-- Its genuine inverse `sign(y) * y ^ 2`, written piecewise: `y ^ 2` for y >= 0, `-(y ^ 2)` below. -/
def signSqrtInv (y : ℝ) : ℝ :=
  if 0 ≤ y then y ^ 2 else -(y ^ 2)

/-- The corrected odd square root IS a chart: here a chart is a bijection together with its inverse, and
both round trips prove. Each is a split on the sign,
using `(sqrt t) ^ 2 = t` (t >= 0) for the first round trip and `sqrt (y ^ 2) = |y|` for the second. -/
def signSqrtChart : Chart ℝ ℝ where
  toFun := signSqrt
  invFun := signSqrtInv
  left_inv := by
    intro x
    unfold signSqrt signSqrtInv
    -- split on the sign of x
    by_cases hx : 0 ≤ x
    -- x >= 0: sqrt x >= 0 picks the first branch of the inverse, and (sqrt x) ^ 2 = x
    · rw [if_pos hx, if_pos (Real.sqrt_nonneg x), Real.sq_sqrt hx]
    -- x < 0: -sqrt(-x) is negative, so the inverse takes its second branch, giving
    -- -((-sqrt(-x)) ^ 2) = -(-x) = x
    · have hxlt : x < 0 := not_le.mp hx
      have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.mpr (by linarith)
      rw [if_neg hx,
        if_neg (by linarith : ¬ (0 : ℝ) ≤ -Real.sqrt (-x)),
        neg_sq, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ -x), neg_neg]
  right_inv := by
    intro y
    unfold signSqrt signSqrtInv
    -- split on the sign of y
    by_cases hy : 0 ≤ y
    -- y >= 0: y ^ 2 >= 0, and sqrt (y ^ 2) = y
    · rw [if_pos hy, if_pos (sq_nonneg y), Real.sqrt_sq hy]
    -- y < 0: the inverse gives -(y ^ 2) < 0, so the forward map is -sqrt (y ^ 2) = -|y| = y
    · have hylt : y < 0 := not_le.mp hy
      -- y ^ 2 > 0 because y is negative: since -y > 0, (-y) * (-y) = y ^ 2 is positive
      have hy2 : 0 < y ^ 2 := by nlinarith
      rw [if_neg hy,
        if_neg (by linarith : ¬ (0 : ℝ) ≤ -(y ^ 2)),
        neg_neg, Real.sqrt_sq_eq_abs, abs_of_neg hylt, neg_neg]

/-! ## 6. Registry sync (2026-11-21)

Lean counterparts of entries in meta-calculus-portfolio docs/FORMULA_CLAIMS.json:
F007 at non-constant weights, META_DERIVATIVE, META_DERIVATIVE_LINEARITY,
GEOMETRIC_DERIVATIVE with its outer exponential, and BG_SLOPE_POWER_LAW for
any positive coefficient.

Convention: in this section `Real` is the type of real numbers and `Ne x y` means `x != y`; this is
only notation. In the linearity results the weights u, v are fixed functions while f varies.
Known background: the geometric derivative is `exp (f'/f)` with the product rule
and the value 1 on nonzero constants [BR2011, Sect. 2, Sect. 4 and Example 1 of Sect. 3, stated
there for complex functions without zeros]. -/

/-- With identity generators F007 is the fixed-weight meta-derivative
`(v a / u a) * f'(a)`. Reading `v (f a)` instead would change the result whenever
`v (f a) != v a`, `u a != 0` and `deriv f a != 0` (for example at a = 0 with `u t = 1`, `v t = t`,
`f t = t + 1` the two readings give 0 and 1); Tests.lean carries a concrete witness.
Why: `deriv id = 1`, so the formula collapses to `v a / u a * deriv f a`. -/
theorem f007_meta (u v f : Real -> Real) (a : Real) :
    f007Deriv u v id id f a = v a / u a * deriv f a := by
  simp [f007Deriv]

/-- The registry's meta-derivative with weights u, v (META_DERIVATIVE): the classical derivative scaled
by the weight ratio `v a / u a` at the point a. The form is the registry's; Grossman's book was seen
as a catalogue entry only. -/
def metaDeriv (u v f : Real -> Real) (a : Real) : Real :=
  v a / u a * deriv f a

/-- F007 with identity generators is the meta-derivative (restates `f007_meta`). -/
theorem f007_eq_metaDeriv (u v f : Real -> Real) (a : Real) :
    f007Deriv u v id id f a = metaDeriv u v f a :=
  f007_meta u v f a

/-- META_DERIVATIVE_LINEARITY, additivity, for fixed weights: if f and g are differentiable at a,
the meta-derivative of `f + g` is the sum. Why: the derivative of a sum is the sum of derivatives,
and the weight factor `v a / u a` is a common factor that distributes. -/
theorem metaDeriv_add {u v f g : Real -> Real} {a : Real}
    (hf : DifferentiableAt Real f a) (hg : DifferentiableAt Real g a) :
    metaDeriv u v (fun x => f x + g x) a = metaDeriv u v f a + metaDeriv u v g a := by
  have h : HasDerivAt (fun x => f x + g x) (deriv f a + deriv g a) a :=
    hf.hasDerivAt.add hg.hasDerivAt
  unfold metaDeriv
  -- replace deriv (f + g) by deriv f + deriv g, then distribute the weight factor
  rw [h.deriv]
  ring

/-- META_DERIVATIVE_LINEARITY, homogeneity, for fixed weights: a constant factor k comes out, provided
f is differentiable at a. Why: `(k f)' = k f'` (`deriv_const_mul`), and the weight factor commutes
with k. -/
theorem metaDeriv_const_mul {u v f : Real -> Real} {a : Real} (k : Real)
    (hf : DifferentiableAt Real f a) :
    metaDeriv u v (fun x => k * f x) a = k * metaDeriv u v f a := by
  unfold metaDeriv
  rw [deriv_const_mul k hf]
  ring

/-- Grossman-Katz geometric derivative `D_G[f](a) = exp (f'(a) / f(a))`
(registry GEOMETRIC_DERIVATIVE, outer exponential included). This formula agrees with the limit of
`(f(a+h)/f(a)) ^ (1/h)` as `h -> 0` for positive differentiable f [BR2011, Sect. 2]. Lean's formula
returns 1 if f is not differentiable at a or if `f a = 0`, since the exponent is 0 in either case. -/
def geomDeriv (f : Real -> Real) (a : Real) : Real :=
  Real.exp (deriv f a / f a)

/-- With unit weights, the identity input generator and `Real.log` as output generator, exponentiating
F007 gives `geomDeriv`; an identity of the totalized formulas for every f and a (uses
`f007_geometric`). -/
theorem geomDeriv_eq_exp_f007 (f : Real -> Real) (a : Real) :
    geomDeriv f a = Real.exp (f007Deriv (fun _ => 1) (fun _ => 1) id Real.log f a) := by
  rw [f007_geometric, geomDeriv]

/-- And exp of the classical derivative of log f, where f is differentiable
and nonzero (the chain rule `(log f)' = f'/f`). -/
theorem geomDeriv_eq_exp_deriv_log {f : Real -> Real} {a : Real}
    (hf : DifferentiableAt Real f a) (hfa : Ne (f a) 0) :
    geomDeriv f a = Real.exp (deriv (fun s => Real.log (f s)) a) := by
  rw [geomDeriv, deriv.log hf hfa]

/-- The multiplicative product rule `D_G[f g] = D_G[f] * D_G[g]`, for f and g differentiable at a
and nonzero there (the same property is stated in [BR2011, Sect. 4 (b)]). Why: the product rule gives
`(f g)' = f' g + f g'`; dividing by `f g` gives `f'/f + g'/g`, and `exp (x + y) = exp x * exp y`.
The final `field_simp` checks that common-denominator identity, which is where `f a != 0` and
`g a != 0` are needed. -/
theorem geomDeriv_mul {f g : Real -> Real} {a : Real}
    (hf : DifferentiableAt Real f a) (hg : DifferentiableAt Real g a)
    (hfa : Ne (f a) 0) (hga : Ne (g a) 0) :
    geomDeriv (fun x => f x * g x) a = geomDeriv f a * geomDeriv g a := by
  have h : HasDerivAt (fun x => f x * g x) (deriv f a * g a + f a * deriv g a) a :=
    hf.hasDerivAt.mul hg.hasDerivAt
  unfold geomDeriv
  -- combine the two exponentials on the right into one exp of a sum, and expand deriv (f g)
  rw [<- Real.exp_add, h.deriv]
  -- the exponents must agree: (f' g + f g') / (f g) = f' / f + g' / g
  congr 1
  dsimp only
  field_simp

/-- `geomDeriv` returns 1 for every constant, the identity for multiplication: the ordinary derivative is
0 and `exp 0 = 1`. For the zero constant this uses Lean's convention `0 / 0 = 0`. The published
constant rule applies to nonzero constants [BR2011, Sect. 3, Example 1]. -/
theorem geomDeriv_const (c a : Real) :
    geomDeriv (fun _ => c) a = 1 := by
  simp [geomDeriv]

/-- Scaled power flow `c * x ^ m` on positive reals (c > 0 by the type, real exponent m). -/
def scaledPowFlow (c : PosReal) (m : Real) (x : PosReal) : PosReal :=
  Subtype.mk (c.1 * x.1 ^ m) (mul_pos c.property (Real.rpow_pos_of_pos x.property m))

/-- BG_SLOPE_POWER_LAW: the bigeometric log-derivative of `c * x ^ m` is m for
every positive c; the coefficient only shifts the log-log line. Why: `log (c * (exp u) ^ m) =
log c + m * u`, a line of slope m, whose derivative is m. -/
theorem bgDeriv_scaledPowFlow (c : PosReal) (m : Real) (x : PosReal) :
    bgDeriv (scaledPowFlow c m) x = m := by
  unfold bgDeriv
  -- the log-log function is u -> log c + m * u (log of a product, then log of a power)
  have hfun : (fun u : Real => Real.log ((scaledPowFlow c m) (logChart.symm u)).1)
      = fun u : Real => Real.log c.1 + m * u := by
    funext u
    change Real.log (c.1 * (Real.exp u) ^ m) = Real.log c.1 + m * u
    rw [Real.log_mul c.property.ne' (Real.rpow_pos_of_pos (Real.exp_pos u) m).ne',
      Real.log_rpow (Real.exp_pos u), Real.log_exp]
  rw [hfun]
  -- derivative of a constant plus m * u is m
  have h : HasDerivAt (fun u : Real => Real.log c.1 + m * u) m (Real.log x.1) := by
    simpa using ((hasDerivAt_id (Real.log x.1)).const_mul m).const_add (Real.log c.1)
  exact h.deriv

/-- Multiplicative form: `D_BG[c * x ^ m] = e ^ m`, independent of c and x (c > 0, x > 0). In the limit
expression of [BH2016, Sect. 5.1] the coefficient also cancels, since
`c * (h x) ^ m / (c * x ^ m) = h ^ m`. -/
theorem bgDerivMul_scaledPowFlow (c : PosReal) (m : Real) (x : PosReal) :
    bgDerivMul (scaledPowFlow c m) x = Real.exp m := by
  unfold bgDerivMul
  rw [bgDeriv_scaledPowFlow]

end GCC
