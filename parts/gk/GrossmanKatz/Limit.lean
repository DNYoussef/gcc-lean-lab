import GrossmanKatz.Geometric
import GrossmanKatz.Scales

/-!
# The limit in *Non-Newtonian Calculus* §10.7, p. 83

Note: the section and page numbers, and the description of the printed text, come from this
library's source map; the book was not opened and they were not checked against it. The
signed-power implementation in `GrossmanKatz.Scales` uses `-((-x)^(n+1))` for negative `x`
instead of the identity; at `n = 0` the two coincide.

The printed generator is the identity on the negative half-line and a
positive integer power on the nonnegative half-line. Its negative branch
differs from the signed powers in *Averages*. We index the sequence by
`n = 0,1,...`, using exponent `n+1`. On positive data its averages converge
to the geometric average. Constant functions already disprove the analogous
claims for derivatives and integrals.

The underlying limit holds for real mean orders approaching zero from either
side, and for any positive continuous density.

## What this file proves

The average and integral limit theorems below use a < b and a positive f whose values are
continuous on [a, b].

* `tendsto_weighted_power_zero`, `tendsto_power_zero`: let u be a positive continuous weight
  and let M(q) = (average of f^q)^(1/q), the power mean of order q. Then M(q) tends to
  exp(average of log f) as q tends to 0 through nonzero reals, from either side. With the weight
  1 the limit is the geometric average.
* `beta n` is the generator that is the identity on negative numbers and `x |-> x^(n+1)` on
  nonnegative ones. `beta_average` computes its average as the power mean of order 1/(n+1), and
  `tendsto_beta_average` shows that these averages tend to the geometric average as n tends to
  infinity. `tendsto_signed_power_average` says the same for the signed-power generators of
  *Averages*, because on positive data the two conventions agree.
* The analogous statements for the other two operators fail. For a positive constant the beta
  derivative is 0 for every n while the geometric derivative is 1 (`constant_derivatives`,
  `not_tendsto_beta_derivative`). The beta integral of the constant 1 over [0, 2] is 2^(n+1),
  which tends to infinity, while the geometric integral is 1 (`not_tendsto_beta_integral`).
* Stronger forms: the integral is (b-a)^(n+1) times the average (`beta_integral_factor`), so it
  converges to the geometric integral exactly when b - a = 1 (`tendsto_beta_integral_iff`).
  The beta derivative tends to 0 at every point where a positive f is differentiable
  (`tendsto_beta_derivative_zero`), so it never tends to the geometric derivative, which is
  exp(f'/f) and hence positive.

## Idea of the argument

Put G(q) = the integral of u(t) f(t)^q over [a, b], divided by the integral of u (the u-average
of f^q), which is the u-average of exp(q * log f). Then G(0) = 1, and for nonzero q near 0 we
have G(q) > 0 by continuity, so M(q) = G(q)^(1/q) = exp((log G(q) - log G(0))/q), the exponential
of the slope of log G between 0 and q. The slope tends to the derivative of log G at 0,
which is G'(0)/G(0) = average of log f. The one analytic step is that G is differentiable at 0
with derivative the average of log f, that is, differentiation under the integral sign.
`exp_quotient_error` gives it directly: on a compact interval, the quotient (exp(g q) - 1)/q
differs from g by at most M^2 |q| uniformly in t (here g = log f and M bounds |g| on [a, b]),
so the integrals differ by at most a constant times |q|. The sequence statement follows by
taking q = 1/(n+1). The two counterexamples are direct computations with the constant function.

## How the route compares with the literature

Statement. That the power mean of order p tends to the (weighted) geometric mean as p tends
to 0 is standard; [WikiGeneralizedMean2026] states it for finite weighted samples. We did not
find the version with an integral and a continuous positive weight stated in the sources
consulted (the generalized-mean source gives the finite weighted limit, and we did not identify a source for
the continuous weighted version; in the integral setting, normalise `u(t) dt` to total mass one
and put `X = log f`, so `G(q)` is the average of `exp(q X)` and the derivative of `log G` at 0 is
the average of `X`). The description of
the printed generator and of the book's counterclaims in Sect. 10.7 (p. 83) of
[GrossmanKatz1972] rests on this library's own source map, which cites that section: we did not
open the book, and neither page of the authors' web site that we opened (the home page and
Appendix 1) mentions Sect. 10.7 or this generator. So we could not check the book's wording
against these statements. The signed-power convention is the one implemented in
`GrossmanKatz.Scales`, which attributes it to *Averages*; the evidence for
[GrossmanGrossmanKatz1983] available here is a catalogue entry.

Route. [WikiGeneralizedMean2026] proves the discrete limit by normalising the weights, writing
the mean as exp of (log of the weighted sum of x^p) / p and applying l'Hopital's rule at p = 0.
Both proofs use the exponential of a logarithmic quotient. Here G(0) = 1, so log G(q) / q is the
difference quotient of log G at 0, and the Lean proof computes that derivative directly
instead of invoking l'Hopital's rule: a variant of the published proof. For the integral version
the derivative of G at 0 is differentiation under the integral sign. The fixed-limits proof
recorded for [WikiLeibniz2026], section 5.1, assumes continuity of the integrand and of its
parameter derivative on a compact rectangle and uses uniform continuity and Fubini's theorem.
For our integrand `u(t) exp(q g(t))`, continuity of `u` and `g` gives both continuities. The Lean
proof instead uses the explicit exponential remainder to bound the integrated error directly,
so it is a variant. The two counterexamples and the factorisation
`beta_integral_factor` follow from the definitions by elementary computations.

## References

* [GrossmanKatz1972] M. Grossman and R. Katz, "Non-Newtonian Calculus", Lee Press, Pigeon Cove,
  Massachusetts, 1972 (original publication year), isbn:0912938013 (the authors' web site was
  read; the book was not opened for this file, the section and page attribution comes from the
  library's source map, and the edition behind it was not verified).
* [GrossmanGrossmanKatz1983] J. Grossman, M. Grossman and R. Katz, "Averages: A New Approach",
  Archimedes Foundation, 1983 (catalogue entry only).
* [WikiGeneralizedMean2026] Wikipedia contributors, "Generalized mean", Wikipedia, 2026.
* [WikiLeibniz2026] Wikipedia contributors, "Leibniz integral rule", Wikipedia, 2026.
-/
noncomputable section
open MeasureTheory Set Filter Topology

namespace GK.Limit

variable {a b : ℝ} {g : ℝ → ℝ} {f : ℝ → Pos}

/-- A uniform first-order remainder bound for the exponential quotient. If `|x| <= M`, `q != 0`
and `M |q| <= 1`, then `(exp(x q) - 1)/q` is within `M^2 |q|` of `x`. It is the first-order
Taylor estimate `|exp y - 1 - y| <= y^2` for `|y| <= 1`, with `y = x q`, divided by `|q|`. The
bound is uniform in `x` for `|x| <= M`; after substituting `x = g(t)` it gives one error
bound for the whole interval. -/
theorem exp_quotient_error {q x M : ℝ} (hq : q ≠ 0) (hx : |x| ≤ M)
    (hsmall : M * |q| ≤ 1) :
    |(Real.exp (x * q) - 1) / q - x| ≤ M ^ 2 * |q| := by
  -- |x q| = |x| |q| <= M |q|, so y = x q is small enough (|y| <= 1) for the Taylor estimate
  have h : |x * q| ≤ M * |q| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  -- combine into one fraction (exp(xq) - 1 - xq)/q and multiply through by |q| > 0
  rw [div_sub' hq, mul_comm q x, abs_div, div_le_iff₀ (abs_pos.mpr hq)]
  -- Taylor bound |exp y - 1 - y| <= y^2, then y^2 = |y|^2 <= (M|q|)^2 (monotone on nonnegatives)
  -- and (M|q|)^2 = M^2 |q| * |q|
  calc
    _ ≤ (x * q) ^ 2 := Real.abs_exp_sub_one_sub_id_le (h.trans hsmall)
    _ = |x * q| ^ 2 := (sq_abs _).symm
    _ ≤ (M * |q|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h _
    _ = _ := by ring

/-- Differentiation under a compact interval integral at power order zero. For a weight `u`,
`a < b` and `g` continuous on `[a, b]`, the function `q |-> integral of u(t) exp(g(t) q)` over
`[a, b]` has derivative at `q = 0` equal to the weighted integral of `g`. This is the
derivative of the unnormalized moment; for `g = log f`, dividing by the mass gives `G'(0)` of the
file header.
The proof uses the uniform remainder estimate above, not a pointwise
interchange of limit and integral. -/
theorem hasDerivAt_moment_zero (u : Weight) (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) :
    HasDerivAt (fun q : ℝ => u.integral (fun t => Real.exp (g t * q)) a b)
      (u.integral g a b) 0 := by
  -- a continuous function on a compact interval is bounded: |g| <= M and the weight u <= K
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (u.cont.continuousOn : ContinuousOn u.w (Icc a b))
  -- |q| -> 0 as q -> 0 (q != 0); hence M|q| < 1 eventually, and the error bound
  -- K M^2 |q| |b - a| tends to 0
  have ht : Tendsto (fun q : ℝ => |q|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ))
      (s := ({0} : Set ℝ)ᶜ))).abs
  have hsmall : ∀ᶠ q : ℝ in 𝓝[≠] (0 : ℝ), M * |q| < 1 := by
    apply (ht.const_mul M).eventually_lt_const
    simp
  have hlim : Tendsto (fun q : ℝ => K * (M ^ 2 * |q|) * |b - a|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (((ht.const_mul (M ^ 2)).const_mul K).mul_const |b-a|)
  -- derivative = limit of slopes; show the norm of (slope - target) is squeezed between 0 and
  -- K M^2 |q| |b - a|
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlim
  filter_upwards [hsmall, self_mem_nhdsWithin] with q hq hne
  -- fix a small q != 0. Slope at 0 minus the target is the integral over [a, b] of
  -- u(t) ((exp(g(t) q) - 1)/q - g(t)): subtract the three integrals under one integral sign
  have hq0 : q ≠ 0 := hne
  have hu : ContinuousOn u.w (Icc a b) := u.cont.continuousOn
  have hc : ContinuousOn (fun t => u t * Real.exp (g t * q)) (Icc a b) :=
    hu.mul (hg.mul continuousOn_const).rexp
  rw [slope_def_field, sub_zero]
  simp only [Weight.integral, mul_zero, Real.exp_zero, mul_one]
  rw [← intervalIntegral.integral_sub (hc.intervalIntegrable_of_Icc hab.le)
      (hu.intervalIntegrable_of_Icc hab.le), ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub (g := fun t => u t * g t)
      (((hc.sub hu).div_const q).intervalIntegrable_of_Icc hab.le)
      ((hu.mul hg).intervalIntegrable_of_Icc hab.le)]
  -- the absolute value of an integral over [a, b] is at most (length) * (uniform bound on the
  -- absolute value of the integrand); pointwise the integrand is at most |u(t)| * M^2 |q| by
  -- `exp_quotient_error` with x = g(t), and |u(t)| <= K, so K M^2 |q| is a bound independent of t
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le hab.le] at hx
  have h := Ioc_subset_Icc_self hx
  have hx' := hM x h
  rw [Real.norm_eq_abs] at hx'
  rw [show (u x * Real.exp (g x * q) - u x) / q - u x * g x =
      u x * ((Real.exp (g x * q) - 1) / q - g x) by ring, norm_mul]
  exact mul_le_mul (hK x h) (by rw [Real.norm_eq_abs]; exact exp_quotient_error hq0 hx' hq.le)
    (norm_nonneg _) ((norm_nonneg _).trans (hK x h))

/-- Normalized positive power means tend to the exponential of the
average log, also with a nonconstant positive weight. Here `u` is a weight, `a < b` and the
values of `f` are continuous on `[a, b]`; the limit is as `q -> 0` through nonzero reals, from
either side. -/
theorem tendsto_weighted_power_zero (u : Weight) (hab : a < b)
    (hf : ContinuousOn (fun t => (f t).val) (Icc a b)) :
    Tendsto (fun q : ℝ => (u.average (fun t => (f t).val ^ q) a b) ^ q⁻¹)
      (𝓝[≠] 0) (𝓝 (Real.exp (u.average (fun t => Real.log (f t).val) a b))) := by
  let G (q : ℝ) := u.average (fun t => (f t).val ^ q) a b
  -- the mass of [a, b] is positive (positive continuous integrand), so averaging is legitimate
  have hm : 0 < u.mass a b :=
    intervalIntegral.integral_pos hab u.cont.continuousOn (fun t _ => (u.pos t).le)
      ⟨a, left_mem_Icc.mpr hab.le, u.pos a⟩
  -- G(0) is the average of the constant function 1, which is 1
  have h0 : G 0 = 1 := by
    simp only [G, Weight.average, Weight.integral, Real.rpow_zero, mul_one]
    exact div_self hm.ne'
  -- f^q = exp(q log f), so G is the moment function of the previous theorem divided by the mass;
  -- its derivative at 0 is the average of log f
  have hd : HasDerivAt G (u.average (fun t => Real.log (f t).val) a b) 0 := by
    have hlog := hf.log (fun t _ => (f t).property.ne')
    have h := (hasDerivAt_moment_zero u hab hlog).div_const (u.mass a b)
    simpa only [G, Weight.average, Real.rpow_def_of_pos (f _).property] using h
  -- chain rule for log at G(0) = 1 > 0 gives the derivative of log G at 0; since log G(0) = 0,
  -- the slope of log G is log G(q)/q, which therefore tends to the average of log f
  have hs := hasDerivAt_iff_tendsto_slope.mp (hd.log (by simp [h0]))
  rw [h0, div_one] at hs
  -- exp is continuous, so exp(log G(q)/q) tends to exp of the same limit
  have he := Real.continuous_exp.continuousAt.tendsto.comp hs
  -- G is continuous at 0 (it is differentiable there) and G(0) = 1, so G(q) > 0 for q near 0
  have hp : ∀ᶠ q in 𝓝[≠] (0 : ℝ), 0 < G q :=
    (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by simp [h0] : 0 < G 0))
  -- for such q, exp(log G(q)/q) = G(q)^(1/q) by the definition of the real power
  refine he.congr' ?_
  filter_upwards [hp] with q hq
  change Real.exp (slope (fun t => Real.log (G t)) 0 q) = G q ^ q⁻¹
  rw [slope_def_field, h0, Real.log_one, sub_zero, sub_zero, div_eq_mul_inv,
    Real.rpow_def_of_pos hq]

/-- The unweighted case: for `a < b` and a positive `f` whose values are continuous on `[a, b]`,
`((integral of f^q over [a, b]) / (b - a))^(1/q)` tends to the geometric average of `f` as
`q -> 0` through nonzero reals. It is `tendsto_weighted_power_zero` with the weight 1, rewritten
with the formula `geometric_average` for the geometric average. -/
theorem tendsto_power_zero (hab : a < b)
    (hf : ContinuousOn (fun t => (f t).val) (Icc a b)) :
    Tendsto (fun q : ℝ => ((∫ t in a..b, (f t).val ^ q) / (b - a)) ^ q⁻¹)
      (𝓝[≠] 0) (𝓝 (average classical geometric f a b).val) := by
  simpa [Weight.average, Weight.integral, Weight.mass, Weight.unit, smul_eq_mul,
    geometric_average] using tendsto_weighted_power_zero Weight.unit hab hf

/-- Identity for negative inputs and the p-th power otherwise. For `p != 0` its inverse is
`halfPower (1/p)` (see `halfPower_inverse`). For `p != 0` the signed power `signedPow p` is odd:
it sends a negative `x` to `-((-x)^p)`, which can differ from `halfPower p x = x`. -/
def halfPower (p x : ℝ) : ℝ := if x < 0 then x else x ^ p

/-- On nonnegative numbers `halfPower p` is the real power `x^p`. -/
theorem halfPower_nonneg {x : ℝ} (hx : 0 ≤ x) (p : ℝ) : halfPower p x = x ^ p :=
  if_neg (not_lt.mpr hx)

/-- For `p != 0`, `halfPower (1/p)` undoes `halfPower p`. A negative input is left alone by both
maps. A nonnegative input is raised to `p` (staying nonnegative) and then to `1/p`. For `x > 0`
the exponents multiply to `p * (1/p) = 1`; for `x = 0`, Lean gives `0^r = 0` for every nonzero
real exponent `r`, and both exponents are nonzero. -/
theorem halfPower_inverse {p : ℝ} (hp : p ≠ 0) :
    Function.LeftInverse (halfPower p⁻¹) (halfPower p) := by
  intro x
  rcases lt_or_ge x 0 with hx | hx
  · simp [halfPower, hx]
  · rw [halfPower_nonneg hx, halfPower_nonneg (Real.rpow_nonneg hx p),
      Real.rpow_rpow_inv hx hp]

/-- Generator β of §10.7 with integer exponent `n+1`. -/
def beta (n : ℕ) : Scale ℝ where
  toFun := halfPower ((n : ℝ) + 1)
  invFun := halfPower ((n : ℝ) + 1)⁻¹
  -- the decoding map is `halfPower` with the reciprocal exponent; `n+1` is positive, hence
  -- nonzero, so `halfPower_inverse` gives the first inverse law directly
  left_inv := halfPower_inverse (by positivity)
  -- the second law is the same lemma with exponent `1/(n+1)`, after rewriting its reciprocal
  -- `1/(1/(n+1))` back to `n+1`
  right_inv := by
    simpa only [inv_inv] using halfPower_inverse
      (show ((n : ℝ) + 1)⁻¹ ≠ 0 by positivity)

/-- On nonnegative numbers `beta n x` is the natural-number power `x^(n+1)`. -/
theorem beta_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    beta n x = x ^ (n + 1) := by
  rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
  exact halfPower_nonneg hx _

/-- On negative numbers `beta n` is the identity. -/
theorem beta_neg (n : ℕ) {x : ℝ} (hx : x < 0) : beta n x = x :=
  if_pos hx

/-- On nonnegative numbers the decoding map `(beta n).symm` is the real power `x^(1/(n+1))`. -/
theorem beta_symm_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (beta n).symm x = x ^ ((n : ℝ) + 1)⁻¹ := halfPower_nonneg hx _

/-- The average under `beta n` of a positive function is the power mean of order `1/(n+1)`:
the ordinary average of `f^(1/(n+1))`, raised to the power `n+1`. The Lean identity assumes
`a < b` and positive values of `f`; it needs neither continuity nor integrability, since both
sides use the same Lean interval integral, which is assigned the value zero when the decoded
integrand is not interval integrable. -/
theorem beta_average (n : ℕ) (hab : a < b) (f : ℝ → Pos) :
    average classical (beta n) (fun t => (f t).val) a b =
      ((∫ t in a..b, (f t).val ^ ((n : ℝ) + 1)⁻¹) / (b - a)) ^ ((n : ℝ) + 1) := by
  -- decoding positive data through `beta n` is taking the (1/(n+1))-th power pointwise;
  -- the average of a nonnegative function is nonnegative, so the final `beta n` is the power
  have hc : coord classical (beta n) (fun t => (f t).val) =
      fun t => (f t).val ^ ((n : ℝ) + 1)⁻¹ := by
    funext t
    exact beta_symm_nonneg n (f t).property.le
  rw [average, classical_symm, classical_symm, hc]
  exact halfPower_nonneg (div_nonneg (intervalIntegral.integral_nonneg hab.le
    (fun t _ => Real.rpow_nonneg (f t).property.le _)) (sub_nonneg.mpr hab.le)) _

/-- The integer-indexed sequence attributed by the library's source map to section 10.7 (`n`
starting at zero, exponent `n+1`), read as a limit in the ordinary real numbers. For `a < b` and
a positive `f` whose values are continuous on `[a, b]`, the averages under `beta n` tend, as
`n -> infinity`, to the value of the geometric average of `f`. -/
theorem tendsto_beta_average (hab : a < b)
    (hf : ContinuousOn (fun t => (f t).val) (Icc a b)) :
    Tendsto (fun n => average classical (beta n) (fun t => (f t).val) a b)
      atTop (𝓝 (average classical geometric f a b).val) := by
  -- n + 1 -> infinity, so q = 1/(n+1) tends to 0 from the positive side; the power mean of order
  -- q = 1/(n+1) is exactly `beta_average`, and `tendsto_power_zero` gives its limit
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := (tendsto_power_zero hab hf).comp
    ((tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsGT_le_nhdsNE 0)).comp hnat)
  simpa only [Function.comp_def, inv_inv, beta_average _ hab] using h

/-- The signed-power implementation in `GrossmanKatz.Scales` agrees on these positive data. For `a < b` and a
positive `f` whose values are continuous on `[a, b]`, the averages under the generator
`power (n+1)` tend to the geometric average; they equal the averages under `beta n` at every
index. -/
theorem tendsto_signed_power_average (hab : a < b)
    (hf : ContinuousOn (fun t => (f t).val) (Icc a b)) :
    Tendsto (fun n : ℕ => average classical (power ((n : ℝ) + 1) (by positivity))
        (fun t => (f t).val) a b)
      atTop (𝓝 (average classical geometric f a b).val) := by
  -- the two sequences agree term by term: both generators take the same (1/(n+1))-th power of
  -- the positive inputs, and then the (n+1)-th power of the nonnegative average
  refine (tendsto_beta_average hab hf).congr ?_
  intro n
  have hc : coord classical (power ((n : ℝ) + 1) (by positivity)) (fun t => (f t).val) =
      fun t => (f t).val ^ ((n : ℝ) + 1)⁻¹ := by
    funext t
    exact signedPow_of_nonneg _ (f t).property.le
  rw [beta_average n hab, average, classical_symm, classical_symm, hc]
  exact (signedPow_of_nonneg _ (div_nonneg (intervalIntegral.integral_nonneg hab.le
    (fun t _ => Real.rpow_nonneg (f t).property.le _)) (sub_nonneg.mpr hab.le))).symm

/-- For every positive constant the β derivative is always zero, whereas
the geometric derivative is one. -/
theorem constant_derivatives (n : ℕ) (c : Pos) (x : ℝ) :
    D classical (beta n) (fun _ => c.val) x = 0 ∧
      (D classical geometric (fun _ => c) x).val = 1 := by
  rw [(hasD_const _ _ _ _).D_eq, (hasD_const _ _ _ _).D_eq,
    beta_nonneg n le_rfl, geometric_apply, Real.exp_zero, zero_pow (Nat.succ_ne_zero n)]
  exact ⟨rfl, rfl⟩

/-- The beta derivatives of a positive constant do not converge to the geometric derivative: they
are all 0 and the geometric derivative is 1 (`constant_derivatives`). -/
theorem not_tendsto_beta_derivative (c : Pos) (x : ℝ) :
    ¬ Tendsto (fun n => D classical (beta n) (fun _ => c.val) x)
      atTop (𝓝 (D classical geometric (fun _ => c) x).val) := by
  intro h
  have hz : Tendsto (fun n => D classical (beta n) (fun _ => c.val) x)
      atTop (𝓝 0) := tendsto_const_nhds.congr (fun n => (constant_derivatives n c x).1.symm)
  exact zero_ne_one ((tendsto_nhds_unique hz h).trans (constant_derivatives 0 c x).2)

/-- The integral of the constant one is `(b-a)^(n+1)` under β. -/
theorem beta_integral_one (n : ℕ) (hab : a ≤ b) :
    integral classical (beta n) (fun _ => 1) a b = (b-a) ^ (n+1) := by
  -- for `a <= b`: the constant 1 decodes to 1, its ordinary integral is the length `b-a >= 0`,
  -- and `beta n` raises that to the power `n+1`
  rw [integral_const, mul, extent, Equiv.symm_apply_apply, classical_symm, classical_symm,
    beta_symm_nonneg n zero_le_one, Real.one_rpow, mul_one, beta_nonneg n (sub_nonneg.mpr hab)]

/-- When the interval is longer than 1, `(b-a)^(n+1)` tends to infinity, so the beta integrals
of the constant one diverge to infinity. -/
theorem tendsto_beta_integral_atTop (hab : 1 < b - a) :
    Tendsto (fun n => integral classical (beta n) (fun _ => 1) a b) atTop atTop := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt hab).comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, beta_integral_one _ (show a ≤ b by linarith)] using h

/-- The beta integrals of the constant one over `[0, 2]` do not converge to the geometric
integral of the constant one (which is 1): they tend to infinity. -/
theorem not_tendsto_beta_integral :
    ¬ Tendsto (fun n => integral classical (beta n) (fun _ => 1) 0 2) atTop
      (𝓝 (integral classical geometric (fun _ => ⟨1, one_pos⟩) 0 2).val) :=
  not_tendsto_nhds_of_tendsto_atTop (tendsto_beta_integral_atTop (by norm_num)) _

/-! ### Stronger consequences of the same formulas -/

/-- The unnormalized integral picks up a factor depending only on the
ordinary interval length. For `a < b` and any positive `f`, the integral under `beta n` equals
`(b-a)^(n+1)` times the average under `beta n`. The identity needs no continuity or
integrability, since both sides use the same Lean interval integral (zero when the decoded
integrand is not integrable). It holds because
`beta n` is a power on nonnegative numbers and `(b-a)^(n+1) (I/(b-a))^(n+1) = I^(n+1)`. -/
theorem beta_integral_factor (n : ℕ) (hab : a < b) (f : ℝ → Pos) :
    integral classical (beta n) (fun t => (f t).val) a b =
      (b - a) ^ (n+1) * average classical (beta n) (fun t => (f t).val) a b := by
  -- let I be the ordinary integral of the decoded function; it is nonnegative because the
  -- decoded values (1/(n+1))-th powers of positive numbers are nonnegative
  let I := ∫ t in a..b, coord classical (beta n) (fun t => (f t).val) t
  have hi : 0 ≤ I := by
    apply intervalIntegral.integral_nonneg hab.le
    intro t _
    change 0 ≤ (beta n).symm (f t).val
    rw [beta_symm_nonneg n (f t).property.le]
    exact Real.rpow_nonneg (f t).property.le _
  -- the integral is beta n I = I^(n+1) and the average is beta n (I/(b-a)) = (I/(b-a))^(n+1);
  -- pull out the length with (c d)^m = c^m d^m and cancel (b-a) (b-a)^(-1) = 1
  have h := sub_pos.mpr hab
  change beta n I = (b-a) ^ (n+1) * beta n (I / (b-a))
  rw [beta_nonneg n hi, beta_nonneg n (div_nonneg hi h.le), ← mul_pow, mul_div_cancel₀ _ h.ne']

/-- The length-one case is exceptional. For every other nondegenerate
interval of this kind the integral converges to zero or diverges to positive infinity. The
statement proved is that, for `a < b` and a positive `f` with continuous values on `[a, b]`, the beta
integrals converge to the geometric integral exactly when `b - a = 1`. The proof also shows
that they tend to zero for shorter intervals and to positive infinity for longer ones. -/
theorem tendsto_beta_integral_iff (hab : a < b)
    (hf : ContinuousOn (fun t => (f t).val) (Icc a b)) :
    Tendsto (fun n => integral classical (beta n) (fun t => (f t).val) a b)
      atTop (𝓝 (integral classical geometric f a b).val) ↔ b - a = 1 := by
  -- by the factorisation, the integral is (b-a)^(n+1) times the average, and the average tends
  -- to the positive number (geometric average); so only the factor (b-a)^(n+1) matters
  simp only [beta_integral_factor _ hab]
  have hm := tendsto_beta_average hab hf
  -- (=>) if b-a < 1 the product tends to 0 times a positive number = 0, but the geometric integral
  -- is positive: contradiction; if b-a > 1 the product tends to infinity, so cannot converge to a
  -- real number: contradiction. So b-a = 1
  constructor
  · intro ht
    rcases lt_trichotomy (b-a) 1 with h | h | h
    · have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hab.le) h).comp
        (tendsto_add_atTop_nat 1)
      have hu := hz.mul hm
      rw [zero_mul] at hu
      exact ((integral classical geometric f a b).property.ne (tendsto_nhds_unique hu ht)).elim
    · exact h
    · have hw := (tendsto_pow_atTop_atTop_of_one_lt h).comp (tendsto_add_atTop_nat 1)
      have hu := hw.atTop_mul_pos (average classical geometric f a b).property hm
      exact (not_tendsto_nhds_of_tendsto_atTop hu _ ht).elim
  -- (<=) for length 1 the factor is 1 and the integral equals the average, whose limit is the
  -- geometric average, which equals the geometric integral when b - a = 1
  · intro h
    simpa only [h, one_pow, one_mul, geometric_integral, geometric_average, div_one] using hm

/-- The beta derivative of a positive function with ordinary derivative `d` at `x` is
`beta n` applied to the derivative `d (1/(n+1)) f(x)^(1/(n+1)-1)` of the decoded function
`f^(1/(n+1))`, by the chain (power) rule. -/
theorem beta_derivative (n : ℕ) {x d : ℝ} (hf : HasDerivAt (fun t => (f t).val) d x) :
    D classical (beta n) (fun t => (f t).val) x =
      beta n (d * ((n : ℝ) + 1)⁻¹ * (f x).val ^ (((n : ℝ) + 1)⁻¹ - 1)) := by
  have hc : coord classical (beta n) (fun t => (f t).val) =
      fun t => (f t).val ^ ((n : ℝ) + 1)⁻¹ := by
    funext t
    exact beta_symm_nonneg n (f t).property.le
  -- derivative of a real power with positive base: (f^r)' = r f^(r-1) f'
  rw [D, hc, classical_symm, (hf.rpow_const (Or.inl (f x).property.ne')).deriv]

/-- The β derivatives approach zero at every ordinary differentiability
point of a positive function, independently of the sign of its slope. The geometric derivative
there is exp(f'/f) > 0, so the beta derivatives never tend to it. -/
theorem tendsto_beta_derivative_zero {x : ℝ}
    (hf : DifferentiableAt ℝ (fun t => (f t).val) x) :
    Tendsto (fun n => D classical (beta n) (fun t => (f t).val) x) atTop (𝓝 0) := by
  -- by `beta_derivative` the n-th derivative is beta n (g n) with g n = d/(n+1) * f(x)^(1/(n+1)-1);
  -- g n -> d * 0 * f(x)^(-1) = 0, since 1/(n+1) -> 0 and the power is continuous in the exponent
  let d := deriv (fun t => (f t).val) x
  let g (n : ℕ) := d * ((n : ℝ) + 1)⁻¹ * (f x).val ^ (((n : ℝ) + 1)⁻¹ - 1)
  have hq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hr := (Real.continuous_const_rpow (f x).property.ne').continuousAt.tendsto.comp
    (hq.sub_const (1 : ℝ))
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, Function.comp_def, g] using (hq.const_mul d).mul hr
  -- squeeze: eventually g n < 1; for negative y `beta n` fixes y, and for 0 <= y < 1 the power
  -- y^(n+1) is at most y, so |beta n (g n)| <= |g n| eventually
  simp only [beta_derivative _ hf.hasDerivAt]
  change Tendsto (fun n => beta n (g n)) atTop (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    (tendsto_zero_iff_norm_tendsto_zero.mp hg)
  filter_upwards [hg.eventually_lt_const zero_lt_one] with n hn
  rcases lt_or_ge (g n) 0 with h | h
  · rw [beta_neg n h]
  · rw [beta_nonneg n h, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg h _), abs_of_nonneg h]
    exact pow_le_of_le_one h hn.le (Nat.succ_ne_zero n)

end GK.Limit
