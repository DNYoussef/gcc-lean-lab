import GrossmanKatz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A metric from a bounded bigeometric derivative

This file proves the metric axioms, explicit ball-mass bounds and nonconvergence
of a sequence of integrals. The final theorem rules out almost sure convergence
of scores under conditions on the gaps and their marginal integrals.
For independent uniform points, `GapVolume.iid_score` in
GKResearchLab/UniformScore.lean proves this conclusion for the sorted gaps.
In GKResearchLab/TreeCost.lean, `GapVolume.minLength_eq` identifies the score
with the normalized minimum cost of connecting the sample, and
`GapVolume.iid_minLength` rules out an almost sure limit for that cost.

## What is proved, in plain words

Take the profile `phi t = sqrt t * (1 + cos (freq * log t) / 2)` with `freq = pi / log (2^16)`.
It is the square root, modulated by a slow wave that is periodic in `log t`.
Four things are proved about it.

1. At every `t > 0` the bigeometric derivative of `phi` exists. Its logarithm is the slope of
   `log phi` against `log t`, called the elasticity, and lies in `[0,1]` (`elasticity`).
2. For a positive-valued function on the positive reals, an everywhere-defined elasticity in
   `[0,1]` makes `f` nondecreasing and `f t / t` nonincreasing (`ratio_bounds`). For `phi`, the
   ratio bound gives subadditivity (`phi_subadd`; zero arguments are handled by `phi 0 = 0`).
   Monotonicity and subadditivity give the triangle inequality for `rho x y = phi |x - y|`; symmetry
   and positivity off the diagonal complete the metric axioms (`rho_triangle`, `rho_comm`,
   `rho_eq_zero`, `rho_nonneg`).
3. For `x` in `[0,1]` and `0 < r <= 1`, the ball of radius `r` about `x` in the metric `rho`,
   restricted to `[0,1]`, has Lebesgue mass between `r^2/4` and `8 r^2` (`regular`). These are
   Ahlfors 2-regularity bounds, with constants 1/4 and 8.
4. For `n >= 1`, a gap of ordinary length `t` contributes `sqrt n * phi t`. The score sums these
   contributions over the `n-1` internal gaps and divides by `n`. At `n = B^j` with `B = 2^16`,
   write `x = n * t` for `t > 0`. The cosine term is `(-1)^j * cos (freq * log x)`.
   Parity preserves or reverses the residual cosine, which can have either sign.
   For `n >= 100` the expected score is at least 3/4 for even `j` and at most 1/2 for odd `j`
   (`expected_high`, `expected_low`). The expected scores have no limit (`expected_no_limit`).
   Under the stated integrability, marginal-mean and gap hypotheses, the scores cannot converge
   almost surely (`no_ae_limit`).

The quantifiers in `no_ae_limit` rule out any proposed almost sure limit. They
leave open the size of the event on which the sequence converges. The Ahlfors
conclusion in `regular` consists of two explicit inequalities for ball mass.

## The argument

The elasticity bound is turned into inequalities by the mean value theorem in logarithmic
coordinates (`GK.mean_value` for the pair `geometric`, `geometric`). For `u = freq * s / 2` and
`v = s / 4`, the double-angle identities reduce the cosine comparison
`1 - cos(freq s) <= cosh(s/2) - 1` to `sin(u)^2 <= u^2 <= v^2 <= sinh(v)^2` (using `0 <= freq <= 1/2`).
The resulting envelope gives `low_gap` and, together with a polynomial lower bound on `sqrt`,
gives `high_gap`. The polynomial bounds are integrated exactly against the weight `n s^(n-1)` of a
complemented uniform spacing (`gap_quadratic`). The scores are bounded almost surely in absolute
value by 3/2, an integrable constant on a probability space. Dominated convergence would therefore
turn almost sure convergence of the scores into convergence of their integrals, contradicting
`expected_no_limit`.

## How this compares with the published material

- For a positive function differentiable at x > 0, the bigeometric derivative
  is `exp(x f'(x) / f(x))`. [GrossmanKatz1972, Section 4.3, pp. 26-27]
  gives the formula and calls its exponent the elasticity. See also
  [BoruahHazarika2016a, Section 5.2, (5.3)].
- Statement. For a function from the nonnegative reals to the nonnegative reals that vanishes
  exactly at 0, [Pongsriiam2014] states metric preservation under increasing and subadditive
  (Lemma 7) and under concave (Lemma 6(ii)); the proofs there are cited to other works. Lemma 11
  shows that concavity makes `f(x)/x` decreasing for `x > 0`, the same ratio property used here.
  By a hand computation (not formalized), with `w = freq` the second derivative of `phi` at
  `t > 0` is `t^(-3/2) * (-1/4 - (1/8 + w^2/2) * cos(w * log t))`; since `w <= 1/2` the cosine
  coefficient has size at most 1/4, so `phi` is concave on `(0, infinity)`; continuity at zero
  extends this to `[0, infinity)`, where Lemma 6(ii) applies. For elasticity `e` at
  `t > 0`, the logarithmic derivatives of `phi` and `phi t / t` are `e / t` and
  `(e - 1) / t`. This explains the two signs in the ratio argument. The proof of
  `phi_subadd` handles zero arguments separately and uses the ratio bound for positive ones.
  This file obtains the ratio bound from elasticity and the mean value theorem. Lemma 11 obtains
  it from concavity, by writing the smaller argument `a` as `(a/b) * b + (1 - a/b) * 0` for
  `0 < a < b`. The comparison with Lemmas 6(ii) and 7 is at the level of their statements.
- [Schweinhart2020, Definition 1] gives the two-sided ball condition for
  Ahlfors regularity. For independent samples from the same d-regular
  measure and 0 < alpha < d, Theorem 3 bounds the sum of minimum spanning
  tree edge lengths raised to alpha above and below by positive constants
  times n^((d-alpha)/d) with high probability. Counterexample 4 gives a
  measure supported in [0,1] with d = log(2)/log(3) for which the sum
  divided by that power of n fails to converge in probability to a constant.

  Appendix A starts with the usual Cantor measure. If its normalized sums
  have no constant limit in probability, that measure serves directly.
  Otherwise their limit c is positive and rescaling the Cantor set by
  5/7 changes it to (5/7)^alpha c. The paper then constructs a different
  measure whose normalized sums have subsequences converging in probability
  to c and to (5/7)^alpha c.

  Here the measure remains Lebesgue measure on the interval. The metric
  produces the oscillation, with ball exponent 2 and length exponent 1.
  The integrals in `expected_no_limit` do not converge. Under the gap
  hypotheses, `no_ae_limit` rules out almost sure convergence to any
  real-valued function. The result for normalized connecting length in
  `GapVolume.iid_minLength` needs no persistent homology identification.

## References

- [BoruahHazarika2016a] Khirod Boruah, Bipan Hazarika, "Bigeometric Calculus and its applications",
  arXiv:1608.08088v2, Section 5.2, (5.3), p. 13. https://arxiv.org/pdf/1608.08088v2
- [GrossmanKatz1972] M. Grossman and R. Katz, "Non-Newtonian Calculus",
  Lee Press, 1972, ISBN 0-912938-01-3. Section 4.3, pp. 26-27 of the
  fourth printing, July 1978.
- [Pongsriiam2014] Prapanpong Pongsriiam, Imchit Termwuttipong, "On metric-preserving functions and fixed
  point theorems", arXiv:1405.7259v1, Lemmas 6(ii), 7 and 11, pp. 3-4.
  https://arxiv.org/pdf/1405.7259v1
- [Schweinhart2020] Benjamin Schweinhart, "Fractal Dimension and the Persistent Homology of Random Geometric
  Complexes", arXiv:1808.02196v6 (2020), Definition 1, p. 2, Theorem 3,
  pp. 5-6, Counterexample 4, p. 6, and Appendix A, pp. 49 and 56-58.
  https://arxiv.org/pdf/1808.02196v6
-/

noncomputable section
open Set Real Filter Topology
namespace GK.LogMetric

section Transform

/-- A bound on the logarithm of the bigeometric derivative controls both `f(x)` and `f(x)/x`.
Hypothesis: at every positive `x` the bigeometric derivative `d` of `f` exists and
`log d` (the elasticity `d log f / d log x`) lies in `[0,1]`. Conclusion: for `0 < a <= b`,
`f a <= f b` and `f b / b <= f a / a`. Why: in logarithmic coordinates the slope is in `[0,1]`,
so `log f b - log f a` lies between `0` and `log b - log a`. -/
theorem ratio_bounds (f : GK.Pos → GK.Pos)
    (hd : ∀ x, ∃ d, GK.HasD geometric geometric f d x ∧ Real.log d.val ∈ Set.Icc 0 1)
    {a b : GK.Pos} (hab : a.val ≤ b.val) :
    (f a).val ≤ (f b).val ∧ (f b).val / b.val ≤ (f a).val / a.val := by
  -- The case a = b is trivial; from now on a < b.
  rcases hab.eq_or_lt with e | h
  · have he : a = b := Subtype.ext e
    subst b
    exact ⟨le_rfl, le_rfl⟩
  have hlog := Real.log_lt_log a.property h
  -- The coordinate function t -> log f(exp t) is differentiable everywhere, since the derivative exists.
  have hdiff (x : GK.Pos) : GK.DiffAt geometric geometric f x := by
    obtain ⟨d, h', _⟩ := hd x
    exact h'.diffAt
  -- Differentiable implies continuous, which the mean value theorem needs on [log a, log b].
  have hc : GK.ContOn geometric geometric f a b := by
    intro t _
    have ht := hdiff (geometric t)
    rw [GK.DiffAt, Equiv.symm_apply_apply] at ht
    exact ht.continuousAt.continuousWithinAt
  -- Mean value theorem: some a < c < b makes the derivative of t -> log (f (exp t)) at log c equal
  -- to the secant slope between log a and log b.
  obtain ⟨c, _, _, hm⟩ := GK.mean_value (α := geometric) (β := geometric)
    (f := f) (a := a) (b := b) hlog hc (fun x _ _ => hdiff x)
  obtain ⟨d, he, hD⟩ := hd c
  -- Derivatives are unique, so the secant slope equals log d, which lies in [0,1].
  rw [← hm.unique he, GK.gradient, ← geometric_symm, Equiv.symm_apply_apply] at hD
  simp only [geometric_symm, Set.mem_Icc] at hD
  -- Clear the denominator log b - log a > 0: 0 <= log f b - log f a <= log b - log a.
  have hlo := (le_div_iff₀ (sub_pos.mpr hlog)).mp hD.1
  have hhi := (div_le_iff₀ (sub_pos.mpr hlog)).mp hD.2
  constructor
  -- The lower bound gives log f a <= log f b; log is strictly increasing on positive reals.
  · apply (Real.log_le_log_iff (f a).property (f b).property).mp
    linarith
  -- The upper bound says log f b - log b <= log f a - log a, that is, log of the ratios.
  · apply (Real.log_le_log_iff (div_pos (f b).property b.property)
      (div_pos (f a).property a.property)).mp
    rw [Real.log_div (f b).property.ne' b.property.ne',
        Real.log_div (f a).property.ne' a.property.ne']
    linarith

end Transform

/-- Base of one half-period. For `t > 0`, multiplying `t` by `B` adds `freq * log B = pi` to the
phase `freq * log t`, a half-period of the cosine. -/
def B : ℕ := 2 ^ 16

/-- The frequency of the wave in `log t`, chosen so that `freq * log B = pi`. -/
def freq : ℝ := π / Real.log (B : ℝ)

/-- `B` is at least 100, which is the size threshold used in the integral estimates. -/
theorem B_large : 100 ≤ B := by norm_num [B]

/-- The frequency is positive and at most 1/2. The bound `freq <= 1/2` is what keeps the elasticity
of `phi` in `[0,1]`. Proof: `log 2 >= 1/2`, so `log B = 16 log 2 >= 8`, and `pi <= 4`. -/
theorem freq_bounds : 0 < freq ∧ freq ≤ 1/2 := by
  -- Mathlib's bound 1 - 1/x <= log x at x = 2 gives log 2 >= 1/2.
  have ht := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  have hlog : 8 ≤ Real.log (B : ℝ) := by
    unfold B
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    norm_num at ht ⊢
    linarith
  have hpos : 0 < Real.log (B : ℝ) := by linarith
  -- freq = pi / log B is positive, and pi / log B <= 4 / 8 = 1/2.
  exact ⟨div_pos Real.pi_pos hpos, (div_le_iff₀ hpos).2 (by linarith [Real.pi_le_four])⟩

/-- The slow wave `1 + cos(freq * s) / 2` that modulates the square root. -/
def wave (s : ℝ) := 1 + Real.cos (freq * s) / 2

/-- The wave stays between 1/2 and 3/2 because the cosine stays between -1 and 1. -/
theorem wave_bounds (s : ℝ) : 1/2 ≤ wave s ∧ wave s ≤ 3/2 := by
  unfold wave
  constructor <;> linarith [Real.neg_one_le_cos (freq*s), Real.cos_le_one (freq*s)]

/-- The wave is positive, by its lower bound 1/2. -/
theorem wave_pos (s : ℝ) : 0 < wave s := lt_of_lt_of_le (by norm_num) (wave_bounds s).1

/-- The profile `phi t = sqrt t * wave (log t)`. At zero the square root forces the value to be zero. -/
def phi (t : ℝ) := Real.sqrt t * wave (Real.log t)

/-- `phi` vanishes at zero. -/
@[simp] theorem phi_zero : phi 0 = 0 := by simp [phi]

/-- Multiplying the wave bounds by the nonnegative square root squeezes `phi t` between
`sqrt t / 2` and `3 sqrt t / 2`. Lean's `Real.sqrt` is zero for `t <= 0`, so all three quantities
are zero there. -/
theorem phi_bounds (t : ℝ) : Real.sqrt t / 2 ≤ phi t ∧ phi t ≤ 3 * Real.sqrt t / 2 := by
  have h := wave_bounds (Real.log t)
  unfold phi
  -- Multiply the wave bounds 1/2 <= wave <= 3/2 by sqrt t >= 0.
  constructor
  · linarith [mul_le_mul_of_nonneg_left h.1 (Real.sqrt_nonneg t)]
  · linarith [mul_le_mul_of_nonneg_left h.2 (Real.sqrt_nonneg t)]

/-- `phi t > 0` for `t > 0`, as a product of two positive numbers. -/
theorem phi_pos {t : ℝ} (ht : 0 < t) : 0 < phi t :=
  mul_pos (Real.sqrt_pos.2 ht) (wave_pos _)

/-- `phi` restricted to positive inputs, recording that its values there are positive. This lets us
take logarithms of both the input and the output. -/
def posPhi (t : GK.Pos) : GK.Pos := ⟨phi t.val, phi_pos t.property⟩

/-- In logarithmic coordinates `phi` is `t / 2 + log (wave t)`: `log sqrt(e^t) = t / 2`, and the wave
at `log (e^t)` is the wave at `t`. -/
theorem log_profile : coord geometric geometric posPhi =
    fun t : ℝ => t / 2 + Real.log (wave t) := by
  funext t
  change Real.log (Real.sqrt (Real.exp t) * wave (Real.log (Real.exp t))) = _
  -- The log of a product is the sum of logs; log (sqrt (exp t)) = t / 2, log (exp t) = t.
  rw [Real.log_exp, ← Real.exp_half, Real.log_mul (Real.exp_pos _).ne' (wave_pos _).ne',
    Real.log_exp]

/-- Statement: at every `x > 0` the bigeometric derivative of `posPhi` exists, and its logarithm (the
elasticity) is in `[0,1]`. It equals `1/2 + wave'(t) / wave(t)` with `t = log x`, which is
`1/2` plus a term of size at most `(freq/2) / (1/2) <= 1/2`. -/
theorem elasticity (x : GK.Pos) :
    ∃ d, GK.HasD geometric geometric posPhi d x ∧ Real.log d.val ∈ Set.Icc 0 1 := by
  let t := Real.log x.val
  let z := freq * t
  -- Chain rule: the derivative of wave at t is -sin(z) * freq / 2.
  have hw : HasDerivAt wave (-(Real.sin z) * freq / 2) t := by
    simpa only [wave, z, mul_one] using
      ((((hasDerivAt_id' t).const_mul freq).cos).div_const 2).const_add 1
  have hp := wave_pos t
  let d := 1 / 2 + (-(Real.sin z) * freq / 2) / wave t
  refine ⟨geometric d, ?_, ?_⟩
  -- Existence: sum rule and the logarithm rule, valid since wave t > 0.
  · rw [GK.HasD, log_profile, Equiv.symm_apply_apply]
    exact ((hasDerivAt_id' t).div_const 2).add (hw.log hp.ne')
  -- Range: |sin z * freq / 2| <= freq / 2 <= 1/4 and wave >= 1/2, so the quotient is in [-1/2, 1/2].
  · rw [geometric_apply, Real.log_exp]
    have h₁ := mul_le_mul_of_nonneg_right (Real.neg_one_le_sin z) freq_bounds.1.le
    have h₂ := mul_le_mul_of_nonneg_right (Real.sin_le_one z) freq_bounds.1.le
    have h₃ : -(1/2) ≤ (-(Real.sin z) * freq / 2) / wave t :=
      (le_div_iff₀ hp).mpr (by linarith [freq_bounds.2, (wave_bounds t).1])
    have h₄ : (-(Real.sin z) * freq / 2) / wave t ≤ 1/2 :=
      (div_le_iff₀ hp).mpr (by linarith [freq_bounds.2, (wave_bounds t).1])
    unfold d
    -- Adding 1/2 puts the elasticity in [0, 1].
    constructor <;> linarith

/-- `phi` is nondecreasing on `[0, infinity)`. For `a = 0` use `phi 0 = 0 <= phi b`; otherwise
this is the first half of `ratio_bounds` applied to `elasticity`. -/
theorem phi_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : phi a ≤ phi b := by
  rcases ha.eq_or_lt with e | h
  · rw [← e, phi_zero]
    exact le_trans (by positivity) (phi_bounds b).1
  exact (ratio_bounds posPhi elasticity (a := ⟨a,h⟩) (b := ⟨b,h.trans_le hab⟩) hab).1

/-- `phi` is subadditive on `[0, infinity)`: `phi (a+b) <= phi a + phi b`. If an argument is zero
this is an equality, since `phi 0 = 0`. For `a, b > 0`, `phi t / t` is nonincreasing on the positive
reals (`ratio_bounds`); compare the ratio at `a+b` with those at `a` and at `b`, multiply the two
inequalities by `a` and `b` respectively, and add. -/
theorem phi_subadd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : phi (a+b) ≤ phi a + phi b := by
  -- If a = 0 or b = 0 the claim is an equality.
  rcases ha.eq_or_lt with e | ha
  · simp [← e]
  rcases hb.eq_or_lt with e | hb
  · simp [← e]
  have h := add_pos ha hb
  -- The ratio phi t / t is nonincreasing, and a, b <= a + b.
  have h₁ : phi (a+b) / (a+b) ≤ phi a / a :=
    (ratio_bounds posPhi elasticity (a := ⟨a,ha⟩) (b := ⟨a+b,h⟩) (by dsimp; linarith)).2
  have h₂ : phi (a+b) / (a+b) ≤ phi b / b :=
    (ratio_bounds posPhi elasticity (a := ⟨b,hb⟩) (b := ⟨a+b,h⟩) (by dsimp; linarith)).2
  -- Multiply the two inequalities by a and b respectively and add; the left side becomes
  -- (phi (a+b) / (a+b)) * (a + b) = phi (a+b).
  have h₃ := add_le_add ((le_div_iff₀ ha).mp h₁) ((le_div_iff₀ hb).mp h₂)
  rwa [← mul_add, div_mul_cancel₀ _ h.ne'] at h₃

/-- The new distance on a real line or, by restriction, on the unit interval. -/
def rho (x y : ℝ) := phi |x - y|

/-- Triangle inequality for `rho`: `|x - z| <= |x - y| + |y - z|` (triangle inequality on the line),
then `phi` is nondecreasing and subadditive. -/
theorem rho_triangle (x y z : ℝ) : rho x z ≤ rho x y + rho y z :=
  (phi_mono (abs_nonneg _) (abs_sub_le x y z)).trans (phi_subadd (abs_nonneg _) (abs_nonneg _))

/-- Symmetry of `rho`, from `|x - y| = |y - x|`. -/
theorem rho_comm (x y : ℝ) : rho x y = rho y x := by rw [rho, rho, abs_sub_comm]

/-- `rho x y = 0` exactly when `x = y`. If `x = y` then `rho x y = phi 0 = 0`. If `x` and `y` are
distinct then `|x - y| > 0` and `phi` is positive there. -/
theorem rho_eq_zero (x y : ℝ) : rho x y = 0 ↔ x = y := by
  constructor
  -- If x /= y then |x - y| > 0 and phi |x - y| > 0, contradicting rho x y = 0.
  · intro e
    by_contra h
    exact (phi_pos (abs_pos.mpr (sub_ne_zero.mpr h))).ne' e
  · rintro rfl
    simp [rho]

/-- `rho` is nonnegative, since `phi t >= sqrt t / 2 >= 0`. -/
theorem rho_nonneg (x y : ℝ) : 0 ≤ rho x y :=
  le_trans (by positivity) (phi_bounds |x - y|).1

section Oscillation

/-- `phi` is continuous on the whole line. At 0 squeeze it between `sqrt t / 2` and
`3 sqrt t / 2`, both tending to 0. Away from 0 it is a product of continuous functions
(`sqrt`, and the wave composed with Lean's real logarithm, which agrees with the ordinary logarithm
of `|t|` for `t` away from 0). -/
theorem continuous_phi : Continuous phi := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  by_cases ht : t = 0
  · subst t
    rw [ContinuousAt, phi_zero]
    -- Both bounds tend to 0 at 0 by continuity of sqrt.
    have hl : Tendsto (fun x : ℝ => Real.sqrt x / 2) (𝓝 0) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.div_const 2
    have hu : Tendsto (fun x : ℝ => 3 * Real.sqrt x / 2) (𝓝 0) (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.continuousAt (x := 0)).tendsto.const_mul 3).div_const 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun x => (phi_bounds x).1)
      (fun x => (phi_bounds x).2)
  · have hw : Continuous wave := by unfold wave; fun_prop
    exact Real.continuous_sqrt.continuousAt.mul (hw.continuousAt.comp (Real.continuousAt_log ht))

/-- The inequality `sin x ^ 2 <= x ^ 2`, that is `|sin x| <= |x|`. -/
private theorem sin_sq_bound (x : ℝ) : Real.sin x ^ 2 ≤ x ^ 2 := by
  -- For t > 0 the mean value theorem gives sin t = t cos c, and cos c ^ 2 <= 1.
  have aux {t : ℝ} (ht : 0 < t) : Real.sin t ^ 2 ≤ t ^ 2 := by
    obtain ⟨c, _, he⟩ := exists_deriv_eq_slope Real.sin ht Real.continuous_sin.continuousOn
      (fun z _ => (Real.hasDerivAt_sin z).differentiableAt.differentiableWithinAt)
    rw [(Real.hasDerivAt_sin _).deriv, Real.sin_zero, sub_zero, sub_zero] at he
    rw [← (eq_div_iff ht.ne').mp he, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [Real.sin_sq_add_cos_sq c, sq_nonneg (Real.sin c)])
  -- Cases on the sign of x; the negative case follows from oddness (the square is even).
  rcases lt_trichotomy 0 x with h | h | h
  · exact aux h
  · simp [← h]
  · simpa using aux (neg_pos.mpr h)

/-- The loss in the cosine term is bounded by a hyperbolic cosine: `1 - cos(freq s) <= cosh(s/2) - 1`.
Both sides are twice a squared sine/sinh: `1 - cos(2u) = 2 sin^2 u` with `u = freq s / 2`, and
`cosh(2v) - 1 = 2 sinh^2 v` with `v = s / 4`; then `sin^2 u <= u^2 <= v^2 <= sinh^2 v`, using
`0 <= freq <= 1/2`. -/
private theorem cos_compare (s : ℝ) :
    1 - Real.cos (freq * s) ≤ Real.cosh (s / 2) - 1 := by
  -- Since 0 <= freq <= 1/2, (freq / 2)^2 <= (1/4)^2; multiply by s^2 >= 0.
  have h₁ : (freq * s / 2)^2 ≤ (s / 4)^2 := by
    have hf : freq ^ 2 ≤ (1/2 : ℝ)^2 :=
      pow_le_pow_left₀ freq_bounds.1.le freq_bounds.2 _
    linarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg s)]
  -- (s/4)^2 <= sinh(s/4)^2: sinh v >= v for v >= 0 (sinh 0 = 0, derivative cosh >= 1), and
  -- sinh v <= v for v <= 0 by oddness; either way squaring gives v^2 <= sinh(v)^2.
  have h₂ : (s / 4)^2 ≤ Real.sinh (s / 4)^2 := by
    rcases le_total 0 (s / 4) with h | h
    · exact pow_le_pow_left₀ h (Real.self_le_sinh_iff.mpr h) _
    · nlinarith [Real.sinh_le_self_iff.mpr h]
  have h₃ := Real.cos_two_mul' (freq * s / 2)
  rw [show 2 * (freq * s / 2) = freq * s by ring] at h₃
  have h₄ := Real.cosh_two_mul (s / 4)
  rw [show 2 * (s / 4) = s / 2 by ring] at h₄
  -- Combine with sin^2 <= (arg)^2 and the Pythagorean identities sin^2 + cos^2 = 1, cosh^2 = sinh^2 + 1.
  linarith only [h₁, h₂, h₃, h₄, sin_sq_bound (freq * s / 2),
    Real.sin_sq_add_cos_sq (freq * s / 2), Real.cosh_sq (s / 4)]

/-- For `x > 0`: `sqrt x * (1 - cos(freq * log x)) <= (x + 1)/2 - sqrt x`. This is `cos_compare` at
`s = log x`, multiplied by `sqrt x`, with `cosh (log x / 2) = (sqrt x + 1 / sqrt x) / 2`. -/
theorem cos_envelope {x : ℝ} (hx : 0 < x) :
    Real.sqrt x * (1 - Real.cos (freq * Real.log x)) ≤ (x+1)/2 - Real.sqrt x := by
  have h := mul_le_mul_of_nonneg_left (cos_compare (Real.log x)) (Real.sqrt_nonneg x)
  -- Write cosh(log x / 2) with exponentials: exp(log x / 2) = sqrt x and exp(-log x / 2) = 1 / sqrt x.
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_half, Real.exp_log hx] at h
  refine h.trans (le_of_eq ?_)
  -- sqrt x * ((sqrt x + 1/sqrt x)/2 - 1) = (x + 1)/2 - sqrt x,
  -- using sqrt x * (1/sqrt x) = 1 and sqrt x ^ 2 = x.
  rw [mul_sub, ← mul_div_assoc, mul_add, mul_inv_cancel₀ (Real.sqrt_pos.2 hx).ne',
      ← sq, Real.sq_sqrt hx.le]
  ring

/-- A polynomial lower bound for the square root: `x - x^2 / 6 <= sqrt x` for `x >= 0`.
With `t = sqrt x` it reads `t^2 - t^4 / 6 <= t`, which is `t * (t^3 - 6 t + 6) >= 0`. -/
private theorem sqrt_minorant {x : ℝ} (hx : 0 ≤ x) : x - x^2 / 6 ≤ Real.sqrt x := by
  have h : ∀ t : ℝ, 0 ≤ t → t^2 - (t^2)^2 / 6 ≤ t := by
    intro t ht
    -- The cubic t^3 - 6 t + 6 is nonnegative for t >= 0: for t <= 1 because 6 - 6 t >= 0, and for
    -- t >= 1 because it equals (t - 3/2)^2 (t + 3) + 3 (t - 1) / 4.
    have hc : 0 ≤ t^3 - 6*t + 6 := by
      rcases le_total t 1 with h | h
      · linarith [pow_nonneg ht 3]
      · linarith [mul_nonneg (sq_nonneg (t-3/2)) (show 0 ≤ t+3 by linarith)]
    linarith [mul_nonneg ht hc]
  simpa only [Real.sq_sqrt hx] using h (Real.sqrt x) (Real.sqrt_nonneg x)

/-- The profile `phi` multiplied by `sqrt n`: the normalization for a sample of `n` points. -/
def scaled (n : ℕ) (t : ℝ) := Real.sqrt n * phi t

/-- For `t > 0`: `scaled (B^j) t = sqrt (B^j t) * (1 + (-1)^j cos(freq log (B^j t)) / 2)`. Multiplying
the argument by `B^j` shifts the phase `freq log t` by `j * pi` (because `freq log B = pi`), which
flips the sign of the cosine when `j` is odd. -/
theorem scaled_phase (j : ℕ) {t : ℝ} (ht : 0 < t) :
    scaled (B^j) t = Real.sqrt ((B:ℝ)^j * t) *
      (1 + (-1:ℝ)^j * Real.cos (freq * Real.log ((B:ℝ)^j * t)) / 2) := by
  have hb : 1 < (B:ℝ) := by exact_mod_cast (show 1 < B by linarith [B_large])
  have hp : 0 < (B:ℝ)^j := by positivity
  have hfreq : freq * Real.log (B:ℝ) = π := div_mul_cancel₀ _ (Real.log_pos hb).ne'
  -- The phase shift: freq log (B^j t) - j pi = freq log t, from log (B^j t) = j log B + log t.
  have he : freq * Real.log ((B:ℝ)^j * t) - j * π = freq * Real.log t := by
    rw [Real.log_mul hp.ne' ht.ne', Real.log_pow]
    linear_combination (j:ℝ) * hfreq
  unfold scaled phi wave
  -- Split sqrt (B^j t) and use cos (u - j pi) = (-1)^j cos u.
  rw [Nat.cast_pow, Real.sqrt_mul hp.le, mul_assoc, ← Real.cos_sub_nat_mul_pi, he]

/-- Lower bound at even powers: for `t >= 0` and `n = B^(2k)`, put `x = n t`; then
`scaled n t >= 7/4 x - x^2 / 3 - 1/4`. For `t > 0` the even phase gives
`scaled = (3/2) sqrt x - (1/2) sqrt x (1 - cos(freq log x))`; apply `cos_envelope` and
`sqrt_minorant`. At `t = 0` the inequality is `-1/4 <= 0`. -/
theorem high_gap (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let x := ((B:ℝ)^(2*k) * t)
    7/4 * x - 1/3 * x^2 - 1/4 ≤ scaled (B^(2*k)) t := by
  dsimp only
  -- At t = 0 the goal reduces to -1/4 <= 0.
  rcases ht.eq_or_lt with e | ht
  · simp [← e, scaled]
  -- Even power: (-1)^(2k) = 1.
  rw [scaled_phase (2*k) ht, pow_mul (-1:ℝ)]
  rw [show (-1:ℝ)^2 = 1 by norm_num, one_pow, one_mul]
  have hp : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by linarith [B_large])
  have hx : 0 < (B:ℝ)^(2*k) * t := by positivity
  -- scaled = (3/2) sqrt x - (1/2) sqrt x (1 - cos) >= 2 sqrt x - (x+1)/4 >= 2x - x^2/3 - (x+1)/4.
  linarith only [cos_envelope hx, sqrt_minorant hx.le]

/-- Upper bound at odd powers: for `t >= 0` and `n = B^(2k+1)`, `scaled n t <= (n t + 1) / 4`.
For `t > 0`, write `x = n t`; the odd phase flips the cosine, so
`scaled = sqrt x / 2 + (1/2) sqrt x (1 - cos(freq log x))`, and `cos_envelope` gives the bound.
At `t = 0` the inequality is `0 <= 1/4`. -/
theorem low_gap (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    scaled (B^(2*k+1)) t ≤ ((B:ℝ)^(2*k+1) * t + 1)/4 := by
  rcases ht.eq_or_lt with e | ht
  · simp [← e, scaled]
  -- Odd power: (-1)^(2k+1) = -1.
  rw [scaled_phase (2*k+1) ht, pow_succ (-1:ℝ), pow_mul (-1:ℝ)]
  rw [show (-1:ℝ)^2 = 1 by norm_num, one_pow, one_mul]
  have hp : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by linarith [B_large])
  have hx : 0 < (B:ℝ)^(2*k+1) * t := by positivity
  -- sqrt x / 2 + (1/2)(sqrt x (1 - cos)) <= sqrt x / 2 + ((x+1)/2 - sqrt x) / 2 = (x + 1) / 4.
  linarith only [cos_envelope hx]

end Oscillation

section Integrals
open intervalIntegral

/-- Complement of a uniform spacing has density n s^(n-1) on (0,1).
The test function is evaluated on the spacing. For `n >= 1`, let `G` be any one of the `n+1`
spacings (endpoint gaps included) of `n` independent uniform points on `[0,1]`; its density is
`n (1-g)^(n-1)` on `(0,1)`. Whenever `f G` is integrable, `gapAverage n f` is its mean, written
with the variable `S = 1 - G`. At `n = 0` the definition gives zero. -/
def gapAverage (n : ℕ) (f : ℝ → ℝ) :=
  (n:ℝ) * ∫ s in (0:ℝ)..1, s^(n-1) * f (1-s)

/-- Monotonicity of `gapAverage`: for continuous `f`, `g` with `f <= g` on `[0,1]`, the average of `f`
is at most that of `g`. On `[0,1]` the weight `s^(n-1)` is nonnegative, and so is the outer
factor `n`. -/
theorem gap_mono (n : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ g t) : gapAverage n f ≤ gapAverage n g := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  -- Monotonicity of the integral, for continuous (so integrable) integrands.
  apply intervalIntegral.integral_mono_on zero_le_one
    ((show Continuous (fun s : ℝ => s^(n-1) * f (1-s)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun s : ℝ => s^(n-1) * g (1-s)) by fun_prop).intervalIntegrable _ _)
  -- Pointwise: 1 - s lies in [0,1] when s does, and s^(n-1) >= 0.
  intro s hs
  exact mul_le_mul_of_nonneg_left (h (1-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    (pow_nonneg hs.1 _)

/-- Integrate any quadratic test polynomial for a rescaled spacing. For `n > 0`, the mean of
`a (nG)^2 + b (nG) + c` is `a E[(nG)^2] + b E[nG] + c`, where `G` has the spacing law used by
`gapAverage`; the two moments are `2 n^2 / ((n+1)(n+2))` and `n / (n+1)`. -/
theorem gap_quadratic {n : ℕ} (hn : 0 < n) (a b c : ℝ) :
    gapAverage n (fun t => a * ((n:ℝ)*t)^2 + b * ((n:ℝ)*t) + c) =
    a * (2*(n:ℝ)^2 / (((n:ℝ)+1)*((n:ℝ)+2))) + b * ((n:ℝ)/((n:ℝ)+1)) + c := by
  -- Expand the integrand in powers of s: u s^(n-1) + v s^n + w s^(n+1).
  let u := a * (n:ℝ)^2 + b * (n:ℝ) + c
  let v := -2*a*(n:ℝ)^2 - b*(n:ℝ)
  let w := a*(n:ℝ)^2
  have he : (fun s : ℝ => s^(n-1) * (a*((n:ℝ)*(1-s))^2 + b*((n:ℝ)*(1-s)) + c)) =
      fun s => u * s^(n-1) + v * s^n + w * s^(n+1) := by
    funext s
    have h : s^n = s^(n-1) * s := by rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [pow_succ s n, h]
    dsimp only [u, v, w]
    ring
  -- Each monomial is continuous, hence integrable on [0,1].
  have cont (d : ℝ) (k : ℕ) : Continuous (fun s : ℝ => d * s^k) := by fun_prop
  have h₁ := (cont u (n-1)).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have h₂ := (cont v n).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have h₃ := (cont w (n+1)).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  unfold gapAverage
  -- Integrate term by term: the integral of s^k over [0,1] is 1 / (k+1).
  rw [he, intervalIntegral.integral_add (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂]
  simp only [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero, Nat.cast_add, Nat.cast_one, Nat.cast_sub hn]
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  dsimp only [u, v, w]
  -- What remains is a rational-function identity in n, a, b, c, which field_simp and ring verify.
  rw [sub_add_cancel, add_assoc (n:ℝ) 1 1, show (1:ℝ)+1=2 by norm_num]
  field_simp <;> ring

/-- The expected normalized sum of n-1 internal gaps under the uniform spacing law. For `n >= 1`,
each internal gap `G` contributes `scaled n G`, with mean `gapAverage n (scaled n)`; there are
`n - 1` terms and the score divides their sum by `n`. At `n = 0` the definition gives zero. -/
def expected (n : ℕ) := (((n:ℝ)-1)/n) * gapAverage n (scaled n)

/-- `scaled n` is continuous. -/
theorem continuous_scaled (n : ℕ) : Continuous (scaled n) :=
  continuous_const.mul continuous_phi

/-- At even powers of `B` (and `n >= 100`) the expected value is at least 3/4. Proof: bound `scaled n`
below by the quadratic of `high_gap` on `[0,1]`, integrate it with `gap_quadratic`, getting at
least `-2/3 + (7/4)(99/100) - 1/4 > 4/5`, and multiply by `(n-1)/n >= 99/100`. -/
theorem expected_high {n : ℕ} (hn : 100 ≤ n) (k : ℕ) (he : n = B^(2*k)) :
    3/4 ≤ expected n := by
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  -- Numerical bounds on the factors that appear: (n-1)/n >= 0.99, n/(n+1) >= 0.99, 2n^2/((n+1)(n+2)) <= 2.
  have hf : 99/100 ≤ ((n:ℝ)-1)/n := (le_div_iff₀ hp).2 (by linarith)
  have h₁ : 99/100 ≤ (n:ℝ)/((n:ℝ)+1) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have h₂ : 2*(n:ℝ)^2 / (((n:ℝ)+1)*((n:ℝ)+2)) ≤ 2 :=
    (div_le_iff₀ (by positivity)).2 (by linarith)
  -- Compare the quadratic lower bound with scaled n on [0,1], using high_gap for n = B^(2k).
  have hm := gap_mono n
    (f := fun t => (-1/3) * ((n:ℝ)*t)^2 + (7/4) * ((n:ℝ)*t) + (-1/4))
    (by fun_prop) (continuous_scaled n) (by
      intro t ht
      subst n
      rw [Nat.cast_pow]
      linarith only [high_gap k ht.1])
  rw [gap_quadratic (show 0 < n by omega)] at hm
  have hm' : 4/5 ≤ gapAverage n (scaled n) := by linarith
  exact le_trans (show (3:ℝ)/4 ≤ 99/100 * (4/5) by norm_num)
    (mul_le_mul hf hm' (by norm_num) (by linarith))

/-- At odd powers of `B` (and `n >= 100`) the expected value is at most 1/2. Proof: bound `scaled n`
above by `(n t + 1) / 4` from `low_gap`, integrate it with `gap_quadratic` (leading coefficient 0),
getting at most `(1/4)(n/(n+1)) + 1/4 <= 1/2`, and use `(n-1)/n <= 1`. -/
theorem expected_low {n : ℕ} (hn : 100 ≤ n) (k : ℕ) (he : n = B^(2*k+1)) :
    expected n ≤ 1/2 := by
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  -- Numerical bounds: 0 <= (n-1)/n <= 1 and n/(n+1) <= 1.
  have hf : ((n:ℝ)-1)/n ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
  have hf' : 0 ≤ ((n:ℝ)-1)/n := div_nonneg (by linarith) hp.le
  have h₁ : (n:ℝ)/((n:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hm := gap_mono n (continuous_scaled n)
    (g := fun t => 0 * ((n:ℝ)*t)^2 + (1/4) * ((n:ℝ)*t) + (1/4))
    (by fun_prop) (by
      intro t ht
      subst n
      rw [Nat.cast_pow]
      linarith only [low_gap k ht.1])
  rw [gap_quadratic (show 0 < n by omega)] at hm
  have hm' : gapAverage n (scaled n) ≤ 1/2 := by linarith
  unfold expected
  -- Multiply by the nonnegative factor (n-1)/n, which is at most one.
  exact (mul_le_mul_of_nonneg_left hm' hf').trans (by linarith)

/-- The expected scores have no limit, because two subsequences are eventually separated by fixed
bounds. If
`expected n -> L`, then along `n = B^(2k)` we get `L >= 3/4` and along `n = B^(2k+1)` we get
`L <= 1/2`, a contradiction. -/
theorem expected_no_limit (L : ℝ) : ¬ Tendsto expected atTop (𝓝 L) := by
  intro hc
  -- Both B^(2k) and B^(2k+1) tend to infinity, so a limit along n passes to each subsequence.
  have hg := Nat.tendsto_pow_atTop_atTop_of_one_lt (show 1 < B by linarith [B_large])
  have he : Tendsto (fun k : ℕ => B^(2*k)) atTop atTop :=
    hg.comp (tendsto_atTop_mono (f := fun n : ℕ => n) (g := fun n : ℕ => 2*n)
      (fun n => by dsimp; omega) tendsto_id)
  have ho : Tendsto (fun k : ℕ => B^(2*k+1)) atTop atTop :=
    hg.comp (tendsto_atTop_mono (f := fun n : ℕ => n) (g := fun n : ℕ => 2*n+1)
      (fun n => by dsimp; omega) tendsto_id)
  -- Even subsequence: eventually expected >= 3/4, so the limit L >= 3/4.
  have hl : 3/4 ≤ L := ge_of_tendsto (hc.comp he) <|
    (he.eventually (eventually_ge_atTop 100)).mono fun k hk => expected_high hk k rfl
  -- Odd subsequence: eventually expected <= 1/2, so L <= 1/2.
  have hu : L ≤ 1/2 := le_of_tendsto (hc.comp ho) <|
    (ho.eventually (eventually_ge_atTop 100)).mono fun k hk => expected_low hk k rfl
  linarith

end Integrals

section Geometry
open MeasureTheory

/-- A ball in the interval, with ordinary Lebesgue mass. -/
def unitBall (x r : ℝ) := {y : ℝ | y ∈ Icc (0:ℝ) 1 ∧ rho x y < r}

/-- Two-dimensional Ahlfors regularity of Lebesgue measure with the new metric. Statement: for `x` in
`[0,1]` and `0 < r <= 1`, the `rho`-ball of radius `r` about `x`, cut to `[0,1]`, has Lebesgue
measure between `r^2/4` and `8 r^2`. Why: `phi` is between `sqrt t / 2` and `3 sqrt t / 2`, so the
ball contains every `y` in `[0,1]` with `|x - y| < r^2/4` and is contained in the interval
`|x - y| < 4 r^2`. At least one side of `x` has room in `[0,1]` for an interval of length `r^2/4`. -/
theorem regular {x r : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hr : 0 < r) (hr' : r ≤ 1) :
    r^2 / 4 ≤ volume.real (unitBall x r) ∧ volume.real (unitBall x r) ≤ 8*r^2 := by
  -- Upper side: rho < r forces sqrt |x - y| / 2 < r, so |x - y| < 4 r^2; the ball sits in an interval of
  -- length 8 r^2.
  have hsub : unitBall x r ⊆ Icc (x-4*r^2) (x+4*r^2) := by
    intro y hy
    have he : Real.sqrt |x-y| < 2*r := by
      have hxy : phi |x-y| < r := hy.2
      linarith [(phi_bounds |x-y|).1]
    have h := abs_lt.mp ((Real.sqrt_lt' (by positivity)).mp he)
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  -- The ball has finite measure since it lies in a bounded interval; this lets us compare it, in
  -- real-valued measure, with an interval contained in the ball.
  have hfin : volume (unitBall x r) ≠ ⊤ :=
    ne_of_lt ((measure_mono hsub).trans_lt measure_Icc_lt_top)
  constructor
  -- Lower side: if y is in [0,1] and |x - y| < r^2/4 then sqrt |x - y| < r/2 and
  -- phi <= 3/2 sqrt < 3r/4 < r, so y is in the ball.
  · have hsmall {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hg : |x-y| < r^2/4) : y ∈ unitBall x r := by
      have he : Real.sqrt |x-y| < r/2 := (Real.sqrt_lt' (by positivity)).mpr (by linarith)
      exact ⟨hy, show phi |x-y| < r by linarith [(phi_bounds |x-y|).2]⟩
    have hlt : r^2/4 ≤ 1/4 := by nlinarith
    -- Pick the side of x with room: r^2/4 <= 1/4, so one of x + r^2/4 and x - r^2/4 stays in [0,1].
    rcases le_total x (1/2) with h | h
    -- x <= 1/2: use the interval to the right of x.
    · have hi : Ioo x (x+r^2/4) ⊆ unitBall x r := by
        intro y hy
        exact hsmall ⟨hx.1.trans hy.1.le, by linarith [hy.2]⟩
          (abs_lt.mpr ⟨by linarith [hy.2], by nlinarith [hy.1]⟩)
      apply le_trans _ (measureReal_mono hi hfin)
      rw [Real.volume_real_Ioo]
      exact le_max_of_le_left (by linarith)
    -- x >= 1/2: use the interval to the left of x.
    · have hi : Ioo (x-r^2/4) x ⊆ unitBall x r := by
        intro y hy
        exact hsmall ⟨by linarith [hy.1], hy.2.le.trans hx.2⟩
          (abs_lt.mpr ⟨by nlinarith [hy.2], by linarith [hy.1]⟩)
      apply le_trans _ (measureReal_mono hi hfin)
      rw [Real.volume_real_Ioo]
      exact le_max_of_le_left (by linarith)
  -- The upper bound is the length of the covering interval, 8 r^2, by monotonicity of the measure.
  · apply le_trans (measureReal_mono hsub (ne_of_lt measure_Icc_lt_top))
    rw [Real.volume_real_Icc]
    exact max_le (by linarith) (by positivity)

end Geometry

section RandomGaps
open MeasureTheory Finset

/-- Normalized sum for the n-1 internal gaps. For `n >= 1`, sum the `rho`-lengths `phi (g i)` of the
`n-1` internal gaps and divide by `sqrt n`; this equals `(1/n) * sum_i sqrt n * phi (g i)`.
At `n = 0` the score is zero. -/
def score (n : ℕ) (g : ℕ → ℝ) :=
  (∑ i ∈ Finset.range (n-1), scaled n (g i)) / n

/-- The score is bounded by 3/2 whenever the gaps are nonnegative and sum to at most 1. At `n = 0`
the score is zero. For `n > 0` it is nonnegative, and each term satisfies
`scaled n g <= (3/4)(n g + 1)` by `2 sqrt n sqrt g <= n g + 1`; the gaps sum to at most one, so the
sum of the terms is at most `(3/4)(n + (n-1)) <= (3/2) n`. -/
theorem score_bound (n : ℕ) (g : ℕ → ℝ) (hnn : ∀ i ∈ Finset.range (n-1), 0 ≤ g i)
    (hs : (∑ i ∈ Finset.range (n-1), g i) ≤ 1) : ‖score n g‖ ≤ 3/2 := by
  -- n = 0: the sum is empty and the score is 0.
  by_cases h : n = 0
  · simp [h, score]
    norm_num
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  -- Nonnegativity: every term is nonnegative, since sqrt n >= 0 and phi (g i) >= sqrt (g i) / 2 >= 0.
  have hlow : 0 ≤ score n g :=
    div_nonneg (Finset.sum_nonneg (fun i _ =>
      mul_nonneg (Real.sqrt_nonneg _) ((show 0 ≤ Real.sqrt (g i) / 2 by positivity).trans
        (phi_bounds (g i)).1))) hp.le
  rw [Real.norm_eq_abs, abs_of_nonneg hlow, score, div_le_iff₀ hp]
  calc
    _ ≤ ∑ i ∈ Finset.range (n-1), (3/4 * ((n:ℝ)*g i + 1)) := by
      -- Term by term: sqrt n * phi g <= (3/2) sqrt n sqrt g <= (3/4)(n g + 1), the last step being
      -- the inequality (sqrt n sqrt g - 1)^2 >= 0.
      apply Finset.sum_le_sum
      intro i hi
      have h₁ := mul_le_mul_of_nonneg_left (phi_bounds (g i)).2 (Real.sqrt_nonneg (n:ℝ))
      have h₂ := sq_nonneg (Real.sqrt n * Real.sqrt (g i) - 1)
      rw [sub_sq, mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt (hnn i hi)] at h₂
      unfold scaled
      linarith
    _ ≤ _ := by
      -- Sum the right side: (3/4)(n * sum g + (n - 1)), and sum g <= 1 gives at most (3/2) n.
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, Nat.cast_sub (Nat.pos_of_ne_zero h), Nat.cast_one]
      linarith [mul_le_mul_of_nonneg_left hs hp.le]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A statement about random gaps, with the uniform-spacing marginal identity explicit.
Only this one test function per gap is required. No independence of gaps is assumed.
For each `n` the `n - 1` gaps `g n i` are integrable after applying `scaled n`
and have mean `gapAverage n (scaled n)` in those units. Almost surely the
gaps are nonnegative with sum at most one. There is no real-valued function
L to which the scores converge almost surely. An almost sure limit would
force convergence of the means by dominated convergence, since the scores
are bounded in absolute value by 3/2 almost surely. The even and odd powers
of `B` give conflicting bounds on these means (`expected_no_limit`). -/
theorem no_ae_limit (g : ℕ → ℕ → Ω → ℝ)
    (hint : ∀ n, ∀ i ∈ Finset.range (n-1), Integrable (fun a => scaled n (g n i a)) μ)
    (hlaw : ∀ n, ∀ i ∈ Finset.range (n-1),
      (∫ a, scaled n (g n i a) ∂μ) = gapAverage n (scaled n))
    (hrange : ∀ n, ∀ᵐ a ∂μ, (∀ i ∈ Finset.range (n-1), 0 ≤ g n i a) ∧
      (∑ i ∈ Finset.range (n-1), g n i a) ≤ 1)
    (L : Ω → ℝ) :
    ¬ (∀ᵐ a ∂μ, Tendsto (fun n => score n (fun i => g n i a)) atTop (𝓝 (L a))) := by
  intro hlim
  let F := fun n a => score n (fun i => g n i a)
  -- For n > 0 the score is a finite sum of integrable terms times the constant 1/n; at n = 0 it is 0.
  have hF (n : ℕ) : Integrable (F n) μ :=
    (integrable_finset_sum _ (hint n)).div_const _
  -- The bound |score| <= 3/2 holds almost surely, from score_bound.
  have hbound (n : ℕ) : ∀ᵐ a ∂μ, ‖F n a‖ ≤ 3/2 :=
    (hrange n).mono fun a ha => score_bound _ _ ha.1 ha.2
  -- The mean of the score is expected n: for positive n, linearity gives n - 1 copies of the common
  -- marginal integral, divided by n; at n = 0 both sides are zero.
  have he (n : ℕ) : (∫ a, F n a ∂μ) = expected n := by
    unfold F score
    rw [integral_div, integral_finset_sum _ (hint n),
      Finset.sum_congr rfl (hlaw n), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    by_cases h : n = 0
    · simp [h, expected]
    rw [Nat.cast_sub (Nat.pos_of_ne_zero h), Nat.cast_one, expected]
    ring
  -- Dominated convergence, with the constant 3/2 (integrable on a probability space) as dominating function.
  have hconv := tendsto_integral_of_dominated_convergence (fun _ => (3:ℝ)/2)
    (fun n => (hF n).aestronglyMeasurable) (integrable_const _ ) hbound hlim
  simp only [he] at hconv
  exact expected_no_limit _ hconv

end RandomGaps
end GK.LogMetric
