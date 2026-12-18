import GrossmanKatz

/-!
# Applications of generated means and slopes

Use Lean 4.28.0 with the GrossmanKatz package. All logarithms are natural.
The results are exact inequalities on positive reals and finite sample sets.
They do not assume a statistical model or a dynamical equation.

What the file proves, in plain words. It treats four topics. Dissipation and tree
messages use the logarithmic mean L(a, b) = (b - a) / (log b - log a) for distinct positive
a, b, which the library obtains as the average of exp over the interval between log a and
log b (`Means.logarithmic_pair`). The other topics are least-squares slope bounds and integral
estimates from elasticity.
1. Dissipation. `mobility` is L, with value a at a = b. The product
   (b - a)(log b - log a) equals L times (log b - log a)^2, and it is at least
   4 (sqrt b - sqrt a)^2 (`sqrt_dissipation`). This is summed over a finite family
   of pairs with nonnegative weights (`network_dissipation`).
2. Regression. When the sample has at least two distinct x values, moving each response
   y_i by at most e_i changes the least-squares slope by at most `radius x e` = (sum
   |x_i - mean x| e_i) / (sum (x_i - mean x)^2). For nonnegative budgets one admissible
   perturbation attains the bound. On a grid with at least two points and nonzero step,
   the slope lies between the smallest and the largest adjacent difference quotient
   (`grid_slope_bounds`).
3. Accumulation. Let 0 < a < b and let f be positive and continuous on [a, b] with
   bigeometric derivative g on (a, b). Then for some c in (a, b), b f(b) - a f(a) equals
   (1 + log g(c)) times the integral of f over [a, b]. If log g(t) >= -p throughout
   (a, b) with p < 1, the integral is at most b f(b) / (1 - p), whatever the cutoff a > 0.
4. Messages. For the hard-core (independent set) tree recursion, with the activity and the
   other child ratios held fixed, changing one child ratio from x to y changes the outgoing
   log ratio by -gain(x, y) times (log y - log x). If x and y are at most m, the gain is
   at most m / (1 + m). `message_error` sums the corresponding bounds on the magnitudes.

Idea of the argument. Item 1 shows that an auxiliary function is nondecreasing and uses
its zero at t = y to compare signs. Item 4 uses the mean value theorem to evaluate the
secant slope of log(1 + exp t) as a derivative at an interior point. Item 2 is
linearity: the slope is a fixed linear combination of the ordinates, so the
triangle inequality gives the bound and choosing each sign by hand attains it.
Item 3 is Cauchy's mean value theorem for t f(t) against the running integral of
f, with the derivative of t f(t) computed from the bigeometric derivative.

Known or not. Statements, not routes. The inequality in item 1 is equivalent to
L <= (A + G) / 2 for the arithmetic and geometric means A = (a + b) / 2 and G = sqrt (a b),
and it follows from the bound L <= (2G + A) / 3 proved in [JamesonMercer2019]
(inequality (3) there, read in full text). In the proof of Prop 3.6 in
[BobkovTetali2006] they reduce to (u - v)^2 <= (u^2 - v^2) log (u / v) / 2, which they
attribute to Diaconis and Saloff-Coste; setting u = sqrt b and v = sqrt a gives
`sqrt_dissipation`. Route: Jameson and Mercer prove (3) by comparing power series of
sinh and cosh after the substitution x = exp(2y); we show that an auxiliary function is
nondecreasing, so the route differs. The slope in item 2 is a linear function of the
ordinates, and the ordinary least-squares slope is also a weighted average of all
pairwise slopes with weights proportional to squared x-distances (stated as an
exercise in [Ding2024], Problem 2.2, with the slope formula (2.6)). On a grid of step h,
the slope from point j to point k averages the k - j adjacent slopes it spans, so its
squared-distance weight contributes h^2 (k - j) to each of those gaps. For gap i there
are (i + 1)(n - i) pairs with j <= i < k, and their mean k - j is (n + 1) / 2; so after
normalization the gap weights are proportional to (i + 1)(n - i) (our computation,
not read in the source), the weight used here. The hard-core tree recursion is
given in [Weitz2006], eq. (1). In odds notation let R_i be the occupied-to-unoccupied
odds in child i's subtree with the parent unoccupied; an occupied parent forces every
child to be unoccupied, so the root odds are z times the product of 1 / (1 + R_i). Weitz
proves monotonicity inequalities for these ratios; [RestrepoEtAl2011] apply a monotone
potential to the unoccupied marginals x, namely (1/s) log (x / (s - x)) with
s = (Delta + 1) / Delta. Their Lemma 6 bounds a normalized gradient in the potential
coordinate by w / (1 + w), where w is the fixed-point ratio for Delta identical children,
w (1 + w)^Delta = z. Here `gain` measures the change of the outgoing log odds per unit
change of one child's log odds, with its magnitude taken as positive. We did not find
our gain bound m / (1 + m) for child ratios at most m stated in the sources consulted. We
did not find the accumulation identity or the sharpness of `radius` stated in the sources
consulted. Cauchy's mean value theorem itself is in [WikiMVT2026].

References
[JamesonMercer2019] G. Jameson, P. R. Mercer, "The Logarithmic Mean Revisited",
  American Mathematical Monthly 126(7), 641-645, 2019, doi:10.1080/00029890.2019.1605799.
[BobkovTetali2006] S. G. Bobkov, P. Tetali, "Modified Logarithmic Sobolev
  Inequalities in Discrete Settings", J. Theoret. Probab., 2006,
  doi:10.1007/s10959-006-0016-3.
[Ding2024] P. Ding, "Linear Model and Extensions", arXiv:2401.00649, 2024.
[Weitz2006] D. Weitz, "Counting independent sets up to the tree threshold",
  2006 preprint.
[RestrepoEtAl2011] R. Restrepo, J. Shin, P. Tetali, E. Vigoda, L. Yang, "Improved
  Mixing Condition on the Grid for Counting and Sampling Independent Sets",
  arXiv:1105.0914, 2011.
[WikiMVT2026] Wikipedia contributors, "Mean value theorem", section "Cauchy's mean
  value theorem", read 2026.
[GrossmanKatz1972] M. Grossman, R. Katz, "Non-Newtonian Calculus", isbn:0912938013
  (bigeometric derivative).
-/
noncomputable section
open Finset Set
namespace GK.Research

section Dissipation

/-- The positive logarithmic mean. For distinct positive a, b it is (b - a) / (log b - log a),
the average of `exp` over the interval between log a and log b. On the diagonal that formula
is 0 / 0, so the value L(a, a) = a, the limit of the averages, is supplied by hand. -/
def mobility (a b : GK.Pos) : ℝ :=
  if a = b then a.val else average geometric classical Subtype.val a b

/-- The mean of a with itself is a (the diagonal case of the definition). -/
@[simp] theorem mobility_self (a : GK.Pos) : mobility a a = a.val := by
  simp [mobility]

/-- The defining property of the mean: L(a, b) times the log difference is b - a. For a != b this
is `Means.logarithmic_pair` cleared of its denominator (the logs differ since log is injective);
for a = b both sides are 0. -/
theorem mobility_flux (a b : GK.Pos) :
    mobility a b * (Real.log b.val - Real.log a.val) = b.val - a.val := by
  by_cases h : a = b
  · subst b
    simp
  · have hlog : Real.log b.val ≠ Real.log a.val := geometric.symm.injective.ne (Ne.symm h)
    rw [mobility, if_neg h, Means.logarithmic_pair, div_mul_cancel₀ _ (sub_ne_zero.mpr hlog)]

/-- The mean is positive: on the diagonal it is a > 0, and off the diagonal numerator and
denominator of (b - a) / (log b - log a) have the same sign since log is strictly increasing. -/
theorem mobility_pos (a b : GK.Pos) : 0 < mobility a b := by
  by_cases h : a = b
  · subst b
    rw [mobility_self]
    exact a.property
  rw [mobility, if_neg h, Means.logarithmic_pair]
  rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun e => h (Subtype.ext e)) with hab | hba
  · exact div_pos (sub_pos.mpr hab) (sub_pos.mpr (Real.log_lt_log a.property hab))
  · exact div_pos_of_neg_of_neg (sub_neg.mpr hba) (sub_neg.mpr (Real.log_lt_log b.property hba))

/-- The difference b - a plays the role of a current and log b - log a that of its driving force.
By `mobility_flux` their product (b - a)(log b - log a) is L(a, b) times the square of the
driving force. -/
theorem flux_square (a b : GK.Pos) :
    (b.val - a.val) * (Real.log b.val - Real.log a.val) =
      mobility a b * (Real.log b.val - Real.log a.val)^2 := by
  rw [sq, ← mul_assoc, mobility_flux]

/-- Auxiliary inequality for `sqrt_dissipation`, for positive x, y:
(x - y) ((x + y)(log x - log y) - 2 (x - y)) >= 0. The bracket vanishes at x = y and is
nondecreasing in x, so it is nonnegative for x >= y and nonpositive for x <= y; hence its
product with x - y is nonnegative. -/
private theorem log_aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (x - y) * ((x + y) * (Real.log x - Real.log y) - 2 * (x - y)) := by
  let f := fun t : ℝ => (t + y) * (Real.log t - Real.log y) - 2 * (t - y)
  -- derivative by the product and chain rules: f'(t) = log t - log y + (t + y)/t - 2,
  -- which is log t - log y - (1 - y/t); `field_simp` and `ring` match the two forms
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt f (Real.log t - Real.log y - (1 - y / t)) t := by
    have ht' := hasDerivAt_id' t
    have h := ((ht'.add_const y).mul ((Real.hasDerivAt_log ht.ne').sub_const (Real.log y))).sub
      ((ht'.sub_const y).const_mul 2)
    apply h.congr_deriv
    field_simp <;> ring
  -- the derivative is nonnegative on (0, infinity), so by the mean value theorem f is
  -- nondecreasing there
  have hmono : MonotoneOn f (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 < t := interior_subset ht
      rw [(hd t ht0).deriv]
      -- the elementary bound log u <= u - 1 at u = y/t gives log y - log t <= y/t - 1,
      -- i.e. log t - log y >= 1 - y/t, which is exactly f'(t) >= 0
      have hl := Real.log_le_sub_one_of_pos (div_pos hy ht0)
      rw [Real.log_div hy.ne' ht0.ne'] at hl
      linarith
  have hy0 : f y = 0 := by simp [f]
  change 0 ≤ (x - y) * f x
  rcases le_total y x with h | h
  · exact mul_nonneg (sub_nonneg.mpr h) (hy0 ▸ hmono hy hx h)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (hy0 ▸ hmono hx hy h)

/-- Square-root control by a dissipation term, including equal inputs:
4 (sqrt b - sqrt a)^2 <= (b - a)(log b - log a) for positive a, b.
For distinct inputs, put d = sqrt b - sqrt a and s = sqrt b + sqrt a; the flux identity
writes the right side as d^2 s^2 / L(a, b), and cancelling d^2 > 0 gives
L(a, b) <= s^2 / 4 = (A + G)/2, with A = (a + b)/2 and G = sqrt (a b). It lets the
entropy dissipation of a reversible pair dominate a squared difference of square roots. -/
theorem sqrt_dissipation (a b : GK.Pos) :
    4 * (Real.sqrt b.val - Real.sqrt a.val)^2 ≤
      (b.val - a.val) * (Real.log b.val - Real.log a.val) := by
  -- apply `log_aux` with x = sqrt b, y = sqrt a, and use log (sqrt u) = (log u)/2
  have h := log_aux (Real.sqrt_pos.2 b.property) (Real.sqrt_pos.2 a.property)
  rw [Real.log_sqrt b.property.le, Real.log_sqrt a.property.le] at h
  -- difference of squares: b - a = (sqrt b - sqrt a)(sqrt b + sqrt a)
  have he : b.val - a.val =
      (Real.sqrt b.val - Real.sqrt a.val) * (Real.sqrt b.val + Real.sqrt a.val) := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt b.property.le, Real.sq_sqrt a.property.le]
  rw [he]
  -- with d = sqrt b - sqrt a, s = sqrt b + sqrt a and D = log b - log a, h says
  -- 0 <= d (s D / 2 - 2 d); twice that expression is d s D - 4 d^2, the right side of the goal
  -- minus its left side, and `linarith` uses exactly this factor-of-two relation
  linarith only [h]

/-- A network of reversible pairs. Each pair i is counted with a nonnegative coefficient w i.
Multiplying `sqrt_dissipation` for pair i by w i and summing gives: four times the weighted sum
of squared square-root differences is at most the weighted sum of L(a_i, b_i) times the squared
log differences. -/
theorem network_dissipation {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (a b : ι → GK.Pos) (hw : ∀ i ∈ s, 0 ≤ w i) :
    4 * ∑ i ∈ s, w i * (Real.sqrt (b i).val - Real.sqrt (a i).val)^2 ≤
      ∑ i ∈ s, w i * (mobility (a i) (b i) *
        (Real.log (b i).val - Real.log (a i).val)^2) := by
  -- move the factor 4 inside the sum, then compare the two sums term by term
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  -- rewrite the right side with `flux_square`, then multiply `sqrt_dissipation` by w i >= 0
  rw [← flux_square, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (sqrt_dissipation (a i) (b i)) (hw i hi)

end Dissipation

section Regression
open GK.Fit
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- For fixed predictors x with positive spread S = sum (x_i - mean x)^2, the slope change is
the sum of (x_i - mean x)(z_i - y_i) divided by S. The means of z and y drop out because
sum (x_i - mean x) = 0. For constant x, Lean's division by zero gives both sides the value 0. -/
theorem slope_difference (x y z : ι → ℝ) :
    Fit.slope x z - Fit.slope x y =
      (∑ i, Fit.center x i * (z i - y i)) / spread x := by
  unfold Fit.slope
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  -- centered z - centered y = (z_i - y_i) - (mean z - mean y); the constant part is multiplied
  -- by the centered x values, which sum to zero (`sum_center`), so it vanishes
  calc
    _ = ∑ i, (Fit.center x i * (z i - y i) - Fit.center x i * (Fit.mean z - Fit.mean y)) := by
      apply sum_congr rfl
      intro i _
      unfold Fit.center
      ring
    _ = _ := by rw [sum_sub_distrib, ← Finset.sum_mul, sum_center, zero_mul, sub_zero]

/-- A deterministic error radius: the sum of |x_i - mean x| e_i divided by the spread
sum (x_i - mean x)^2, where e_i is the error budget of the i-th ordinate. It is meaningful
for nonconstant predictors and nonnegative budgets; for constant predictors Lean's division
convention gives 0. -/
def radius (x e : ι → ℝ) : ℝ :=
  (∑ i, |Fit.center x i| * e i) / spread x

/-- If every ordinate moves by at most its budget, |z_i - y_i| <= e_i, and the inputs are not all
equal (so the spread is positive), the slope moves by at most `radius x e`. This is the triangle
inequality applied to `slope_difference`. -/
theorem slope_error {x y z e : ι → ℝ} (hx : ∃ i j, x i ≠ x j)
    (he : ∀ i, |z i - y i| ≤ e i) :
    |Fit.slope x z - Fit.slope x y| ≤ radius x e := by
  -- |N / S| = |N| / |S|, and the spread S is positive, so |S| = S and dividing by S keeps the order
  have hp := spread_pos hx
  rw [slope_difference, abs_div, abs_of_pos hp, radius]
  apply div_le_div_of_nonneg_right _ hp.le
  -- write c_i = x_i - mean x; the triangle inequality bounds the absolute sum by the sum of
  -- |c_i| |z_i - y_i|, and each of these terms is at most |c_i| e_i
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)

/-- Sharp for simultaneous independent interval constraints, with no probability assumptions.
For nonnegative budgets e_i, add e_i to y_i where x_i >= mean x and subtract it where
x_i < mean x. Every ordinate moves by its full budget, its contribution to the numerator is
|x_i - mean x| e_i (at x_i = mean x the contribution is zero in either direction), and the
slope change equals `radius x e`; so the bound of `slope_error` cannot be lowered. -/
theorem radius_attained (x y e : ι → ℝ) (he : ∀ i, 0 ≤ e i) :
    ∃ z : ι → ℝ, (∀ i, |z i - y i| ≤ e i) ∧
      Fit.slope x z - Fit.slope x y = radius x e := by
  let z := fun i => y i + if 0 ≤ Fit.center x i then e i else -e i
  refine ⟨z, ?_, ?_⟩
  · intro i
    simp only [z, add_sub_cancel_left]
    split <;> simp [abs_of_nonneg (he i)]
  · rw [slope_difference, radius]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [z, add_sub_cancel_left]
    split
    · next h => rw [abs_of_nonneg h]
    · next h => rw [abs_of_neg (lt_of_not_ge h), neg_mul, mul_neg]

/-- The response in a power-law fit is log y. Let y_i and z_i be positive responses and suppose at
least two x_i differ. If |log (z_i / y_i)| <= e_i for every i, the slope of the logged responses
against x changes by at most `radius x e`. This is `slope_error` with log z - log y =
log (z / y). When x_i = log X_i, it bounds the change of the fitted exponent of Y = C X^beta. -/
theorem exponent_error {x e : ι → ℝ} (hx : ∃ i j, x i ≠ x j)
    (y z : ι → GK.Pos) (he : ∀ i, |Real.log ((z i).val / (y i).val)| ≤ e i) :
    |Fit.slope x (fun i => Real.log (z i).val) - Fit.slope x (fun i => Real.log (y i).val)| ≤
      radius x e := by
  apply slope_error hx
  intro i
  simpa only [Real.log_div (z i).property.ne' (y i).property.ne'] using he i

/-- On a grid of n + 1 equally spaced inputs with n >= 1 and step h != 0, the least-squares slope
lies in [l, u] if every adjacent difference quotient does. For log-log data this bounds the
fitted power-law exponent. The slope is a weighted average of the adjacent quotients with positive
weights (`slope_eq_weighted_trend`), and an average with positive weights stays inside the
interval. -/
theorem grid_slope_bounds {n : ℕ} (hn : 0 < n) (a : ℝ) {h : ℝ} (hh : h ≠ 0)
    (y : Fin (n + 1) → ℝ) {l u : ℝ}
    (hs : ∀ i : Fin n, (y i.succ - y i.castSucc) / h ∈ Set.Icc l u) :
    Fit.slope (grid n a h) y ∈ Set.Icc l u := by
  -- write the slope as (sum of weight times local slope) / (sum of weights), all weights > 0
  rw [slope_eq_weighted_trend hn a hh y]
  have hp := gapWeight_sum_pos hn
  constructor
  -- lower bound: each weight times local slope is at least weight times l; sum and divide
  · apply (le_div_iff₀ hp).2
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm l]
    exact mul_le_mul_of_nonneg_left (hs i).1 (gapWeight_pos i).le
  -- upper bound: the same argument with u
  · apply (div_le_iff₀ hp).2
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm u]
    exact mul_le_mul_of_nonneg_left (hs i).2 (gapWeight_pos i).le

end Regression

section Accumulation
open MeasureTheory
variable {a b : ℝ} {f g : ℝ → GK.Pos}

/-- Some interior point has an elasticity that gives the ratio of the change of t f(t) to the
integral of f on a truncated interval. Elasticity is the derivative of log f with respect to
log t, namely t f'(t) / f(t); the bigeometric derivative g(t) is its exponential. There is no
endpoint condition at zero. Hypotheses: 0 < a < b,
f positive and continuous on
[a, b], and f has bigeometric derivative g(t) at every t in (a, b). Conclusion: for some c
in (a, b), b f(b) - a f(a) = (1 + log g(c)) times the integral of f over [a, b]. Here
log g(t) = t f'(t) / f(t) is the elasticity of f. Idea: t f(t) has derivative (1 + log g) f,
and the integral of f has derivative f, so Cauchy's mean value theorem [WikiMVT2026] compares
their increments. -/
theorem accumulation_identity (ha : 0 < a) (hab : a < b)
    (hc : ContinuousOn (fun t => (f t).val) (Icc a b))
    (hd : ∀ t : GK.Pos, t.val ∈ Ioo a b →
      GK.HasD geometric geometric (onPos f) (g t.val) t) :
    ∃ c ∈ Ioo a b, b * (f b).val - a * (f a).val =
      (1 + Real.log (g c).val) * (∫ t in a..b, (f t).val) := by
  let W := fun t => (f t).val
  -- derivative of t W(t) is W + t W' = W (1 + log g), since W' = W log g / t
  have h₁ (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun t => t * W t) ((1 + Real.log (g x).val) * W x) x := by
    have xp := ha.trans hx.1
    -- bigeometric derivative g means classical derivative W' = W * (log g / x)
    have h : HasDerivAt W (W x * (Real.log (g x).val / x)) x :=
      GK.bigeometric_hasD_iff.mp (hd ⟨x,xp⟩ hx)
    -- since x > 0, x * (W * (log g / x)) = W * log g; adding W gives W * (1 + log g)
    apply ((hasDerivAt_id' x).mul h).congr_deriv
    field_simp <;> ring
  -- a function continuous on [a, b] is integrable there, and its running integral is continuous
  have hi : IntervalIntegrable W volume a b := hc.intervalIntegrable_of_Icc hab.le
  have h₂ : ContinuousOn (fun x => ∫ t in a..x, W t) (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  -- fundamental theorem of calculus: the running integral has derivative W at interior points
  have h₃ (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt (fun y => ∫ t in a..y, W t) (W x) x := by
    have h : GK.ContOn classical classical W a b := by
      change ContinuousOn W (uIcc a b)
      rw [uIcc_of_le hab.le]
      exact hc
    exact GK.firstFTC_interior (c := x) h hx.1 hx.2
  -- Cauchy's mean value theorem gives an interior c with (F b - F a) G'(c) = F'(c) (G b - G a),
  -- where F(t) = t W(t) and G(x) is the integral of W from a to x
  obtain ⟨c, hcab, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t => t * W t) _ hab ((continuousOn_id' _).mul hc) h₁
    (fun x => ∫ t in a..x, W t) W h₂ h₃
  -- G(a) = 0, so G(b) - G(a) is the whole integral
  rw [intervalIntegral.integral_same, sub_zero] at h
  refine ⟨c, hcab, ?_⟩
  -- W(c) > 0, so it suffices to multiply both sides of the goal by W(c) and use the cross-product
  -- identity from Cauchy's mean value theorem
  apply mul_right_cancel₀ (f c).property.ne'
  change (b * W b - a * W a) * W c = _ * W c
  rw [← h]
  unfold W
  ring

/-- If the negative elasticity is at most p < 1, this bound is independent of the cutoff a.
Precisely: if log g(t) >= -p on (a, b), with p < 1 (and the hypotheses of `accumulation_identity`),
the integral of f over [a, b] is at most b f(b) / (1 - p). For f(t) = t^(-p) the integral is exactly
(b f(b) - a f(a)) / (1 - p) and a f(a) = a^(1 - p) tends to 0 with a, so a bound independent
of a cannot be improved. -/
theorem subcritical_accumulation (ha : 0 < a) (hab : a < b)
    (hc : ContinuousOn (fun t => (f t).val) (Icc a b))
    (hd : ∀ t : GK.Pos, t.val ∈ Ioo a b →
      GK.HasD geometric geometric (onPos f) (g t.val) t)
    {p : ℝ} (hp : p < 1) (he : ∀ t ∈ Ioo a b, -p ≤ Real.log (g t).val) :
    (∫ t in a..b, (f t).val) ≤ b * (f b).val / (1-p) := by
  obtain ⟨c, hcab, h⟩ := accumulation_identity ha hab hc hd
  have hI : 0 ≤ ∫ t in a..b, (f t).val :=
    intervalIntegral.integral_nonneg hab.le (fun t _ => (f t).property.le)
  -- write I for the integral of f over [a, b]; want (1 - p) I <= b f(b).
  -- Since 1 + log g(c) >= 1 - p and I >= 0, (1 - p) I <= (1 + log g(c)) I
  -- = b f(b) - a f(a) <= b f(b), because a f(a) > 0; `linarith` combines these linear facts
  apply (le_div_iff₀ (sub_pos.mpr hp)).mpr
  linarith [mul_le_mul_of_nonneg_right (he c hcab) hI, mul_pos ha (f a).property]

end Accumulation

section Messages

/-- Shift a positive ratio by one to compute an independent-set message: for child odds x, the
reciprocal of 1 + x is the conditional probability that the child is unoccupied when the parent
is unoccupied. -/
def plusOne (x : GK.Pos) : GK.Pos := ⟨1 + x.val, add_pos one_pos x.property⟩

/-- Exact gain in log coordinates, extended to equal inputs: the quotient L(x, y) / L(1 + x, 1 + y)
of two logarithmic means. For x != y, by `gain_exact`, it is (log (1 + y) - log (1 + x)) /
(log y - log x). At x = y it equals x / (1 + x), the derivative of log (1 + exp t) at
t = log x. -/
def gain (x y : GK.Pos) := mobility x y / mobility (plusOne x) (plusOne y)

/-- The gain is positive, as a quotient of two positive means. -/
theorem gain_pos (x y : GK.Pos) : 0 < gain x y :=
  div_pos (mobility_pos _ _) (mobility_pos _ _)

/-- Exact identity: log (1 + y) - log (1 + x) = gain x y times (log y - log x). Both sides times
the mean L(1 + x, 1 + y) equal y - x, by `mobility_flux` for the pairs (x, y) and (1 + x, 1 + y). -/
theorem gain_exact (x y : GK.Pos) :
    Real.log (1 + y.val) - Real.log (1 + x.val) =
      gain x y * (Real.log y.val - Real.log x.val) := by
  apply mul_left_cancel₀ (mobility_pos (plusOne x) (plusOne y)).ne'
  change mobility (plusOne x) (plusOne y) *
    (Real.log (plusOne y).val - Real.log (plusOne x).val) = _
  rw [mobility_flux, gain, ← mul_assoc, mul_div_cancel₀ _ (mobility_pos _ _).ne', mobility_flux]
  simp [plusOne]

/-- For x < y <= m the gain is at most m / (1 + m). By the mean value theorem for
F(t) = log (1 + exp t) on [log x, log y], the gain is F'(t) = exp t / (1 + exp t) at some t with
exp t < y <= m, and u / (1 + u) is increasing for positive u (derivative 1 / (1 + u)^2). -/
private theorem gain_ordered {x y : GK.Pos} {m : ℝ}
    (hxy : x.val < y.val) (hm : y.val ≤ m) : gain x y ≤ m / (1 + m) := by
  -- a child with log ratio t contributes the term -F(t) to the outgoing log ratio, where
  -- F(t) = log (1 + exp t) and F' = exp t / (1 + exp t); we bound the change of F
  let F := fun t : ℝ => Real.log (1 + Real.exp t)
  have hd (t : ℝ) : HasDerivAt F (Real.exp t / (1 + Real.exp t)) t :=
    ((Real.hasDerivAt_exp t).const_add 1).log (by positivity)
  -- mean value theorem on [log x, log y]: some t has F'(t) = (F(log y) - F(log x)) / (log y - log x)
  have hlog := Real.log_lt_log x.property hxy
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope F hlog
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
  -- the slope of F over [log x, log y] is the gain, by `gain_exact`
  rw [(hd t).deriv] at he
  unfold F at he
  rw [Real.exp_log y.property, Real.exp_log x.property, gain_exact,
      mul_div_cancel_right₀ _ (sub_pos.mpr hlog).ne'] at he
  have hle := ((Real.lt_log_iff_exp_lt y.property).mp ht.2).le.trans hm
  rw [← he]
  -- exp t / (1 + exp t) <= m / (1 + m) after clearing positive denominators is exp t <= m
  apply (div_le_div_iff₀ (by positivity) (by linarith [y.property])).mpr
  linarith

/-- The logarithmic mean is symmetric. For distinct inputs, swapping them negates both numerator
and denominator of (y - x) / (log y - log x) and so preserves the quotient; on the diagonal both
means equal the common input. -/
theorem mobility_comm (x y : GK.Pos) : mobility x y = mobility y x := by
  by_cases h : x = y
  · subst y
    rfl
  rw [mobility, mobility, if_neg h, if_neg (Ne.symm h),
    Means.logarithmic_pair, Means.logarithmic_pair, ← neg_sub y.val x.val,
    ← neg_sub (Real.log y.val) (Real.log x.val), neg_div_neg_eq]

/-- If both inputs are at most m then the gain is at most m / (1 + m). Three cases: x < y is
`gain_ordered`; x = y gives x / (1 + x) <= m / (1 + m); x > y is the first case after swapping
the roles by the symmetry `mobility_comm`. -/
theorem gain_cap {x y : GK.Pos} {m : ℝ} (hx : x.val ≤ m) (hy : y.val ≤ m) :
    gain x y ≤ m / (1 + m) := by
  rcases lt_trichotomy x.val y.val with h | h | h
  · exact gain_ordered h hy
  · have e : x = y := Subtype.ext h
    subst y
    rw [gain, mobility_self, mobility_self]
    -- on the diagonal the numerator is L(x, x) = x and the denominator L(1 + x, 1 + x) = 1 + x;
    -- since x <= m, multiplying by the positive denominators gives x (1 + m) <= m (1 + x)
    change x.val / (1 + x.val) ≤ _
    apply (div_le_div_iff₀ (add_pos one_pos x.property) (by linarith [x.property])).mpr
    linarith
  -- x > y: swap the arguments of both means, which does not change the gain
  · rw [gain, mobility_comm x, mobility_comm (plusOne x)]
    exact gain_ordered h hx

variable {ι : Type*} [Fintype ι]

/-- Logarithm of the outgoing ratio for activity z and a finite family of child ratios. The
outgoing log odds are log z plus the logs of the probabilities 1 / (1 + x_i) that each child is
unoccupied when the parent is unoccupied. The rooted-tree product recursion appears in
[Weitz2006], eq. (1). -/
def logMessage (z : GK.Pos) (x : ι → GK.Pos) :=
  Real.log z.val - ∑ i, Real.log (1 + (x i).val)

/-- Log messages computed from two families of child ratios with the same bounds x_i, y_i <= m_i
differ by at most the sum of (m_i / (1 + m_i)) |log y_i - log x_i|. The common activity cancels.
In logMessage z x - logMessage z y, child i contributes gain(x_i, y_i) (log y_i - log x_i); the
triangle inequality and `gain_cap` bound the absolute difference. -/
theorem message_error (z : GK.Pos) (x y : ι → GK.Pos) (m : ι → ℝ)
    (hx : ∀ i, (x i).val ≤ m i) (hy : ∀ i, (y i).val ≤ m i) :
    |logMessage z x - logMessage z y| ≤
      ∑ i, (m i / (1 + m i)) * |Real.log (y i).val - Real.log (x i).val| := by
  unfold logMessage
  rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  -- triangle inequality, then write each child's absolute contribution as its positive gain
  -- times |log y_i - log x_i|
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  -- gain is positive, so |gain * d| = gain * |d|, and `gain_cap` bounds the gain
  rw [gain_exact, abs_mul, abs_of_pos (gain_pos _ _)]
  exact mul_le_mul_of_nonneg_right (gain_cap (hx i) (hy i)) (abs_nonneg _)

end Messages
end GK.Research
