import CrossMath.Dominance

/-!
# Curvature in logarithmic coordinates

For a finite mixture with positive coefficients, the slope is the
size-weighted exponent. Its derivative in log frequency is the variance
with the same weights. This gives strictness without asymptotic analysis.

A term twice as large contributes twice the weight to the mean power. Raising log frequency
shifts weight toward larger powers. For a nonempty finite sum, `response` says how fast the mean
moves. The rate is the variance, so two distinct powers suffice for a strictly increasing slope.

This is the scalar case of [WainwrightJordan2008], Proposition 3.1. Use the powers as the
statistic and the exponentials of the offsets as base masses. Here `decoded_response` transports
the identity to the geometric derivative. The shell calculation uses just the powers zero and
two.

References
[WainwrightJordan2008] M. J. Wainwright and M. I. Jordan, Graphical Models, Exponential
Families, and Variational Inference, Foundations and Trends in Machine Learning 1, 2008,
doi:10.1561/2200000001.
-/
noncomputable section
namespace CrossMath.Response
open GK Real Finset Filter Topology Dominance
variable {ι : Type*} (s : Finset ι) (c p : ι → ℝ)

/-- Positive contribution at log frequency t. The offset is the log coefficient. -/
def w (t : ℝ) (i : ι) := exp (c i + p i*t)
/-- Normalizing sum of all contributions. -/
def total (t : ℝ) := ∑ i ∈ s, w c p t i
/-- First moment of the powers before dividing by the total. -/
def first (t : ℝ) := ∑ i ∈ s, w c p t i * p i
/-- Second moment of the powers before dividing by the total. -/
def second (t : ℝ) := ∑ i ∈ s, w c p t i * p i ^ 2
/-- Mean power using the current relative contributions as weights. -/
def slope (t : ℝ) := first s c p t / total s c p t
/-- Weighted mean squared distance of the powers from their current mean. -/
def variance (t : ℝ) :=
  (∑ i ∈ s, w c p t i * (p i - slope s c p t)^2) / total s c p t

variable {s}

/-- A nonempty support gives a strictly positive normalizer at every real parameter. -/
theorem total_pos (hs : s.Nonempty) (t : ℝ) : 0 < total s c p t :=
  sum_pos (fun _ _ => exp_pos _) hs

/-- Taking the logarithm of the geometric derivative recovers the mean power. -/
theorem decoded (hs : s.Nonempty) (t : ℝ) :
    log (D geometric geometric (mixture hs c p) (geometric t)).val = slope s c p t := by
  -- Use the derivative formula for the mixture before expanding the weighted mean.
  rw [(mixture_hasD hs c p _).D_eq, geometric_apply, log_exp]
  simp only [Means.weighted, classical_apply, classical_symm, term, geometric_apply,
    log_exp, slope, first, total, w]

/-- Differentiation multiplies one contribution by its own power. -/
theorem w_deriv (t : ℝ) (i : ι) :
    HasDerivAt (fun x => w c p x i) (w c p t i * p i) t := by
  simpa [w] using (((hasDerivAt_id' t).const_mul (p i)).const_add (c i)).exp

/-- The derivative of the normalizer is the unnormalized first moment. -/
theorem total_deriv (s : Finset ι) (t : ℝ) :
    HasDerivAt (total s c p) (first s c p t) t :=
  HasDerivAt.fun_sum fun i _ => w_deriv c p t i

/-- The next derivative introduces a second factor of the power. -/
theorem first_deriv (s : Finset ι) (t : ℝ) :
    HasDerivAt (first s c p) (second s c p t) t := by
  -- Keep the exponent fixed while differentiating each weighted contribution.
  have h (i : ι) (_hi : i ∈ s) :
      HasDerivAt (fun x => w c p x i * p i) (w c p t i * p i^2) t := by
    simpa only [sq,mul_assoc] using (w_deriv c p t i).mul_const (p i)
  exact HasDerivAt.fun_sum h

/-- Expand the weighted squared distance about any center into three raw sums. -/
theorem expansion (s : Finset ι) (t m : ℝ) :
    (∑ i ∈ s, w c p t i * (p i - m)^2) =
      second s c p t - 2*m*first s c p t + m^2*total s c p t := by
  -- Distribute the common factors into the sums so a scalar identity suffices.
  simp only [first, second, total, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- The slope changes at a rate equal to the variance under the current weights. -/
theorem response (hs : s.Nonempty) (t : ℝ) :
    HasDerivAt (slope s c p) (variance s c p t) t := by
  -- Positivity permits division even when the first moment is zero.
  have h := (total_pos c p hs t).ne'
  apply ((first_deriv c p s t).div (total_deriv c p s t) h).congr_deriv
  -- Center at the current mean. The quotient rule then has the variance numerator.
  rw [variance, expansion, slope]
  field_simp <;> ring

/-- The same rate applies after decoding the derivative of the original mixture. -/
theorem decoded_response (hs : s.Nonempty) (t : ℝ) :
    HasDerivAt (fun z => log (D geometric geometric (mixture hs c p) (geometric z)).val)
      (variance s c p t) t := by
  simp_rw [decoded c p hs]
  exact response c p hs t

/-- Positive weights and squared deviations make the rate nonnegative. -/
theorem nonneg (hs : s.Nonempty) (t : ℝ) : 0 ≤ variance s c p t :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (sq_nonneg _))
    (total_pos c p hs t).le

/-- The variance vanishes precisely when each active power equals the current mean. -/
theorem zero_iff (hs : s.Nonempty) (t : ℝ) :
    variance s c p t = 0 ↔ ∀ i ∈ s, p i = slope s c p t := by
  -- A finite sum of nonnegative terms vanishes exactly when every term vanishes.
  rw [variance, div_eq_zero_iff, or_iff_left (total_pos c p hs t).ne',
    sum_eq_zero_iff_of_nonneg (s := s) (f := fun i => w c p t i * (p i - slope s c p t)^2) (fun _ _ => mul_nonneg (exp_pos _).le (sq_nonneg _))]
  simp [w, sub_eq_zero]

/-- Two different powers in the sum force the slope to increase strictly on the whole real line. -/
theorem strict (hs : s.Nonempty) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hne : p i ≠ p j) :
    StrictMono (slope s c p) := by
  -- It suffices to show strict positivity at every parameter.
  apply strictMono_of_deriv_pos
  intro t
  rw [(response c p hs t).deriv]
  apply lt_of_le_of_ne (nonneg c p hs t)
  intro h
  -- Zero variance would identify the two specified powers through the same mean.
  have h0 := (zero_iff c p hs t).mp h.symm
  exact hne ((h0 i hi).trans (h0 j hj).symm)

/-- One constant derivative value is possible on the whole scale
exactly when every summand already has that exponent. -/
theorem constant_iff (hs : s.Nonempty) (k : ℝ) :
    (∀ a, HasD geometric geometric (mixture hs c p) (geometric k) a) ↔
      ∀ i ∈ s, p i = k := by
  constructor
  · intro h
    -- Decode the constant derivative on every log input to get a constant slope.
    have e : slope s c p = fun _ => k := by
      funext t
      rw [← decoded c p hs, (h _).D_eq, geometric_apply, log_exp]
    -- One point with zero variance already determines every power.
    have hv := response c p hs 0
    rw [e] at hv
    have h0 := (zero_iff c p hs 0).mp (hv.unique (hasDerivAt_const _ _))
    simpa only [e] using h0
  · intro h a
    -- Conversely, averaging a common power leaves it unchanged.
    rw [← show Means.weighted classical s (fun i => term (c i) (p i) a) p = k by
      have hp : (∑ i ∈ s, term (c i) (p i) a) ≠ 0 :=
        (sum_pos (fun i _ => exp_pos _) hs).ne'
      simp only [Means.weighted, classical_apply, classical_symm]
      rw [div_eq_iff hp, mul_sum]
      exact sum_congr rfl fun i hi => by rw [h i hi, mul_comm]]
    exact mixture_hasD hs c p a

/-- The rate for the shell polynomial is the elasticity multiplied by its distance below two. -/
theorem shell_response (t : ℝ) :
    HasDerivAt (fun z => Frequency.elasticity (exp z))
      (Frequency.elasticity (exp t) * (2 - Frequency.elasticity (exp t))) t := by
  -- Identify the shell elasticity with the two-term mean as a function of log radius.
  have e : (fun z => Frequency.elasticity (exp z)) = slope univ offsets powers := by
    funext z
    rw [← decoded offsets powers univ_nonempty, ← shell_as_mixture,
      Frequency.shell_decoded, geometric_apply]
  rw [e]
  rw [show Frequency.elasticity (exp t) = slope univ offsets powers t from congrFun e t]
  apply (response offsets powers univ_nonempty t).congr_deriv
  -- Each power squares to twice itself, so the second moment reduces to the first.
  have h : second univ offsets powers t = 2 * first univ offsets powers t := by
    simp only [second, first, Fintype.sum_bool, powers]
    norm_num
    ring
  have ht := (total_pos offsets powers univ_nonempty t).ne'
  -- Substitute this identity before dividing by the common total.
  rw [variance, expansion, h, slope]
  generalize total univ offsets powers t = z at ht ⊢
  field_simp <;> ring

end CrossMath.Response
