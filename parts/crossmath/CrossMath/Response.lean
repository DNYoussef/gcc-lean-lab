import CrossMath.Dominance

/-!
# Curvature in logarithmic coordinates

For a finite mixture with positive coefficients, the slope is the
size-weighted exponent. Its derivative in log frequency is the variance
with the same weights. This gives strictness without asymptotic analysis.
-/
noncomputable section
namespace CrossMath.Response
open GK Real Finset Filter Topology Dominance
variable {ι : Type*} (s : Finset ι) (c p : ι → ℝ)

def w (t : ℝ) (i : ι) := exp (c i + p i*t)
def total (t : ℝ) := ∑ i ∈ s, w c p t i
def first (t : ℝ) := ∑ i ∈ s, w c p t i * p i
def second (t : ℝ) := ∑ i ∈ s, w c p t i * p i ^ 2
def slope (t : ℝ) := first s c p t / total s c p t
def variance (t : ℝ) :=
  (∑ i ∈ s, w c p t i * (p i - slope s c p t)^2) / total s c p t

variable {s}

theorem total_pos (hs : s.Nonempty) (t : ℝ) : 0 < total s c p t :=
  sum_pos (fun _ _ => exp_pos _) hs

theorem decoded (hs : s.Nonempty) (t : ℝ) :
    log (D geometric geometric (mixture hs c p) (geometric t)).val = slope s c p t := by
  rw [(mixture_hasD hs c p _).D_eq, geometric_apply, log_exp]
  simp only [Means.weighted, classical_apply, classical_symm, term, geometric_apply,
    log_exp, slope, first, total, w]

theorem w_deriv (t : ℝ) (i : ι) :
    HasDerivAt (fun x => w c p x i) (w c p t i * p i) t := by
  simpa [w] using (((hasDerivAt_id' t).const_mul (p i)).const_add (c i)).exp

theorem total_deriv (s : Finset ι) (t : ℝ) :
    HasDerivAt (total s c p) (first s c p t) t :=
  HasDerivAt.fun_sum fun i _ => w_deriv c p t i

theorem first_deriv (s : Finset ι) (t : ℝ) :
    HasDerivAt (first s c p) (second s c p t) t := by
  have h (i : ι) (_hi : i ∈ s) :
      HasDerivAt (fun x => w c p x i * p i) (w c p t i * p i^2) t := by
    simpa only [sq,mul_assoc] using (w_deriv c p t i).mul_const (p i)
  exact HasDerivAt.fun_sum h

theorem expansion (s : Finset ι) (t m : ℝ) :
    (∑ i ∈ s, w c p t i * (p i - m)^2) =
      second s c p t - 2*m*first s c p t + m^2*total s c p t := by
  simp only [first, second, total, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem response (hs : s.Nonempty) (t : ℝ) :
    HasDerivAt (slope s c p) (variance s c p t) t := by
  have h := (total_pos c p hs t).ne'
  apply ((first_deriv c p s t).div (total_deriv c p s t) h).congr_deriv
  rw [variance, expansion, slope]
  field_simp <;> ring

theorem decoded_response (hs : s.Nonempty) (t : ℝ) :
    HasDerivAt (fun z => log (D geometric geometric (mixture hs c p) (geometric z)).val)
      (variance s c p t) t := by
  simp_rw [decoded c p hs]
  exact response c p hs t

theorem nonneg (hs : s.Nonempty) (t : ℝ) : 0 ≤ variance s c p t :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (sq_nonneg _))
    (total_pos c p hs t).le

theorem zero_iff (hs : s.Nonempty) (t : ℝ) :
    variance s c p t = 0 ↔ ∀ i ∈ s, p i = slope s c p t := by
  rw [variance, div_eq_zero_iff, or_iff_left (total_pos c p hs t).ne',
    sum_eq_zero_iff_of_nonneg (s := s) (f := fun i => w c p t i * (p i - slope s c p t)^2) (fun _ _ => mul_nonneg (exp_pos _).le (sq_nonneg _))]
  simp [w, sub_eq_zero]

theorem strict (hs : s.Nonempty) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hne : p i ≠ p j) :
    StrictMono (slope s c p) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(response c p hs t).deriv]
  apply lt_of_le_of_ne (nonneg c p hs t)
  intro h
  have h0 := (zero_iff c p hs t).mp h.symm
  exact hne ((h0 i hi).trans (h0 j hj).symm)

/-- One constant derivative value is possible on the whole scale
exactly when every summand already has that exponent. -/
theorem constant_iff (hs : s.Nonempty) (k : ℝ) :
    (∀ a, HasD geometric geometric (mixture hs c p) (geometric k) a) ↔
      ∀ i ∈ s, p i = k := by
  constructor
  · intro h
    have e : slope s c p = fun _ => k := by
      funext t
      rw [← decoded c p hs, (h _).D_eq, geometric_apply, log_exp]
    have hv := response c p hs 0
    rw [e] at hv
    have h0 := (zero_iff c p hs 0).mp (hv.unique (hasDerivAt_const _ _))
    simpa only [e] using h0
  · intro h a
    rw [← show Means.weighted classical s (fun i => term (c i) (p i) a) p = k by
      have hp : (∑ i ∈ s, term (c i) (p i) a) ≠ 0 :=
        (sum_pos (fun i _ => exp_pos _) hs).ne'
      simp only [Means.weighted, classical_apply, classical_symm]
      rw [div_eq_iff hp, mul_sum]
      exact sum_congr rfl fun i hi => by rw [h i hi, mul_comm]]
    exact mixture_hasD hs c p a

theorem shell_response (t : ℝ) :
    HasDerivAt (fun z => Frequency.elasticity (exp z))
      (Frequency.elasticity (exp t) * (2 - Frequency.elasticity (exp t))) t := by
  have e : (fun z => Frequency.elasticity (exp z)) = slope univ offsets powers := by
    funext z
    rw [← decoded offsets powers univ_nonempty, ← shell_as_mixture,
      Frequency.shell_decoded, geometric_apply]
  rw [e]
  rw [show Frequency.elasticity (exp t) = slope univ offsets powers t from congrFun e t]
  apply (response offsets powers univ_nonempty t).congr_deriv
  have h : second univ offsets powers t = 2 * first univ offsets powers t := by
    simp only [second, first, Fintype.sum_bool, powers]
    norm_num
    ring
  have ht := (total_pos offsets powers univ_nonempty t).ne'
  rw [variance, expansion, h, slope]
  generalize total univ offsets powers t = z at ht ⊢
  field_simp <;> ring

end CrossMath.Response
