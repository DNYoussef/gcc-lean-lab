import GrossmanKatz
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Fractional integration and differentiation with a finite left base point

The real order `r` in `rlIntegral a r f x` is positive, with `a ≤ x`.
Use `Admissible a r f x` to certify convergence. The operator is a total
Mathlib interval integral, so its value alone cannot certify convergence.

The proof of the semigroup law first evaluates the two-kernel convolution by
Euler's beta integral. It then checks absolute integrability on the triangle
and applies Fubini. The Riemann–Liouville and Caputo derivatives here use
the first-order branch, with orders strictly between zero and one.

## Starting points

* `semigroup` uses just one integrability test at the summed order.
  `Admissible.inner_ae` and `Admissible.iterate` certify the two integrals.
* `hasRLDerivative_integral` gives a local derivative certificate.
  `integral_rlDerivative_trace` identifies the boundary correction for
  singular inputs whose complementary primitive has a regular extension.
* `integral_uniform` removes the moving singularity by a power substitution.
  `tendsto_order_zero` takes the limit through positive orders for x > a.
  This limit gives the identity even though direct substitution at order
  zero in the gamma formula does not.
* `onScale` transfers the integral to Grossman–Katz coordinates, including
  `onScale_geometric` and `onScale_hadamard`. The latter uses
  `log_substitution`, which proves equivalence of the integrability tests.
-/

noncomputable section

open Set MeasureTheory Filter Topology

namespace GK.Fractional

variable {a x r s : ℝ} {f g : ℝ → ℝ}

/-- The normalized power kernel. Only nonnegative lags are used.
At a singular endpoint the value assigned by real powers is immaterial. -/
def kernel (r t : ℝ) := t ^ (r-1) / Real.Gamma r

/-- Left Riemann–Liouville integral, including the factor `1 / Γ(r)`. -/
def rlIntegral (a r : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in a..x, kernel r (x-t) * f t

/-- Integrability of the complete integrand at the requested evaluation point. -/
def Admissible (a r : ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  IntervalIntegrable (fun t => kernel r (x-t) * f t) volume a x

theorem kernel_pos (hr : 0 < r) (hx : 0 < x) : 0 < kernel r x :=
  div_pos (Real.rpow_pos_of_pos hx _) (Real.Gamma_pos_of_pos hr)

theorem kernel_nonneg (hr : 0 < r) (hx : 0 ≤ x) : 0 ≤ kernel r x :=
  div_nonneg (Real.rpow_nonneg hx _) (Real.Gamma_pos_of_pos hr).le

theorem measurable_kernel (r : ℝ) : Measurable (kernel r) :=
  (measurable_id'.pow_const (r-1)).div_const (Real.Gamma r)

@[simp] theorem kernel_one (x : ℝ) : kernel 1 x = 1 := by simp [kernel]

theorem kernel_integrable (hr : 0 < r) (u v : ℝ) :
    IntervalIntegrable (kernel r) volume u v :=
  (intervalIntegral.intervalIntegrable_rpow' (r := r-1) (by linarith)).div_const _

theorem admissible_of_continuousOn (hr : 0 < r) (hx : a ≤ x) (hf : ContinuousOn f (Icc a x)) :
    Admissible a r f x := by
  have h : IntervalIntegrable (fun t => kernel r (x-t)) volume a x := by
    simpa using (kernel_integrable hr (x-a) 0).comp_sub_left x
  exact h.mul_continuousOn (by rwa [uIcc_of_le hx])

theorem integral_add (hf : Admissible a r f x) (hg : Admissible a r g x) :
    rlIntegral a r (fun u => f u + g u) x = rlIntegral a r f x + rlIntegral a r g x := by
  simp only [rlIntegral, mul_add]
  exact intervalIntegral.integral_add hf hg

theorem integral_const_mul (a r c x : ℝ) (f : ℝ → ℝ) :
    rlIntegral a r (fun u => c * f u) x = c * rlIntegral a r f x := by
  simp only [rlIntegral, mul_left_comm (kernel r _) c, intervalIntegral.integral_const_mul]

@[simp] theorem integral_base (a r : ℝ) (f : ℝ → ℝ) : rlIntegral a r f a = 0 := by
  simp [rlIntegral]

@[simp] theorem integral_one (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rlIntegral a 1 f x = ∫ t in a..x, f t := by simp [rlIntegral]

/-- The real scaled beta identity, obtained by restriction of the complex theorem. -/
theorem scaled_beta (hr : 0 < r) (hs : 0 < s) (hx : 0 < x) :
    (∫ t in (0:ℝ)..x, t ^ (r-1) * (x-t) ^ (s-1)) =
      x ^ (r+s-1) * (Real.Gamma r * Real.Gamma s / Real.Gamma (r+s)) := by
  have hb : Complex.betaIntegral r s = (↑(Real.Gamma r * Real.Gamma s / Real.Gamma (r+s)) : ℂ) := by
    rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.mpr
      (Real.Gamma_pos_of_pos (add_pos hr hs)).ne'), mul_comm, Complex.ofReal_mul,
      ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, Complex.ofReal_add]
    exact (Complex.Gamma_mul_Gamma_eq_betaIntegral (by simpa using hr) (by simpa using hs)).symm
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_mul, Complex.ofReal_cpow hx.le,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one, ← hb,
    ← Complex.betaIntegral_scaled _ _ hx]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hx.le] at ht
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1, Complex.ofReal_cpow (sub_nonneg.mpr ht.2)]
  push_cast
  rfl

/-- Composition of two normalized kernels, at distinct endpoints. -/
theorem kernel_convolution (hr : 0 < r) (hs : 0 < s) (hax : a < x) :
    (∫ t in a..x, kernel r (t-a) * kernel s (x-t)) = kernel (r+s) (x-a) := by
  have hsft := intervalIntegral.integral_comp_sub_right (a := a) (b := x)
    (fun u => u ^ (r-1) * (x-a-u) ^ (s-1)) a
  simp only [sub_self, sub_sub_sub_cancel_right] at hsft
  rw [scaled_beta hr hs (sub_pos.mpr hax)] at hsft
  unfold kernel
  simp only [div_mul_div_comm, intervalIntegral.integral_div, hsft]
  field_simp [(Real.Gamma_pos_of_pos hr).ne', (Real.Gamma_pos_of_pos hs).ne'] <;> ring

theorem kernel_convolution_integrable (hr : 0 < r) (hs : 0 < s) (hax : a < x) :
    IntervalIntegrable (fun t => kernel r (t-a) * kernel s (x-t)) volume a x := by
  apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
  rw [kernel_convolution hr hs hax]
  exact (kernel_pos (add_pos hr hs) (sub_pos.mpr hax)).ne'

theorem integral_kernel (hr : 0 < r) (hs : 0 < s) (hax : a < x) :
    rlIntegral a r (fun t => kernel s (t-a)) x = kernel (r+s) (x-a) := by
  rw [rlIntegral, add_comm r s, ← kernel_convolution hs hr hax]
  apply intervalIntegral.integral_congr
  exact fun t _ => mul_comm _ _

section Fubini

private def tri (r s x : ℝ) (f : ℝ → ℝ) (t u : ℝ) :=
  if t < u then kernel s (u-t) * kernel r (x-u) * f t else 0

private theorem tri_row (r s x t : ℝ) (f : ℝ → ℝ) : tri r s x f t =
    (Ioi t).indicator (fun u => kernel s (u-t) * kernel r (x-u) * f t) := by
  funext u
  simp only [tri, Set.indicator, mem_Ioi]

private theorem tri_col (r s x u : ℝ) (f : ℝ → ℝ) : (fun t => tri r s x f t u) =
    (Iio u).indicator (fun t => kernel r (x-u) * (kernel s (u-t) * f t)) := by
  funext t
  simp only [tri, Set.indicator, mem_Iio]
  split
  · ring
  · rfl

private theorem tri_integrable_row (hr : 0 < r) (hs : 0 < s) {t : ℝ}
    (ht : t ∈ Ioo a x) : Integrable (tri r s x f t) (volume.restrict (Ioc a x)) := by
  rw [tri_row, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi, inter_comm, Ioc_inter_Ioi, max_eq_right ht.1.le]
  exact ((kernel_convolution_integrable hs hr ht.2).mul_const (f t)).1

private theorem tri_integral_row (hr : 0 < r) (hs : 0 < s) {t : ℝ}
    (ht : t ∈ Ioo a x) :
    (∫ u in Ioc a x, tri r s x f t u) = kernel (r+s) (x-t) * f t := by
  rw [tri_row, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_comm, Ioc_inter_Ioi, max_eq_right ht.1.le, ← intervalIntegral.integral_of_le ht.2.le,
    intervalIntegral.integral_mul_const, kernel_convolution hs hr ht.2, add_comm s r]

private theorem tri_integral_col {u : ℝ} (hu : u ∈ Ioc a x) :
    (∫ t in Ioc a x, tri r s x f t u) = kernel r (x-u) * rlIntegral a s f u := by
  have he : Iio u ∩ Ioc a x = Ioo a u := by
    ext y
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hu.2⟩⟩
  rw [tri_col, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    he, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hu.1.le,
    intervalIntegral.integral_const_mul]
  rfl

private theorem interior_ae (a x : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ioc a x), t ∈ Ioo a x := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

private theorem tri_integrable (hr : 0 < r) (hs : 0 < s)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioc a x)))
    (hf : Admissible a (r+s) f x) :
    Integrable (Function.uncurry (tri r s x f))
      ((volume.restrict (Ioc a x)).prod (volume.restrict (Ioc a x))) := by
  have hk : Measurable (fun p : ℝ × ℝ => kernel s (p.2-p.1) * kernel r (x-p.2)) :=
    ((measurable_kernel s).comp (measurable_snd.sub measurable_fst)).mul
      ((measurable_kernel r).comp (measurable_const.sub measurable_snd))
  have htri : AEStronglyMeasurable (Function.uncurry (tri r s x f))
      ((volume.restrict (Ioc a x)).prod (volume.restrict (Ioc a x))) := by
    have he : Function.uncurry (tri r s x f) =
        {p : ℝ × ℝ | p.1 < p.2}.indicator
        ((fun p => kernel s (p.2-p.1) * kernel r (x-p.2)) * fun p => f p.1) := by
      funext p
      simp only [Function.uncurry, tri, Set.indicator, Set.mem_setOf_eq, Pi.mul_apply]
    rw [he]
    exact (hk.aestronglyMeasurable.mul hm.comp_fst).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  refine (integrable_prod_iff htri).mpr ⟨(interior_ae _ _).mono
    (fun _ ht => tri_integrable_row hr hs ht), hf.1.norm.congr ?_⟩
  filter_upwards [interior_ae a x] with t ht
  change ‖kernel (r+s) (x-t) * f t‖ = ∫ u in Ioc a x, ‖tri r s x f t u‖
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg
      (kernel_nonneg (add_pos hr hs) (sub_nonneg.mpr ht.2.le)),
    ← tri_integral_row (f := fun t => ‖f t‖) hr hs ht]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  dsimp only [tri]
  split
  · next h =>
      rw [norm_mul, Real.norm_eq_abs (kernel s (u-t) * kernel r (x-u)), abs_of_nonneg (mul_nonneg
        (kernel_nonneg hs (sub_nonneg.mpr h.le))
        (kernel_nonneg hr (sub_nonneg.mpr hu.2)))]
  · exact norm_zero.symm

end Fubini

/-- The product is measurable, and the kernel is positive off the upper endpoint. -/
theorem Admissible.aestronglyMeasurable (hf : Admissible a r f x) (hr : 0 < r) :
    AEStronglyMeasurable f (volume.restrict (Ioc a x)) := by
  have h : Measurable (fun u : ℝ => kernel r (x-u)) :=
    (measurable_kernel r).comp (measurable_const.sub measurable_id')
  refine (hf.1.aestronglyMeasurable.aemeasurable.div h.aemeasurable).aestronglyMeasurable.congr ?_
  filter_upwards [interior_ae a x] with t ht
  exact mul_div_cancel_left₀ _ (kernel_pos hr (sub_pos.mpr ht.2)).ne'

/-- The inner integral in the semigroup formula converges almost everywhere.
No assumption of boundedness or continuity is needed. -/
theorem Admissible.inner_ae (hf : Admissible a (r+s) f x) (hr : 0 < r) (hs : 0 < s) :
    ∀ᵐ u ∂volume.restrict (Ioc a x), Admissible a s f u := by
  have h := tri_integrable hr hs (hf.aestronglyMeasurable (add_pos hr hs)) hf
  filter_upwards [interior_ae a x, h.prod_left_ae] with u hu hi
  have he : Iio u ∩ Ioc a x = Ioo a u := by
    ext y
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hu.2.le⟩⟩
  change Integrable (fun t => tri r s x f t u) _ at hi
  rw [tri_col, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio, he, Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hi
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1.le).mpr
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
    (kernel_pos hr (sub_pos.mpr hu.2)).ne') (fun t => kernel s (u-t) * f t)).mp hi

/-- A positive fractional order below one maps interval-integrable functions to
functions defined by convergent integrals at almost every intermediate point. -/
theorem admissible_ae (hr : r ∈ Ioo (0:ℝ) 1) (hf : IntervalIntegrable f volume a x) :
    ∀ᵐ u ∂volume.restrict (Ioc a x), Admissible a r f u := by
  have h : Admissible a (1-r+r) f x := by
    simpa only [Admissible, sub_add_cancel, kernel_one, one_mul] using hf
  exact h.inner_ae (sub_pos.mpr hr.2) hr.1

/-- A single absolute convergence hypothesis for order `r+s` suffices to
obtain outer integrability of the iterated integral. -/
theorem Admissible.iterate (hf : Admissible a (r+s) f x) (hr : 0 < r) (hs : 0 < s) (hx : a ≤ x) :
    Admissible a r (rlIntegral a s f) x := by
  have h := tri_integrable hr hs (hf.aestronglyMeasurable (add_pos hr hs)) hf
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
  exact h.integral_prod_right.congr ((ae_restrict_mem measurableSet_Ioc).mono
    (fun u hu => tri_integral_col hu))

/-- Pointwise semigroup law at every point of absolute convergence for order `r+s`.
The Fubini argument controls possible singularities at both ends. -/
theorem semigroup (hr : 0 < r) (hs : 0 < s) (hx : a ≤ x)
    (hf : Admissible a (r+s) f x) :
    rlIntegral a r (rlIntegral a s f) x = rlIntegral a (r+s) f x := by
  have h := tri_integrable hr hs (hf.aestronglyMeasurable (add_pos hr hs)) hf
  simp only [rlIntegral, intervalIntegral.integral_of_le hx]
  exact (integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono
    (fun _ hu => (tri_integral_col hu).symm))).trans <|
      (integral_integral_swap h).symm.trans <|
        integral_congr_ae ((interior_ae a x).mono fun _ ht => tri_integral_row hr hs ht)

theorem semigroup_continuousOn (hr : 0 < r) (hs : 0 < s) (hx : a ≤ x)
    (hf : ContinuousOn f (Icc a x)) :
    rlIntegral a r (rlIntegral a s f) x = rlIntegral a (r+s) f x :=
  semigroup hr hs hx (admissible_of_continuousOn (add_pos hr hs) hx hf)

/-- Two half-integrations equal ordinary integration even for merely integrable data. -/
theorem half_twice (hx : a ≤ x) (hf : IntervalIntegrable f volume a x) :
    rlIntegral a (1/2) (rlIntegral a (1/2) f) x = ∫ t in a..x, f t := by
  have he : (1:ℝ)/2 + 1/2 = 1 := by norm_num
  rw [semigroup (by norm_num) (by norm_num) hx, he, integral_one]
  simpa only [he, Admissible, kernel_one, one_mul] using hf

/-- The integral of a power based at a, for any exponent strictly greater than -1. -/
theorem integral_power {p : ℝ} (hr : 0 < r) (hp : -1 < p) (hx : a < x) :
    rlIntegral a r (fun t => (t-a)^p) x =
      Real.Gamma (p+1) / Real.Gamma (p+r+1) * (x-a)^(p+r) := by
  have hp' : 0 < p+1 := by linarith
  have he : (fun t : ℝ => (t-a)^p) = fun t => Real.Gamma (p+1) * kernel (p+1) (t-a) := by
    funext t
    rw [kernel, add_sub_cancel_right, mul_div_cancel₀ _ (Real.Gamma_pos_of_pos hp').ne']
  rw [he, integral_const_mul, integral_kernel hr hp' hx, kernel,
      show r+(p+1) = p+r+1 by ring, add_sub_cancel_right]
  ring

theorem admissible_power {p : ℝ} (hr : 0 < r) (hp : -1 < p) (hx : a < x) :
    Admissible a r (fun t => (t-a)^p) x := by
  apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
  rw [← rlIntegral, integral_power hr hp hx]
  exact (mul_pos (div_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (by linarith))) (Real.rpow_pos_of_pos (by linarith) _)).ne'

theorem integral_const (c : ℝ) (hr : 0 < r) (hx : a < x) :
    rlIntegral a r (fun _ => c) x = c * ((x-a)^r / Real.Gamma (r+1)) := by
  have h : (fun _ : ℝ => c) = fun t => c * (t-a)^(0:ℝ) := by simp
  rw [h, integral_const_mul, integral_power hr (by norm_num) hx]
  simp only [zero_add, Real.Gamma_one]
  ring

section Continuity

variable {b : ℝ}

theorem integral_mono (hr : 0 < r) (hx : a ≤ x) (hf : Admissible a r f x)
    (hg : Admissible a r g x) (h : ∀ t ∈ Icc a x, f t ≤ g t) :
    rlIntegral a r f x ≤ rlIntegral a r g x :=
  intervalIntegral.integral_mono_on hx hf hg fun t ht =>
    mul_le_mul_of_nonneg_left (h t ht) (kernel_nonneg hr (sub_nonneg.mpr ht.2))

/-- Supremum bound, attained by positive constants. -/
theorem abs_integral_le {M : ℝ} (hr : 0 < r) (hx : a < x) (hf : Admissible a r f x)
    (h : ∀ t ∈ Icc a x, |f t| ≤ M) :
    |rlIntegral a r f x| ≤ M * ((x-a)^r / Real.Gamma (r+1)) := by
  have hc (c : ℝ) : Admissible a r (fun _ => c) x :=
    admissible_of_continuousOn hr hx.le continuousOn_const
  apply abs_le.mpr
  constructor
  · rw [← neg_mul, ← integral_const _ hr hx]
    exact integral_mono hr hx.le (hc _) hf (fun t ht => (abs_le.mp (h t ht)).1)
  · rw [← integral_const _ hr hx]
    exact integral_mono hr hx.le hf (hc _) (fun t ht => (abs_le.mp (h t ht)).2)

/-- Transform to a fixed interval, so the only singular kernel never moves. -/
theorem integral_rescale (hr : 0 < r) (hx : a ≤ x) (f : ℝ → ℝ) :
    rlIntegral a r f x =
      (x-a)^r * ∫ u in (0:ℝ)..1, kernel r (1-u) * f ((x-a)*u+a) := by
  rcases hx.eq_or_lt with e | e
  · subst x
    simp [Real.zero_rpow hr.ne']
  have hp := sub_pos.mpr e
  have he := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
    (fun t => kernel r (x-t) * f t) (x-a) a
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at he
  rw [rlIntegral, ← he, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only [kernel]
  rw [show x - ((x-a)*t+a) = (x-a)*(1-t) by ring,
      Real.mul_rpow hp.le (sub_nonneg.mpr ht.2), Real.rpow_sub hp, Real.rpow_one]
  field_simp <;> ring

private theorem rescaled_mem {u t : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc a b) :
    (t-a)*u+a ∈ Icc a b :=
  ⟨le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht.1) hu.1),
    by linarith [mul_le_of_le_one_right (sub_nonneg.mpr ht.1) hu.2, ht.2]⟩

/-- A continuous input yields a continuous fractional integral up to the base point.
The fixed-interval proof works even for singular kernels with 0 < r < 1. -/
theorem integral_continuousOn (hr : 0 < r) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (rlIntegral a r f) (Icc a b) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let F := fun x u : ℝ => kernel r (1-u) * f ((x-a)*u+a)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hk : Integrable (fun u => kernel r (1-u)) μ := by
    have hh : IntervalIntegrable (fun u => kernel r (1-u)) volume 0 1 := by
      simpa using (kernel_integrable hr 1 0).comp_sub_left 1
    exact hh.1
  have hcont : ContinuousOn (fun x => ∫ u, F x u ∂μ) (Icc a b) := by
    refine continuousOn_of_dominated ?_ ?_ (hk.norm.mul_const M) ?_
    · intro x hx
      have hcomp : ContinuousOn (fun u => f ((x-a)*u+a)) (Ioc (0:ℝ) 1) :=
        hf.comp (f := fun u => (x-a)*u+a) (by fun_prop)
          (fun _ hu => rescaled_mem (Ioc_subset_Icc_self hu) hx)
      exact hk.aestronglyMeasurable.mul (hcomp.aestronglyMeasurable measurableSet_Ioc)
    · intro x hx
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
        with u hu
      dsimp only [F]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM _ (rescaled_mem (Ioc_subset_Icc_self hu) hx))
        (norm_nonneg _)
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
        with u hu
      exact continuousOn_const.mul (hf.comp (f := fun t => (t-a)*u+a) (by fun_prop)
        (fun _ ht => rescaled_mem (Ioc_subset_Icc_self hu) ht))
  apply (((continuous_id'.sub continuous_const).rpow_const
    (fun _ => Or.inr hr.le)).continuousOn.mul hcont).congr
  intro t ht
  rw [integral_rescale hr ht.1, intervalIntegral.integral_of_le zero_le_one]
  rfl

end Continuity

section Derivatives

variable {b y : ℝ}

/-- Left Riemann–Liouville derivative for 0 < r < 1. -/
def rlDerivative (a r : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  deriv (rlIntegral a (1-r) f)

/-- The first-order Caputo branch. The theorems below supply conditions on f and f'. -/
def caputo (a r : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  rlIntegral a (1-r) (deriv f)

/-- A derivative certificate. It also records convergence of the primitive locally. -/
def HasRLDerivative (a r : ℝ) (f : ℝ → ℝ) (y x : ℝ) : Prop :=
  r ∈ Ioo (0:ℝ) 1 ∧ a < x ∧
  (∀ᶠ t in 𝓝 x, Admissible a (1-r) f t) ∧ HasDerivAt (rlIntegral a (1-r) f) y x

theorem HasRLDerivative.value (h : HasRLDerivative a r f y x) : rlDerivative a r f x = y :=
  h.2.2.2.deriv

private theorem ftcInterior (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun t => ∫ u in a..t, f u) (f x) x := by
  have h : GK.ContOn classical classical f a b := by
    change ContinuousOn f (uIcc a b)
    rwa [uIcc_of_le (hx.1.trans hx.2).le]
  exact GK.firstFTC_interior (c := x) h hx.1 hx.2

/-- First fractional fundamental theorem for continuous data, at an interior point. -/
theorem hasRLDerivative_integral (hr : 0 < r) (hr' : r < 1) (hx : x ∈ Ioo a b)
    (hf : ContinuousOn f (Icc a b)) :
    HasRLDerivative a r (rlIntegral a r f) (f x) x := by
  refine ⟨⟨hr,hr'⟩, hx.1, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact admissible_of_continuousOn (sub_pos.mpr hr') ht.1.le
      ((integral_continuousOn hr hf).mono (Icc_subset_Icc_right ht.2.le))
  · apply (ftcInterior hf hx).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    rw [semigroup_continuousOn (sub_pos.mpr hr') hr ht.1.le
      (hf.mono (Icc_subset_Icc_right ht.2.le)), sub_add_cancel, integral_one]

theorem rlDerivative_integral (hr : 0 < r) (hr' : r < 1) (hx : x ∈ Ioo a b)
    (hf : ContinuousOn f (Icc a b)) :
    rlDerivative a r (rlIntegral a r f) x = f x :=
  (hasRLDerivative_integral hr hr' hx hf).value

/-- The integral of the Caputo derivative recovers the increment.
Only integrability of the ordinary derivative is required beyond the pointwise
differentiability and continuity assumptions of the ordinary FTC. -/
theorem integral_caputo (hr : 0 < r) (hr' : r < 1) (hx : a ≤ x)
    (hc : ContinuousOn f (Icc a x)) (hd : ∀ t ∈ Ioo a x, DifferentiableAt ℝ f t)
    (hi : IntervalIntegrable (deriv f) volume a x) :
    rlIntegral a r (caputo a r f) x = f x - f a := by
  rw [caputo, semigroup hr (sub_pos.mpr hr') hx, add_sub_cancel, integral_one]
  · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hc
      (fun t ht => (hd t ht).hasDerivAt) hi
  · simpa only [Admissible, add_sub_cancel, kernel_one, one_mul] using hi

/-- Power rule with endpoint singularities allowed. A factor Γ(0) in the
denominator uses the total-function convention and gives the correct zero
derivative for the null mode with exponent r−1. -/
theorem hasRLDerivative_power {p : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hp : -1 < p) (hx : a < x) :
    HasRLDerivative a r (fun t => (t-a)^p)
      (Real.Gamma (p+1) / Real.Gamma (p-r+1) * (x-a)^(p-r)) x := by
  have hs := sub_pos.mpr hr'
  refine ⟨⟨hr,hr'⟩, hx, ?_, ?_⟩
  · filter_upwards [lt_mem_nhds hx] with t ht
    exact admissible_power hs hp ht
  · have hpow := ((hasDerivAt_id' x).sub_const a).rpow_const (p := p+(1-r))
      (Or.inl (sub_pos.mpr hx).ne')
    have hd := hpow.const_mul (Real.Gamma (p+1) / Real.Gamma (p+(1-r)+1))
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [show p+(1-r)-1 = p-r by ring, show p+(1-r) = p-r+1 by ring]
      by_cases hz : p-r+1 = 0
      · rw [hz, Real.Gamma_zero]
        simp
      · rw [Real.Gamma_add_one hz, one_mul, div_mul_eq_div_div_swap, ← mul_assoc,
          div_mul_cancel₀ _ hz]
    · filter_upwards [lt_mem_nhds hx] with t ht
      exact integral_power hs hp ht

theorem hasDerivAt_integral_const (c : ℝ) (hr : 0 < r) (hx : a < x) :
    HasDerivAt (rlIntegral a r (fun _ => c)) (c * kernel r (x-a)) x := by
  have hpow := ((hasDerivAt_id' x).sub_const a).rpow_const (p := r)
    (Or.inl (sub_pos.mpr hx).ne')
  have hd := (hpow.div_const (Real.Gamma (r+1))).const_mul c
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [kernel, Real.Gamma_add_one hr.ne']
    field_simp <;> ring
  · filter_upwards [lt_mem_nhds hx] with t ht
    exact integral_const c hr ht

/-- The Riemann–Liouville derivative of a constant carries memory of the base value. -/
theorem hasRLDerivative_const (c : ℝ) (hr : 0 < r) (hr' : r < 1) (hx : a < x) :
    HasRLDerivative a r (fun _ => c) (c * kernel (1-r) (x-a)) x := by
  have hs := sub_pos.mpr hr'
  refine ⟨⟨hr,hr'⟩, hx, ?_, ?_⟩
  · filter_upwards [lt_mem_nhds hx] with t ht
    exact admissible_of_continuousOn hs (le_of_lt ht) continuousOn_const
  · exact hasDerivAt_integral_const c hs hx

@[simp] theorem caputo_const (a r c x : ℝ) : caputo a r (fun _ => c) x = 0 := by
  simp [caputo, rlIntegral]

theorem caputo_power {p : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hp : 0 < p) (hx : a < x) :
    caputo a r (fun t => (t-a)^p) x =
      Real.Gamma (p+1) / Real.Gamma (p-r+1) * (x-a)^(p-r) := by
  have he : caputo a r (fun t => (t-a)^p) x =
      rlIntegral a (1-r) (fun t => p * (t-a)^(p-1)) x := by
    unfold caputo rlIntegral
    rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have h := ((hasDerivAt_id' t).sub_const a).rpow_const (p := p)
      (Or.inl (sub_pos.mpr ht.1).ne')
    simp only [h.deriv, one_mul]
  rw [he, integral_const_mul, integral_power (sub_pos.mpr hr.2) (by linarith) hx,
      show p-1+(1-r) = p-r by ring, sub_add_cancel, Real.Gamma_add_one hp.ne']
  ring

/-- Move a classical derivative through a fractional integral.
The boundary term survives unless the base value vanishes. -/
theorem hasDerivAt_integral (hr : 0 < r) (hx : x ∈ Ioo a b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hc' : ContinuousOn (deriv f) (Icc a b)) :
    HasDerivAt (rlIntegral a r f) (rlIntegral a r (deriv f) x + f a * kernel r (x-a)) x := by
  have hF := ftcInterior (integral_continuousOn hr hc') hx
  have hC := hasDerivAt_integral_const (f a) hr hx.1
  apply (hF.add hC).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  have hsub := Icc_subset_Icc_right (a := a) ht.2.le
  have h₁ := semigroup_continuousOn hr one_pos ht.1.le (hc'.mono hsub)
  have h₂ := semigroup_continuousOn one_pos hr ht.1.le (hc'.mono hsub)
  have h₃ : ContinuousOn (rlIntegral a 1 (deriv f)) (Icc a t) :=
    integral_continuousOn one_pos (hc'.mono hsub)
  rw [add_comm 1 r, integral_one] at h₂
  change rlIntegral a r f t = (∫ u in a..t, rlIntegral a r (deriv f) u) + _
  rw [h₂, ← h₁, ← integral_add (admissible_of_continuousOn hr ht.1.le h₃)
    (admissible_of_continuousOn hr ht.1.le continuousOn_const)]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le ht.1.le] at hy
  have hys := Icc_subset_Icc_right (a := a) (hy.2.trans ht.2.le)
  have hyF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1 (hc.mono hys)
    (fun u hu => (hd u ⟨hu.1,hu.2.trans_le (hy.2.trans ht.2.le)⟩).hasDerivAt)
    ((hc'.mono hys).intervalIntegrable_of_Icc hy.1)
  simp only [integral_one, hyF, sub_add_cancel]

/-- The precise difference of the two first-order branches. -/
theorem rlDerivative_eq_caputo_add (hr : r ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo a b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hc' : ContinuousOn (deriv f) (Icc a b)) :
    rlDerivative a r f x = caputo a r f x + f a * kernel (1-r) (x-a) :=
  (hasDerivAt_integral (sub_pos.mpr hr.2) hx hc hd hc').deriv

/-- Recovery by integration of the Riemann–Liouville derivative for regular inputs.
For singular inputs this would fail, for example on the power r−1. -/
theorem integral_rlDerivative (hr : r ∈ Ioo (0:ℝ) 1) (hx : a < x)
    (hc : ContinuousOn f (Icc a x)) (hd : ∀ t ∈ Ioo a x, DifferentiableAt ℝ f t)
    (hc' : ContinuousOn (deriv f) (Icc a x)) :
    rlIntegral a r (rlDerivative a r f) x = f x := by
  let k := fun t => kernel (1-r) (t-a)
  have hs := sub_pos.mpr hr.2
  have he : rlIntegral a r k x = 1 := by rw [integral_kernel hr.1 hs hx, add_sub_cancel, kernel_one]
  have hk : Admissible a r k x :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (ne_of_eq_of_ne he one_ne_zero)
  have hk' : Admissible a r (fun t => f a * k t) x := by
    simp only [Admissible, mul_left_comm (kernel r _) (f a)]
    exact IntervalIntegrable.const_mul hk _
  have hcap : Admissible a r (caputo a r f) x := admissible_of_continuousOn hr.1 hx.le (integral_continuousOn hs hc')
  have hsum : rlIntegral a r (rlDerivative a r f) x =
      rlIntegral a r (fun t => caputo a r f t + f a * k t) x := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hx.le]
    filter_upwards [interior_ae a x] with t ht
    simp only [rlDerivative_eq_caputo_add hr ht hc hd hc', k]
  rw [hsum, integral_add hcap hk', integral_const_mul, he, mul_one]
  exact (congrArg (· + f a) (integral_caputo hr.1 hr.2 hx.le hc hd
    (hc'.intervalIntegrable_of_Icc hx.le))).trans (sub_add_cancel _ _)

/-- Recovery with a fractional initial value. The input f may be singular at a.
Here F extends the order 1-r primitive continuously to a. Its trace F(a) need
not agree with the value of an integral over the degenerate interval. -/
theorem integral_rlDerivative_trace {F : ℝ → ℝ} (hr : r ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Ioo a b) (hf : IntervalIntegrable f volume a b)
    (hfc : ContinuousOn f (Ioo a b))
    (he : EqOn F (rlIntegral a (1-r) f) (Ioo a b))
    (hc : ContinuousOn F (Icc a b)) (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ F t)
    (hc' : ContinuousOn (deriv F) (Icc a b)) :
    Admissible a r (rlDerivative a r f) x ∧
      rlIntegral a r (rlDerivative a r f) x = f x - F a * kernel r (x-a) := by
  have hf' : ∀ t ∈ Ioo a b, IntervalIntegrable f volume a t := by
    intro t ht
    apply hf.mono_set
    rw [uIcc_of_le ht.1.le, uIcc_of_le (ht.1.trans ht.2).le]
    exact Icc_subset_Icc_right ht.2.le
  have hF : HasDerivAt (rlIntegral a r F) (f x) x := by
    apply (intervalIntegral.integral_hasDerivAt_right (hf' x hx)
      (hfc.stronglyMeasurableAtFilter isOpen_Ioo _ hx)
      (hfc.continuousAt (Ioo_mem_nhds hx.1 hx.2))).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    have h : Admissible a (r+(1-r)) f t := by
      simpa only [Admissible, add_sub_cancel, kernel_one, one_mul] using hf' t ht
    have hsg := semigroup hr.1 (sub_pos.mpr hr.2) ht.1.le h
    rw [add_sub_cancel, integral_one] at hsg
    rw [← hsg]
    simp only [rlIntegral, intervalIntegral.integral_of_le ht.1.le]
    apply integral_congr_ae
    filter_upwards [interior_ae a t] with u hu
    exact congrArg (kernel r (t-u) * ·) (he ⟨hu.1,hu.2.trans ht.2⟩)
  have he' : (fun t => kernel r (x-t) * deriv F t) =ᵐ[volume.restrict (Ioc a x)]
      (fun t => kernel r (x-t) * rlDerivative a r f t) := by
    filter_upwards [interior_ae a x] with t ht
    have ht' : F =ᶠ[𝓝 t] rlIntegral a (1-r) f := by
      filter_upwards [Ioo_mem_nhds ht.1 (ht.2.trans hx.2)] with u hu
      exact he hu
    exact congrArg (kernel r (x-t) * ·) ht'.deriv_eq
  have ha := admissible_of_continuousOn hr.1 hx.1.le (hc'.mono (Icc_subset_Icc_right hx.2.le))
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).mpr (ha.1.congr he'), ?_⟩
  have hval := (hasDerivAt_integral hr.1 hx hc hd hc').unique hF
  rw [← eq_sub_iff_add_eq] at hval
  rw [← hval]
  simp only [rlIntegral, intervalIntegral.integral_of_le hx.1.le]
  exact integral_congr_ae he'.symm

/-- Recovery by Caputo differentiation of a fractional primitive for regular inputs. -/
theorem caputo_integral (hr : r ∈ Ioo (0:ℝ) 1) (hx : a < x)
    (hc : ContinuousOn f (Icc a x)) (hd : ∀ t ∈ Ioo a x, DifferentiableAt ℝ f t)
    (hc' : ContinuousOn (deriv f) (Icc a x)) :
    caputo a r (rlIntegral a r f) x = f x := by
  have hs : 1-r ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hr.2, sub_lt_self _ hr.1⟩
  simpa only [caputo, rlDerivative, sub_sub_cancel] using integral_rlDerivative hs hx hc hd hc'

/-- A nonzero singular function with zero Riemann–Liouville derivative. -/
theorem null_power (hr : r ∈ Ioo (0:ℝ) 1) (hx : a < x) :
    0 < (x-a)^(r-1) ∧ HasRLDerivative a r (fun t => (t-a)^(r-1)) 0 x := by
  refine ⟨Real.rpow_pos_of_pos (sub_pos.mpr hx) _, ?_⟩
  have h := hasRLDerivative_power (p := r-1) hr.1 hr.2 (by linarith [hr.1]) hx
  simpa only [show r-1-r+1 = 0 by ring, Real.Gamma_zero, div_zero, zero_mul] using h

/-- At half order, the Riemann–Liouville derivative of 1 has an inverse square
root singularity, whereas the Caputo derivative vanishes. -/
theorem half_derivatives_one (hx : a < x) :
    rlDerivative a (1/2) (fun _ => 1) x = 1 / (Real.sqrt Real.pi * Real.sqrt (x-a)) ∧
    caputo a (1/2) (fun _ => 1) x = 0 := by
  refine ⟨?_, caputo_const _ _ _ _⟩
  rw [(hasRLDerivative_const 1 (by norm_num : (0:ℝ) < 1/2) (by norm_num) hx).value,
    one_mul, kernel, show (1:ℝ)-1/2 = 1/2 by norm_num, Real.Gamma_one_half_eq,
    show (1:ℝ)/2-1 = -(1/2) by norm_num, Real.rpow_neg (sub_nonneg.mpr hx.le),
    Real.sqrt_eq_rpow (x-a)]
  simp only [div_eq_mul_inv, mul_inv, one_mul, mul_comm]

end Derivatives

section Order

private theorem unit_integral (hr : 0 < r) (F : ℝ → ℝ) :
    (∫ u in (0:ℝ)..1, kernel r u * F u) =
      1 / Real.Gamma (r+1) * ∫ u in (0:ℝ)..1, F (u^(r⁻¹)) := by
  let H := fun u : ℝ => u^r
  have he : H '' (Ioo 0 1) = Ioo 0 1 := by
    ext u
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨Real.rpow_pos_of_pos ht.1 _, Real.rpow_lt_one ht.1.le ht.2 hr⟩
    · intro hu
      exact ⟨u^(r⁻¹), ⟨Real.rpow_pos_of_pos hu.1 _,
        Real.rpow_lt_one hu.1.le hu.2 (inv_pos.mpr hr)⟩, Real.rpow_inv_rpow hu.1.le hr.ne'⟩
  have hm : StrictMonoOn H (Ioo 0 1) :=
    fun _ ht _ _ h => Real.rpow_lt_rpow ht.1.le h hr
  have hd : ∀ t ∈ Ioo 0 1, HasDerivWithinAt H (r*t^(r-1)) (Ioo 0 1) t := by
    intro t ht
    apply HasDerivAt.hasDerivWithinAt
    simpa using (hasDerivAt_id' t).rpow_const (p := r) (Or.inl ht.1.ne')
  simp only [intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  conv_rhs => rw [← he, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hm.injOn]
  rw [← MeasureTheory.integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only [H, kernel]
  rw [Real.rpow_rpow_inv hu.1.le hr.ne', abs_of_pos (mul_pos hr (Real.rpow_pos_of_pos hu.1 _)),
    smul_eq_mul, Real.Gamma_add_one hr.ne']
  have hg := (Real.Gamma_pos_of_pos hr).ne'
  field_simp <;> ring

/-- A nonsingular formula on the unit interval. For continuous data its integrand
is continuous even at the ends, at every positive order. -/
theorem integral_uniform (hr : 0 < r) (hx : a ≤ x) (f : ℝ → ℝ) :
    rlIntegral a r f x = (x-a)^r / Real.Gamma (r+1) *
      ∫ u in (0:ℝ)..1, f (x - (x-a)*u^(r⁻¹)) := by
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun u => kernel r u * f (x - (x-a)*u)) 1
  simp only [sub_self, sub_zero] at he
  rw [unit_integral hr (fun u => f (x - (x-a)*u))] at he
  rw [integral_rescale hr hx, div_eq_mul_one_div, mul_assoc, ← he]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [show x - (x-a)*(1-u) = (x-a)*u+a by ring]


private theorem uniform_mem {u v : ℝ} (hx : a ≤ x)
    (hu : u ∈ Ioc (0:ℝ) 1) (hv : 0 < v) : x - (x-a)*u^(v⁻¹) ∈ Icc a x := by
  have h₁ := Real.rpow_le_one hu.1.le hu.2 (inv_pos.mpr hv).le
  exact ⟨by linarith [mul_le_of_le_one_right (sub_nonneg.mpr hx) h₁],
    sub_le_self _ (mul_nonneg (sub_nonneg.mpr hx) (Real.rpow_nonneg hu.1.le _))⟩

private theorem integral_tendsto {L : Filter ℝ} [L.IsCountablyGenerated] [L.NeBot] {p : ℝ → ℝ}
    (hr : 0 ≤ r) (hl : Tendsto id L (𝓝 r)) (hp : ∀ᶠ t in L, 0 < t)
    (hu : ∀ u ∈ Ioo (0:ℝ) 1, Tendsto (fun t => u^(t⁻¹)) L (𝓝 (p u)))
    (hx : a < x) (hf : ContinuousOn f (Icc a x)) :
    Tendsto (fun t => rlIntegral a t f x) L
      (𝓝 ((x-a)^r / Real.Gamma (r+1) * ∫ u in (0:ℝ)..1, f (x - (x-a)*p u))) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let F := fun t u : ℝ => f (x - (x-a)*u^(t⁻¹))
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hint : Tendsto (fun t => ∫ u, F t u ∂μ) L (𝓝 (∫ u, f (x - (x-a)*p u) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
      (integrable_const M) ?_
    · filter_upwards [hp] with t ht
      have hc : Continuous (fun u : ℝ => u^(t⁻¹)) :=
        continuous_id'.rpow_const (fun _ => Or.inr (inv_pos.mpr ht).le)
      have hcomp : ContinuousOn (F t) (Ioc (0:ℝ) 1) :=
        hf.comp (f := fun u => x - (x-a)*u^(t⁻¹))
          (continuous_const.sub (continuous_const.mul hc)).continuousOn
          (fun _ hu => uniform_mem hx.le hu ht)
      exact hcomp.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hp] with t ht
      exact (ae_restrict_mem measurableSet_Ioc).mono fun u hu => hM _ (uniform_mem hx.le hu ht)
    · filter_upwards [interior_ae 0 1] with u hou
      have hlim := (tendsto_const_nhds (x := x)).sub
        ((tendsto_const_nhds (x := x-a)).mul (hu u hou))
      have hmem : ∀ᶠ t in L, x - (x-a)*u^(t⁻¹) ∈ Icc a x :=
        hp.mono fun t ht => uniform_mem hx.le (Ioo_subset_Ioc_self hou) ht
      have hpt : x - (x-a)*p u ∈ Icc a x := by
        exact isClosed_Icc.mem_of_tendsto hlim hmem
      exact (hf _ hpt).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim,hmem⟩)
  have hgamma := (Real.differentiableAt_Gamma (s := r+1)
    (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n])).continuousAt.tendsto.comp
      (hl.add (tendsto_const_nhds (x := (1:ℝ))))
  have hpow := (tendsto_const_nhds (x := x-a)).rpow hl (Or.inl (sub_pos.mpr hx).ne')
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply ((hpow.div hgamma (Real.Gamma_pos_of_pos (by linarith)).ne').mul hint).congr'
  filter_upwards [hp] with t ht
  rw [integral_uniform ht hx.le, intervalIntegral.integral_of_le zero_le_one]
  rfl

/-- Away from the base point, the right limit at order zero is the identity.
At the base point all positive-order integrals vanish. -/
theorem tendsto_order_zero (hx : a < x) (hf : ContinuousOn f (Icc a x)) :
    Tendsto (fun t => rlIntegral a t f x) (𝓝[>] 0) (𝓝 (f x)) := by
  have h := integral_tendsto (p := fun _ => 0) le_rfl
    (tendsto_id.mono_left nhdsWithin_le_nhds) (L := 𝓝[>] 0) self_mem_nhdsWithin
    (fun u hu => (tendsto_rpow_atTop_of_base_lt_one u (by linarith [hu.1]) hu.2).comp
      tendsto_inv_nhdsGT_zero) hx hf
  simpa [intervalIntegral.integral_const] using h

theorem continuousAt_order (hr : 0 < r) (hx : a < x) (hf : ContinuousOn f (Icc a x)) :
    ContinuousAt (fun t => rlIntegral a t f x) r := by
  have h := integral_tendsto (p := fun u => u^(r⁻¹)) hr.le tendsto_id (Ioi_mem_nhds hr)
    (fun u hu => (tendsto_const_nhds (x := u)).rpow (tendsto_id.inv₀ hr.ne')
      (Or.inl hu.1.ne')) hx hf
  rwa [← integral_uniform hr hx.le] at h

/-- At the first-order threshold the limiting Caputo derivative is the ordinary one. -/
theorem tendsto_caputo_one (hx : a < x) (hd : DifferentiableAt ℝ f x)
    (hc' : ContinuousOn (deriv f) (Icc a x)) :
    HasDerivAt f (deriv f x) x ∧
      Tendsto (fun t => caputo a t f x) (𝓝[<] 1) (𝓝 (deriv f x)) := by
  have h₁ : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [sub_self, id_eq] using
        (tendsto_const_nhds (x := (1:ℝ))).sub
          (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (1:ℝ)) (s := Iio 1)))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr (show t < 1 from ht)
  exact ⟨hd.hasDerivAt, (tendsto_order_zero hx hc').comp h₁⟩

/-- At order zero the limiting Caputo derivative subtracts the initial value. -/
theorem tendsto_caputo_zero (hx : a < x) (hc : ContinuousOn f (Icc a x))
    (hd : ∀ t ∈ Ioo a x, DifferentiableAt ℝ f t) (hc' : ContinuousOn (deriv f) (Icc a x)) :
    Tendsto (fun t => caputo a t f x) (𝓝[>] 0) (𝓝 (f x - f a)) := by
  have h₀ : Tendsto (fun t : ℝ => 1-t) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0)))
  have h := (continuousAt_order one_pos hx hc').tendsto.comp h₀
  rw [integral_one, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le hc
    (fun t ht => (hd t ht).hasDerivAt) (hc'.intervalIntegrable_of_Icc hx.le)] at h
  exact h

end Order

section Scales

variable {A B X Y : Type*} (α : Scale A) (β : Scale B)
  (a x : A) (r : ℝ) (f : A → B)

/-- Fractional integration in the real coordinates of two generators.
The order is always an ordinary real number. -/
def onScale : A → B :=
  lift α β (rlIntegral (α.symm a) r (coord α β f))

@[simp] theorem coord_onScale :
    coord α β (onScale α β a r f) = rlIntegral (α.symm a) r (coord α β f) :=
  coord_lift _ _ _

@[simp] theorem onScale_one :
    onScale α β a 1 f x = GK.integral α β f a x := by
  simp [onScale, lift, GK.integral]

theorem transport_onScale (σ : Scale X) (τ : Scale Y) :
    transport α β σ τ (onScale α β a r f) =
      onScale σ τ (convert α σ a) r (transport α β σ τ f) := by
  simp [onScale, transport, convert]

variable {α β a x r f}

theorem onScale_semigroup (hr : 0 < r) (hs : 0 < s) (hx : α.symm a ≤ α.symm x)
    (hf : Admissible (α.symm a) (r+s) (coord α β f) (α.symm x)) :
    onScale α β a r (onScale α β a s f) x = onScale α β a (r+s) f x := by
  unfold onScale
  rw [coord_lift]
  exact congrArg β (semigroup hr hs hx hf)

theorem onScale_half_twice (hx : α.symm a ≤ α.symm x) (hf : IntegrableOnScale α β f a x) :
    onScale α β a (1/2) (onScale α β a (1/2) f) x = GK.integral α β f a x := by
  unfold onScale
  rw [coord_lift]
  exact congrArg β (half_twice hx hf)

/-- The two complementary orders recover the ordinary generated derivative rule. -/
theorem onScale_hasD {b : A} (hr : r ∈ Ioo (0:ℝ) 1)
    (hx : α.symm x ∈ Ioo (α.symm a) (α.symm b)) (hf : ContOn α β f a b) :
    HasD α β (onScale α β a (1-r) (onScale α β a r f)) (f x) x := by
  rw [GK.ContOn, uIcc_of_le (hx.1.trans hx.2).le] at hf
  rw [GK.HasD, coord_onScale, coord_onScale, ← coord_symm α β f x]
  exact (hasRLDerivative_integral hr.1 hr.2 hx hf).2.2.2

/-- Geometric range coordinates yield a fractional multiplicative integral. -/
theorem onScale_geometric (a r x : ℝ) (f : ℝ → Pos) :
    (onScale classical geometric a r f x).val =
      Real.exp (∫ t in a..x, kernel r (x-t) * Real.log (f t).val) := rfl

end Scales

section Hadamard

/-- Hadamard's left fractional integral, intended for 0 < a ≤ x and 0 < r. -/
def hadamard (a r : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in a..x, kernel r (Real.log (x/t)) * f t / t

/-- Convergence of the integral with logarithmic measure. -/
def HadamardAdmissible (a r : ℝ) (f : ℝ → ℝ) (x : ℝ) : Prop :=
  IntervalIntegrable (fun t => kernel r (Real.log (x/t)) * f t / t) volume a x

/-- The logarithm converts both the convergence criterion and the value.
The measure factor 1/t follows from the change of variables. -/
theorem log_substitution (ha : 0 < a) (hx : a ≤ x) (r : ℝ) (f : ℝ → ℝ) :
    (Admissible (Real.log a) r (fun t => f (Real.exp t)) (Real.log x) ↔
      HadamardAdmissible a r f x) ∧
    rlIntegral (Real.log a) r (fun t => f (Real.exp t)) (Real.log x) = hadamard a r f x := by
  have hpos := ha.trans_le hx
  have hp : ∀ t ∈ Ioc a x, 0 < t := fun _ ht => ha.trans ht.1
  have he : Real.log '' Ioc a x = Ioc (Real.log a) (Real.log x) := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨Real.log_lt_log ha ht.1, Real.log_le_log (hp _ ht) ht.2⟩
    · intro hy
      exact ⟨Real.exp y, ⟨(Real.log_lt_iff_lt_exp ha).mp hy.1,
        (Real.le_log_iff_exp_le hpos).mp hy.2⟩, Real.log_exp _⟩
  have hj : InjOn Real.log (Ioc a x) :=
    Real.strictMonoOn_log.injOn.mono (fun t ht => hp t ht)
  have hd : ∀ t ∈ Ioc a x, HasDerivWithinAt Real.log t⁻¹ (Ioc a x) t :=
    fun _ ht => (Real.hasDerivAt_log (hp _ ht).ne').hasDerivWithinAt
  have hfun : EqOn
      (fun t => |t⁻¹| • (kernel r (Real.log x - Real.log t) * f (Real.exp (Real.log t))))
      (fun t => kernel r (Real.log (x/t)) * f t / t) (Ioc a x) := by
    intro t ht
    dsimp only
    rw [Real.exp_log (hp _ ht), Real.log_div hpos.ne' (hp _ ht).ne',
      abs_of_pos (inv_pos.mpr (hp _ ht)), smul_eq_mul, div_eq_mul_inv, mul_comm]
  constructor
  · rw [Admissible, HadamardAdmissible, intervalIntegrable_iff_integrableOn_Ioc_of_le
      (Real.log_le_log ha hx), intervalIntegrable_iff_integrableOn_Ioc_of_le hx, ← he,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc hd hj]
    exact integrableOn_congr_fun hfun measurableSet_Ioc
  · rw [rlIntegral, hadamard, intervalIntegral.integral_of_le (Real.log_le_log ha hx),
      intervalIntegral.integral_of_le hx, ← he,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hd hj]
    exact setIntegral_congr_fun measurableSet_Ioc hfun

/-- Geometric domain coordinates yield the Hadamard fractional integral. -/
theorem onScale_hadamard {a x : Pos} (h : a.val ≤ x.val) (r : ℝ) (f : ℝ → ℝ) :
    onScale geometric classical a r (onPos f) x = hadamard a.val r f x.val :=
  (log_substitution a.property h r f).2

theorem hadamardAdmissible_of_continuousOn (hr : 0 < r) (ha : 0 < a) (hx : a ≤ x)
    (hf : ContinuousOn f (Icc a x)) : HadamardAdmissible a r f x := by
  apply (log_substitution ha hx r f).1.mp
  apply admissible_of_continuousOn hr (Real.log_le_log ha hx)
  exact hf.comp Real.continuous_exp.continuousOn (fun _ ht =>
    ⟨(Real.log_le_iff_le_exp ha).mp ht.1, (Real.le_log_iff_exp_le (ha.trans_le hx)).mp ht.2⟩)

/-- Iteration with the logarithmic kernel adds orders, under the same single
convergence hypothesis as for Riemann–Liouville integration. -/
theorem hadamard_semigroup (hr : 0 < r) (hs : 0 < s) (ha : 0 < a) (hx : a ≤ x)
    (hf : HadamardAdmissible a (r+s) f x) :
    hadamard a r (hadamard a s f) x = hadamard a (r+s) f x := by
  have hlog := Real.log_le_log ha hx
  rw [← (log_substitution ha hx r _).2, ← (log_substitution ha hx (r+s) _).2,
    ← semigroup hr hs hlog ((log_substitution ha hx (r+s) f).1.mpr hf)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hlog] at ht
  have he := (log_substitution ha ((Real.log_le_iff_le_exp ha).mp ht.1) s f).2
  rw [Real.log_exp] at he
  exact congrArg (kernel r (Real.log x-t) * ·) he.symm

end Hadamard

end GK.Fractional
