import GKRelatives.Volterra

/-!
# Positive real multiplicative calculus

Use the ordinary real variable and strictly positive values. The defining
ratio limit gives exactly the geometric derivative of Grossman and Katz.
Tagged products of powers converge to the geometric integral. The Volterra
generator for this integral is the logarithm of the integrand.

The application at the end concerns deterministic growth under continuous
relative rates. It makes no statistical or physical assumptions.
-/

noncomputable section
open Filter Set Topology MeasureTheory
namespace GK.Bashirov

variable {f g : ℝ → Pos} {d e : Pos} {a b c x : ℝ}

/-! ## Multiplicative differentiation -/

/-- The star derivative is a two-sided limit through nonzero increments.
Both the observed value and the proposed limit are strictly positive. -/
def HasStarDerivAt (f : ℝ → Pos) (d : Pos) (x : ℝ) : Prop :=
  Tendsto (fun h : ℝ => ((f (x+h)).val / (f x).val) ^ h⁻¹) (𝓝[≠] 0) (𝓝 d.val)

/-- Linearization in logarithmic coordinates, in both directions. -/
theorem hasStarDerivAt_iff_log :
    HasStarDerivAt f d x ↔
      HasDerivAt (fun t => Real.log (f t).val) (Real.log d.val) x := by
  rw [HasStarDerivAt, hasDerivAt_iff_tendsto_slope_zero]
  constructor
  · intro h
    simpa only [Real.log_rpow (div_pos (f _).property (f x).property),
      Real.log_div (f _).property.ne' (f x).property.ne', smul_eq_mul] using h.log d.property.ne'
  · intro h
    have hl := h.rexp
    rw [Real.exp_log d.property] at hl
    apply hl.congr
    intro t
    rw [Real.rpow_def_of_pos (div_pos (f _).property (f x).property),
      Real.log_div (f _).property.ne' (f x).property.ne', smul_eq_mul, mul_comm]

theorem hasStarDerivAt_iff_gk :
    HasStarDerivAt f d x ↔ HasD classical geometric f d x :=
  hasStarDerivAt_iff_log

theorem hasStarDerivAt_iff_classical :
    HasStarDerivAt f d x ↔ HasDerivAt (fun t => (f t).val) ((f x).val * Real.log d.val) x :=
  hasStarDerivAt_iff_gk.trans geometric_hasD_iff

/-- Usual computational formula exp(f'/f). -/
theorem of_hasDerivAt {v : ℝ} (hf : HasDerivAt (fun t => (f t).val) v x) :
    HasStarDerivAt f (geometric (v / (f x).val)) x :=
  hasStarDerivAt_iff_gk.mpr (hasD_geometric hf)

theorem HasStarDerivAt.unique (h : HasStarDerivAt f d x) (k : HasStarDerivAt f e x) : d = e :=
  Subtype.ext (tendsto_nhds_unique h k)

theorem HasStarDerivAt.value (h : HasStarDerivAt f d x) :
    D classical geometric f x = d :=
  (hasStarDerivAt_iff_gk.mp h).D_eq

theorem const (d : Pos) (x : ℝ) : HasStarDerivAt (fun _ => d) (geometric 0) x :=
  hasStarDerivAt_iff_gk.mpr (hasD_const classical geometric d x)

/-- GK addition in the geometric scale is ordinary multiplication. -/
theorem HasStarDerivAt.mul (h : HasStarDerivAt f d x) (k : HasStarDerivAt g e x) :
    HasStarDerivAt (fun t => add geometric (f t) (g t)) (add geometric d e) x :=
  hasStarDerivAt_iff_gk.mpr (geo_hasD_mul (hasStarDerivAt_iff_gk.mp h)
    (hasStarDerivAt_iff_gk.mp k))

theorem HasStarDerivAt.div (h : HasStarDerivAt f d x) (k : HasStarDerivAt g e x) :
    HasStarDerivAt (fun t => sub geometric (f t) (g t)) (sub geometric d e) x :=
  hasStarDerivAt_iff_gk.mpr
    ((hasStarDerivAt_iff_gk.mp h).sub (hasStarDerivAt_iff_gk.mp k))

theorem HasStarDerivAt.rpow (h : HasStarDerivAt f d x) (r : ℝ) :
    HasStarDerivAt (fun t => raise (f t) r) (raise d r) x :=
  hasStarDerivAt_iff_gk.mpr (geo_hasD_pow (hasStarDerivAt_iff_gk.mp h) r)

theorem HasStarDerivAt.comp {u : ℝ → ℝ} {v : ℝ} (h : HasStarDerivAt f d (u x))
    (hu : HasDerivAt u v x) : HasStarDerivAt (f ∘ u) (raise d v) x := by
  apply hasStarDerivAt_iff_log.mpr
  simpa only [Function.comp_def, raise, Real.log_rpow d.property, mul_comm] using
    (hasStarDerivAt_iff_log.mp h).comp x hu

/-- Product rule for a variable exponent, (f^u)* = (f*)^u f^(u'). -/
theorem HasStarDerivAt.rpow_fun {u : ℝ → ℝ} {v : ℝ} (h : HasStarDerivAt f d x)
    (hu : HasDerivAt u v x) :
    HasStarDerivAt (fun t => raise (f t) (u t))
      (add geometric (raise d (u x)) (raise (f x) v)) x := by
  apply hasStarDerivAt_iff_log.mpr
  simp only [add, geometric_apply, geometric_symm, Real.log_exp,
    raise, Real.log_rpow (f _).property, Real.log_rpow d.property]
  rw [add_comm]
  exact hu.mul (hasStarDerivAt_iff_log.mp h)

/-- Derivative of an ordinary sum is a weighted geometric mean of derivatives. -/
theorem HasStarDerivAt.add_real (h : HasStarDerivAt f d x) (k : HasStarDerivAt g e x) :
    HasStarDerivAt (fun t => ⟨(f t).val + (g t).val, add_pos (f t).property (g t).property⟩)
      (add geometric (raise d ((f x).val / ((f x).val + (g x).val)))
        (raise e ((g x).val / ((f x).val + (g x).val)))) x := by
  apply hasStarDerivAt_iff_classical.mpr
  simp only [add, geometric_apply, geometric_symm, Real.log_exp,
    raise, Real.log_rpow d.property, Real.log_rpow e.property]
  apply ((hasStarDerivAt_iff_classical.mp h).add (hasStarDerivAt_iff_classical.mp k)).congr_deriv
  have hne := (add_pos (f x).property (g x).property).ne'
  field_simp

/-! ## Multiplicative integration -/

/-- As with Lean's integral, use theorems with explicit integrability hypotheses
to recover the analytic interpretation of this total function. -/
def starIntegral (f : ℝ → Pos) (a b : ℝ) : Pos := integral classical geometric f a b

theorem starIntegral_eq_exp (f : ℝ → Pos) (a b : ℝ) :
    (starIntegral f a b).val = Real.exp (∫ t in a..b, Real.log (f t).val) := rfl

theorem log_starIntegral (f : ℝ → Pos) (a b : ℝ) :
    Real.log (starIntegral f a b).val = ∫ t in a..b, Real.log (f t).val :=
  Real.log_exp _

theorem starIntegral_eq_volterra (hab : a ≤ b) (hf : ContOn classical geometric f a b) :
    (starIntegral f a b).val = Volterra.productIntegral (fun t => Real.log (f t).val) a b :=
  (Volterra.scalar_log hab hf).symm

theorem starIntegral_const (d : Pos) (a b : ℝ) :
    (starIntegral (fun _ => d) a b).val = d.val ^ (b-a) := by
  rw [starIntegral_eq_exp, intervalIntegral.integral_const, smul_eq_mul,
    Real.rpow_def_of_pos d.property, mul_comm]

theorem starIntegral_adjacent (hf : ContOn classical geometric f a b)
    (hg : ContOn classical geometric f b c) :
    (starIntegral f a b).val * (starIntegral f b c).val = (starIntegral f a c).val := by
  rw [starIntegral, starIntegral, starIntegral, ← geo_add, integral_adjacent hf.integrable hg.integrable]

theorem firstFTC (hf : ContOn classical geometric f a b) (hx : x ∈ Ioo a b) :
    HasStarDerivAt (starIntegral f a) (f x) x :=
  hasStarDerivAt_iff_gk.mpr (firstFTC_interior (c := x) hf hx.1 hx.2)

theorem secondFTC (hd : ∀ t ∈ uIcc a b, HasStarDerivAt f (g t) t)
    (hi : IntegrableOnScale classical geometric g a b) :
    (starIntegral g a b).val = (f b).val / (f a).val := by
  have h : HasDOn classical geometric f g a b :=
    fun t ht => hasStarDerivAt_iff_gk.mp (hd t ht)
  rw [starIntegral, GK.secondFTC h hi, geo_sub]

theorem integrable_mul (h₁ : IntegrableOnScale classical geometric f a b)
    (h₂ : IntegrableOnScale classical geometric g a b) :
    IntegrableOnScale classical geometric (fun t => add geometric (f t) (g t)) a b := by
  have he : coord classical geometric (fun t => add geometric (f t) (g t)) =
      fun t => coord classical geometric f t + coord classical geometric g t := by
    funext t
    simp only [coord, add, Equiv.symm_apply_apply]
  rw [IntegrableOnScale, he]
  exact IntervalIntegrable.add h₁ h₂

/-- Integration by parts, in multiplicative form. The two factors on the left
come from differentiating the base and the exponent respectively. -/
theorem by_parts {u v : ℝ → ℝ}
    (hf : ∀ t ∈ uIcc a b, HasStarDerivAt f (g t) t)
    (hu : ∀ t ∈ uIcc a b, HasDerivAt u (v t) t)
    (h₁ : IntegrableOnScale classical geometric (fun t => raise (g t) (u t)) a b)
    (h₂ : IntegrableOnScale classical geometric (fun t => raise (f t) (v t)) a b) :
    (starIntegral (fun t => raise (g t) (u t)) a b).val *
      (starIntegral (fun t => raise (f t) (v t)) a b).val =
      (f b).val ^ u b / (f a).val ^ u a := by
  have hi := integrable_mul h₁ h₂
  unfold starIntegral
  rw [← geo_integral_mul h₁ h₂]
  exact secondFTC (f := fun t => raise (f t) (u t))
    (fun t ht => (hf t ht).rpow_fun (hu t ht)) hi

/-! ## Tagged products and a multiplicative error estimate -/

/-- This is a product of powers, distinct from Volterra's Euler approximant. -/
def taggedProduct (f : ℝ → Pos) (s τ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (f (τ i)).val ^ (s (i+1) - s i)

theorem taggedProduct_pos (f : ℝ → Pos) (s τ : ℕ → ℝ) (n : ℕ) :
    0 < taggedProduct f s τ n :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (f (τ i)).property _

theorem log_taggedProduct (f : ℝ → Pos) (s τ : ℕ → ℝ) (n : ℕ) :
    Real.log (taggedProduct f s τ n) =
      ∑ i ∈ Finset.range n, (s (i+1)-s i) * Real.log (f (τ i)).val := by
  unfold taggedProduct
  rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (f (τ i)).property _).ne')]
  exact Finset.sum_congr rfl fun i _ => Real.log_rpow (f (τ i)).property _

/-- If each log sample is accurate within η on its cell, the product is
accurate within η times elapsed time in log coordinates. -/
theorem tagged_error {η : ℝ} {n : ℕ} {s τ : ℕ → ℝ}
    (hf : ContinuousOn (fun t => Real.log (f t).val) (Icc a b))
    (hs : Partitions.IsGrid a b n s)
    (hη : ∀ i < n, ∀ t ∈ Icc (s i) (s (i+1)),
      |Real.log (f (τ i)).val - Real.log (f t).val| ≤ η) :
    |Real.log (taggedProduct f s τ n) - Real.log (starIntegral f a b).val| ≤ η * (b-a) := by
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals
    (a := s) (n := n) (fun _ hi => hs.integrable hf hi)
  rw [hs.start, hs.finish] at hsplit
  rw [log_taggedProduct, log_starIntegral, ← hsplit, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum : η * (b-a) = ∑ i ∈ Finset.range n, η * (s (i+1)-s i) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub, hs.start, hs.finish]
  rw [hsum]
  refine Finset.sum_le_sum ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hle := hs.mono (Nat.le_succ i) hi'
  rw [← smul_eq_mul, ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub intervalIntegrable_const (hs.integrable hf hi'),
    ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hle)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Real.norm_eq_abs]
  exact hη i hi' t (Ioc_subset_Icc_self (uIoc_of_le hle ▸ ht))

/-- Arbitrary tagged grids with vanishing mesh recover the star integral. -/
theorem tagged_limit (hab : a ≤ b) (hf : ContOn classical geometric f a b)
    {S T : ℕ → ℕ → ℝ} (hs : ∀ n > 0, Partitions.IsGrid a b n (S n))
    (ht : ∀ n > 0, Volterra.IsTagged (S n) (T n) n) (hm : Partitions.VanishingMesh S) :
    Tendsto (fun n => taggedProduct f (S n) (T n) n) atTop (𝓝 (starIntegral f a b).val) := by
  change ContinuousOn (fun t => Real.log (f t).val) (uIcc a b) at hf
  rw [uIcc_of_le hab] at hf
  have h : Tendsto (fun n => Real.log (taggedProduct f (S n) (T n) n)) atTop
      (𝓝 (Real.log (starIntegral f a b).val)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hw := sub_nonneg.mpr hab
    let η := ε / (b-a+1)
    have hη : 0 < η := by unfold η; positivity
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
    filter_upwards [eventually_gt_atTop 0, hm δ hδ] with n hn hnδ
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (tagged_error hf (hs n hn) (η := η) ?_) ?_
    · intro i hi t ht'
      have hi' := ht n hn i hi
      rw [← Real.dist_eq]
      apply le_of_lt
      apply huc _ ((hs n hn).cell hi hi') _ ((hs n hn).cell hi ht')
      rw [Real.dist_eq, abs_lt]
      have hd := hnδ i hi
      constructor <;> linarith [hi'.1, hi'.2, ht'.1, ht'.2]
    · have he : η * (b-a+1) = ε := div_mul_cancel₀ _ (by positivity)
      linarith
  simpa only [Real.exp_log (taggedProduct_pos _ _ _ _),
    Real.exp_log (starIntegral f a b).property] using h.rexp

/-! ## Application to multiplicative growth and rate uncertainty -/

/-- Predicted trajectory from a positive initial level and a time-varying
multiplicative growth factor. The ordinary relative rate is log r. -/
def trajectory (y : Pos) (r : ℝ → Pos) (a t : ℝ) : Pos :=
  add geometric y (starIntegral r a t)

theorem trajectory_eq (y : Pos) (r : ℝ → Pos) (a t : ℝ) :
    (trajectory y r a t).val = y.val * Real.exp (∫ s in a..t, Real.log (r s).val) :=
  geo_add _ _

@[simp] theorem trajectory_start (y : Pos) (r : ℝ → Pos) (a : ℝ) : trajectory y r a a = y := by
  apply Subtype.ext
  simp [trajectory_eq]

theorem trajectory_const (y r : Pos) (a t : ℝ) :
    (trajectory y (fun _ => r) a t).val = y.val * r.val ^ (t-a) := by
  rw [trajectory, geo_add, starIntegral_const]

theorem trajectory_deriv (y : Pos) {r : ℝ → Pos} (hr : ContOn classical geometric r a b)
    (hx : x ∈ Ioo a b) : HasStarDerivAt (trajectory y r a) (r x) x := by
  have h := (const y x).mul (firstFTC hr hx)
  simpa only [add, Equiv.symm_apply_apply, zero_add, Equiv.apply_symm_apply] using h

/-- A positive trajectory is specified by its value at the start and
its star derivative on the interior. Endpoints require continuity only. -/
theorem reconstruct {r : ℝ → Pos} (hab : a ≤ b) (hr : ContOn classical geometric r a b)
    (hf : ContinuousOn (fun t => (f t).val) (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasStarDerivAt f (r t) t) :
    f b = trajectory (f a) r a b := by
  have hY : Volterra.IsSolution (fun t => Real.log (r t).val) a b (fun t => (f t).val) := by
    refine ⟨hf, fun t ht => ?_⟩
    rw [mul_comm]
    exact hasStarDerivAt_iff_classical.mp (hd t ht)
  have hA : ContinuousOn (fun t => Real.log (r t).val) (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact hr
  apply Subtype.ext
  rw [trajectory, geo_add, starIntegral_eq_volterra hab hr, mul_comm]
  exact (hY.endpoint hab hA).symm

/-- Time-varying rates with a uniform discrepancy ε in log coordinates
cause at most ε times elapsed time of additional log separation. -/
theorem trajectory_stability (y z : Pos) {r q : ℝ → Pos} {ε : ℝ}
    (hab : a ≤ b) (hr : ContOn classical geometric r a b) (hq : ContOn classical geometric q a b)
    (hε : ∀ t ∈ Icc a b, |Real.log (r t).val - Real.log (q t).val| ≤ ε) :
    |Real.log ((trajectory y r a b).val / (trajectory z q a b).val) -
      Real.log (y.val / z.val)| ≤ ε * (b-a) := by
  rw [Real.log_div (trajectory y r a b).property.ne' (trajectory z q a b).property.ne',
    Real.log_div y.property.ne' z.property.ne', trajectory_eq, trajectory_eq,
    Real.log_mul y.property.ne' (Real.exp_pos _).ne',
    Real.log_mul z.property.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
    add_sub_add_comm, add_sub_cancel_left]
  have hi : IntervalIntegrable (fun t => Real.log (r t).val) volume a b := hr.integrable
  have hj : IntervalIntegrable (fun t => Real.log (q t).val) volume a b := hq.integrable
  rw [← intervalIntegral.integral_sub hi hj, ← Real.norm_eq_abs,
    ← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Real.norm_eq_abs]
  exact hε t (Ioc_subset_Icc_self (uIoc_of_le hab ▸ ht))

end GK.Bashirov
