import GrossmanKatz

/-!
# Applications of generated means and slopes

Use Lean 4.28.0 with the GrossmanKatz package. All logarithms are natural.
The results are exact inequalities on positive reals and finite sample sets.
They do not assume a statistical model or a dynamical equation.
-/
noncomputable section
open Finset Set
namespace GK.Research

section Dissipation

/-- The positive logarithmic mean. The interval average needs its own diagonal value. -/
def mobility (a b : GK.Pos) : ℝ :=
  if a = b then a.val else average geometric classical Subtype.val a b

@[simp] theorem mobility_self (a : GK.Pos) : mobility a a = a.val := by
  simp [mobility]

theorem mobility_flux (a b : GK.Pos) :
    mobility a b * (Real.log b.val - Real.log a.val) = b.val - a.val := by
  by_cases h : a = b
  · subst b
    simp
  · have hlog : Real.log b.val ≠ Real.log a.val := geometric.symm.injective.ne (Ne.symm h)
    rw [mobility, if_neg h, Means.logarithmic_pair, div_mul_cancel₀ _ (sub_ne_zero.mpr hlog)]

theorem mobility_pos (a b : GK.Pos) : 0 < mobility a b := by
  by_cases h : a = b
  · subst b
    rw [mobility_self]
    exact a.property
  rw [mobility, if_neg h, Means.logarithmic_pair]
  rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun e => h (Subtype.ext e)) with hab | hba
  · exact div_pos (sub_pos.mpr hab) (sub_pos.mpr (Real.log_lt_log a.property hab))
  · exact div_pos_of_neg_of_neg (sub_neg.mpr hba) (sub_neg.mpr (Real.log_lt_log b.property hba))

/-- A two-way current times its logarithmic driving force is a weighted square. -/
theorem flux_square (a b : GK.Pos) :
    (b.val - a.val) * (Real.log b.val - Real.log a.val) =
      mobility a b * (Real.log b.val - Real.log a.val)^2 := by
  rw [sq, ← mul_assoc, mobility_flux]

private theorem log_aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (x - y) * ((x + y) * (Real.log x - Real.log y) - 2 * (x - y)) := by
  let f := fun t : ℝ => (t + y) * (Real.log t - Real.log y) - 2 * (t - y)
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt f (Real.log t - Real.log y - (1 - y / t)) t := by
    have ht' := hasDerivAt_id' t
    have h := ((ht'.add_const y).mul ((Real.hasDerivAt_log ht.ne').sub_const (Real.log y))).sub
      ((ht'.sub_const y).const_mul 2)
    apply h.congr_deriv
    field_simp <;> ring
  have hmono : MonotoneOn f (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 < t := interior_subset ht
      rw [(hd t ht0).deriv]
      have hl := Real.log_le_sub_one_of_pos (div_pos hy ht0)
      rw [Real.log_div hy.ne' ht0.ne'] at hl
      linarith
  have hy0 : f y = 0 := by simp [f]
  change 0 ≤ (x - y) * f x
  rcases le_total y x with h | h
  · exact mul_nonneg (sub_nonneg.mpr h) (hy0 ▸ hmono hy hx h)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (hy0 ▸ hmono hx hy h)

/-- Square-root control by a dissipation term, including equal inputs. -/
theorem sqrt_dissipation (a b : GK.Pos) :
    4 * (Real.sqrt b.val - Real.sqrt a.val)^2 ≤
      (b.val - a.val) * (Real.log b.val - Real.log a.val) := by
  have h := log_aux (Real.sqrt_pos.2 b.property) (Real.sqrt_pos.2 a.property)
  rw [Real.log_sqrt b.property.le, Real.log_sqrt a.property.le] at h
  have he : b.val - a.val =
      (Real.sqrt b.val - Real.sqrt a.val) * (Real.sqrt b.val + Real.sqrt a.val) := by
    rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt b.property.le, Real.sq_sqrt a.property.le]
  rw [he]
  linarith only [h]

/-- A network of reversible pairs. Each pair is counted with a nonnegative coefficient. -/
theorem network_dissipation {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (a b : ι → GK.Pos) (hw : ∀ i ∈ s, 0 ≤ w i) :
    4 * ∑ i ∈ s, w i * (Real.sqrt (b i).val - Real.sqrt (a i).val)^2 ≤
      ∑ i ∈ s, w i * (mobility (a i) (b i) *
        (Real.log (b i).val - Real.log (a i).val)^2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← flux_square, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (sqrt_dissipation (a i) (b i)) (hw i hi)

end Dissipation

section Regression
open GK.Fit
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem slope_difference (x y z : ι → ℝ) :
    Fit.slope x z - Fit.slope x y =
      (∑ i, Fit.center x i * (z i - y i)) / spread x := by
  unfold Fit.slope
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  calc
    _ = ∑ i, (Fit.center x i * (z i - y i) - Fit.center x i * (Fit.mean z - Fit.mean y)) := by
      apply sum_congr rfl
      intro i _
      unfold Fit.center
      ring
    _ = _ := by rw [sum_sub_distrib, ← Finset.sum_mul, sum_center, zero_mul, sub_zero]

/-- A deterministic error radius. Each ordinate has its own error budget. -/
def radius (x e : ι → ℝ) : ℝ :=
  (∑ i, |Fit.center x i| * e i) / spread x

theorem slope_error {x y z e : ι → ℝ} (hx : ∃ i j, x i ≠ x j)
    (he : ∀ i, |z i - y i| ≤ e i) :
    |Fit.slope x z - Fit.slope x y| ≤ radius x e := by
  have hp := spread_pos hx
  rw [slope_difference, abs_div, abs_of_pos hp, radius]
  apply div_le_div_of_nonneg_right _ hp.le
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)

/-- Sharp for simultaneous independent interval constraints, with no probability assumptions. -/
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

/-- The response in a power-law fit is log y. Inputs here are already log scales. -/
theorem exponent_error {x e : ι → ℝ} (hx : ∃ i j, x i ≠ x j)
    (y z : ι → GK.Pos) (he : ∀ i, |Real.log ((z i).val / (y i).val)| ≤ e i) :
    |Fit.slope x (fun i => Real.log (z i).val) - Fit.slope x (fun i => Real.log (y i).val)| ≤
      radius x e := by
  apply slope_error hx
  intro i
  simpa only [Real.log_div (z i).property.ne' (y i).property.ne'] using he i

/-- Local slope bounds certify the exponent obtained on the whole grid. -/
theorem grid_slope_bounds {n : ℕ} (hn : 0 < n) (a : ℝ) {h : ℝ} (hh : h ≠ 0)
    (y : Fin (n + 1) → ℝ) {l u : ℝ}
    (hs : ∀ i : Fin n, (y i.succ - y i.castSucc) / h ∈ Set.Icc l u) :
    Fit.slope (grid n a h) y ∈ Set.Icc l u := by
  rw [slope_eq_weighted_trend hn a hh y]
  have hp := gapWeight_sum_pos hn
  constructor
  · apply (le_div_iff₀ hp).2
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm l]
    exact mul_le_mul_of_nonneg_left (hs i).1 (gapWeight_pos i).le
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

/-- A weighted mean of the local elasticity controls accumulation on a truncated interval.
There is no endpoint condition at zero. -/
theorem accumulation_identity (ha : 0 < a) (hab : a < b)
    (hc : ContinuousOn (fun t => (f t).val) (Icc a b))
    (hd : ∀ t : GK.Pos, t.val ∈ Ioo a b →
      GK.HasD geometric geometric (onPos f) (g t.val) t) :
    ∃ c ∈ Ioo a b, b * (f b).val - a * (f a).val =
      (1 + Real.log (g c).val) * (∫ t in a..b, (f t).val) := by
  let W := fun t => (f t).val
  have h₁ (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun t => t * W t) ((1 + Real.log (g x).val) * W x) x := by
    have xp := ha.trans hx.1
    have h : HasDerivAt W (W x * (Real.log (g x).val / x)) x :=
      GK.bigeometric_hasD_iff.mp (hd ⟨x,xp⟩ hx)
    apply ((hasDerivAt_id' x).mul h).congr_deriv
    field_simp <;> ring
  have hi : IntervalIntegrable W volume a b := hc.intervalIntegrable_of_Icc hab.le
  have h₂ : ContinuousOn (fun x => ∫ t in a..x, W t) (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have h₃ (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt (fun y => ∫ t in a..y, W t) (W x) x := by
    have h : GK.ContOn classical classical W a b := by
      change ContinuousOn W (uIcc a b)
      rw [uIcc_of_le hab.le]
      exact hc
    exact GK.firstFTC_interior (c := x) h hx.1 hx.2
  obtain ⟨c, hcab, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t => t * W t) _ hab ((continuousOn_id' _).mul hc) h₁
    (fun x => ∫ t in a..x, W t) W h₂ h₃
  rw [intervalIntegral.integral_same, sub_zero] at h
  refine ⟨c, hcab, ?_⟩
  apply mul_right_cancel₀ (f c).property.ne'
  change (b * W b - a * W a) * W c = _ * W c
  rw [← h]
  unfold W
  ring

/-- If the negative elasticity is at most p < 1, this bound is independent of the cutoff a. -/
theorem subcritical_accumulation (ha : 0 < a) (hab : a < b)
    (hc : ContinuousOn (fun t => (f t).val) (Icc a b))
    (hd : ∀ t : GK.Pos, t.val ∈ Ioo a b →
      GK.HasD geometric geometric (onPos f) (g t.val) t)
    {p : ℝ} (hp : p < 1) (he : ∀ t ∈ Ioo a b, -p ≤ Real.log (g t).val) :
    (∫ t in a..b, (f t).val) ≤ b * (f b).val / (1-p) := by
  obtain ⟨c, hcab, h⟩ := accumulation_identity ha hab hc hd
  have hI : 0 ≤ ∫ t in a..b, (f t).val :=
    intervalIntegral.integral_nonneg hab.le (fun t _ => (f t).property.le)
  apply (le_div_iff₀ (sub_pos.mpr hp)).mpr
  linarith [mul_le_mul_of_nonneg_right (he c hcab) hI, mul_pos ha (f a).property]

end Accumulation

section Messages

/-- Shift a positive ratio by one to compute an independent-set message. -/
def plusOne (x : GK.Pos) : GK.Pos := ⟨1 + x.val, add_pos one_pos x.property⟩

/-- Exact gain in log coordinates, extended to equal inputs. -/
def gain (x y : GK.Pos) := mobility x y / mobility (plusOne x) (plusOne y)

theorem gain_pos (x y : GK.Pos) : 0 < gain x y :=
  div_pos (mobility_pos _ _) (mobility_pos _ _)

theorem gain_exact (x y : GK.Pos) :
    Real.log (1 + y.val) - Real.log (1 + x.val) =
      gain x y * (Real.log y.val - Real.log x.val) := by
  apply mul_left_cancel₀ (mobility_pos (plusOne x) (plusOne y)).ne'
  change mobility (plusOne x) (plusOne y) *
    (Real.log (plusOne y).val - Real.log (plusOne x).val) = _
  rw [mobility_flux, gain, ← mul_assoc, mul_div_cancel₀ _ (mobility_pos _ _).ne', mobility_flux]
  simp [plusOne]

private theorem gain_ordered {x y : GK.Pos} {m : ℝ}
    (hxy : x.val < y.val) (hm : y.val ≤ m) : gain x y ≤ m / (1 + m) := by
  let F := fun t : ℝ => Real.log (1 + Real.exp t)
  have hd (t : ℝ) : HasDerivAt F (Real.exp t / (1 + Real.exp t)) t :=
    ((Real.hasDerivAt_exp t).const_add 1).log (by positivity)
  have hlog := Real.log_lt_log x.property hxy
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope F hlog
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
  rw [(hd t).deriv] at he
  unfold F at he
  rw [Real.exp_log y.property, Real.exp_log x.property, gain_exact,
      mul_div_cancel_right₀ _ (sub_pos.mpr hlog).ne'] at he
  have hle := ((Real.lt_log_iff_exp_lt y.property).mp ht.2).le.trans hm
  rw [← he]
  apply (div_le_div_iff₀ (by positivity) (by linarith [y.property])).mpr
  linarith

theorem mobility_comm (x y : GK.Pos) : mobility x y = mobility y x := by
  by_cases h : x = y
  · subst y
    rfl
  rw [mobility, mobility, if_neg h, if_neg (Ne.symm h),
    Means.logarithmic_pair, Means.logarithmic_pair, ← neg_sub y.val x.val,
    ← neg_sub (Real.log y.val) (Real.log x.val), neg_div_neg_eq]

theorem gain_cap {x y : GK.Pos} {m : ℝ} (hx : x.val ≤ m) (hy : y.val ≤ m) :
    gain x y ≤ m / (1 + m) := by
  rcases lt_trichotomy x.val y.val with h | h | h
  · exact gain_ordered h hy
  · have e : x = y := Subtype.ext h
    subst y
    rw [gain, mobility_self, mobility_self]
    change x.val / (1 + x.val) ≤ _
    apply (div_le_div_iff₀ (add_pos one_pos x.property) (by linarith [x.property])).mpr
    linarith
  · rw [gain, mobility_comm x, mobility_comm (plusOne x)]
    exact gain_ordered h hx

variable {ι : Type*} [Fintype ι]

/-- Logarithm of the outgoing ratio for activity z and a finite family of child ratios. -/
def logMessage (z : GK.Pos) (x : ι → GK.Pos) :=
  Real.log z.val - ∑ i, Real.log (1 + (x i).val)

theorem message_error (z : GK.Pos) (x y : ι → GK.Pos) (m : ι → ℝ)
    (hx : ∀ i, (x i).val ≤ m i) (hy : ∀ i, (y i).val ≤ m i) :
    |logMessage z x - logMessage z y| ≤
      ∑ i, (m i / (1 + m i)) * |Real.log (y i).val - Real.log (x i).val| := by
  unfold logMessage
  rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  rw [gain_exact, abs_mul, abs_of_pos (gain_pos _ _)]
  exact mul_le_mul_of_nonneg_right (gain_cap (hx i) (hy i)) (abs_nonneg _)

end Messages
end GK.Research
