import GKRelatives.Hilger

/-!
# The delta integral and both fundamental theorems

Extend the integrand constantly across each missing interval using its left
endpoint. Integration is the ordinary oriented integral of this extension.
These theorems assume continuity relative to the time scale.
-/

noncomputable section
open Filter Set Topology Asymptotics MeasureTheory
open scoped Classical
namespace GK.Hilger
variable (T : TimeScale) {a b t x : ℝ} {f g : ℝ → ℝ}

/-- Extension outside the lower end is immaterial for time-scale endpoints. -/
def floorTime (x : ℝ) := if (T.carrier ∩ Iic x).Nonempty then sSup (T.carrier ∩ Iic x) else x

theorem floor_le (x : ℝ) : floorTime T x ≤ x := by
  unfold floorTime
  split
  · next h => exact csSup_le h (fun _ ht => ht.2)
  · exact le_rfl

theorem le_floor (ht : t ∈ T.carrier) (h : t ≤ x) : t ≤ floorTime T x := by
  have hm : t ∈ T.carrier ∩ Iic x := ⟨ht,h⟩
  rw [floorTime, if_pos (Set.nonempty_of_mem hm)]
  exact le_csSup ⟨x,fun _ hu => hu.2⟩ hm

theorem floor_mem (ht : t ∈ T.carrier) (h : t ≤ x) : floorTime T x ∈ T.carrier := by
  have hm : (T.carrier ∩ Iic x).Nonempty := ⟨t,ht,h⟩
  rw [floorTime, if_pos hm]
  exact ((T.closed.inter isClosed_Iic).csSup_mem hm ⟨x, fun _ hu => hu.2⟩).1

theorem floor_mono : Monotone (floorTime T) := by
  intro x y hxy
  by_cases h : (T.carrier ∩ Iic x).Nonempty
  · obtain ⟨t,ht,h⟩ := h
    exact le_floor T (floor_mem T ht h) ((floor_le T x).trans hxy)
  · rw [floorTime, if_neg h]
    by_cases hy : (T.carrier ∩ Iic y).Nonempty
    · obtain ⟨t,ht,hy⟩ := hy
      have hxt : x < t := lt_of_not_ge (fun ht' => h ⟨t,ht,ht'⟩)
      exact hxt.le.trans (le_floor T ht hy)
    · rwa [floorTime, if_neg hy]

theorem floor_between (ha : a ∈ T.carrier) (hb : b ∈ T.carrier) (hx : x ∈ uIcc a b) :
    floorTime T x ∈ T.carrier ∩ uIcc a b := by
  have hm : min a b ∈ T.carrier := by
    rcases le_total a b with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  exact ⟨floor_mem T hm hx.1, le_floor T hm hx.1, (floor_le T x).trans hx.2⟩

theorem floor_gap (ht : t ∈ T.carrier) (hx : x ∈ Ico t (sigma T t)) : floorTime T x = t := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (le_floor T ht hx.1)
  exact (not_le.mpr hx.2) ((sigma_le T (floor_mem T ht hx.1) h).trans (floor_le T x))

def integral (f : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ x in a..b, f (floorTime T x)

theorem integral_real (f : ℝ → ℝ) (a b : ℝ) :
    integral realTime f a b = ∫ t in a..b, f t := by
  have h (x : ℝ) : floorTime realTime x = x :=
    le_antisymm (floor_le _ x) (le_floor _ (mem_univ _) le_rfl)
  simp only [integral,h]

theorem integral_jump (ht : t ∈ T.carrier) (f : ℝ → ℝ) :
    integral T f t (sigma T t) = grain T t * f t := by
  have he : (∫ x in t..sigma T t, f (floorTime T x)) = ∫ _x in t..sigma T t, f t := by
    rw [intervalIntegral.integral_of_le (le_sigma _ _), intervalIntegral.integral_of_le (le_sigma _ _),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    exact congrArg f (floor_gap T ht ⟨hx.1.le,hx.2⟩)
  rw [integral, he, intervalIntegral.integral_const, smul_eq_mul, grain]

variable {T}

theorem intervalIntegrable (hf : ContinuousOn f T.carrier) (ha : a ∈ T.carrier)
    (hb : b ∈ T.carrier) : IntervalIntegrable (fun x => f (floorTime T x)) volume a b := by
  have hc := isCompact_uIcc (a := a) (b := b)
  obtain ⟨C,hC⟩ := (hc.inter_left T.closed).exists_bound_of_continuousOn
    (hf.mono inter_subset_left)
  let F := T.carrier.piecewise f (fun _ => (0:ℝ))
  have hF : Measurable F := hf.measurable_piecewise continuousOn_const T.closed.measurableSet
  have hm : Measurable (F ∘ floorTime T) := hF.comp (floor_mono T).measurable
  rw [intervalIntegrable_iff]
  have he : ∀ᵐ x ∂volume.restrict (uIoc a b), (F ∘ floorTime T) x = f (floorTime T x) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    simp [F, Set.piecewise, (floor_between T ha hb (uIoc_subset_uIcc hx)).1]
  have hc' : Integrable (fun _ : ℝ => C) (volume.restrict (uIoc a b)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine hc'.mono' (hm.aestronglyMeasurable.congr he) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  exact hC _ (floor_between T ha hb (uIoc_subset_uIcc hx))

theorem integral_append (hf : ContinuousOn f T.carrier) (ha : a ∈ T.carrier)
    (hb : b ∈ T.carrier) (ht : t ∈ T.carrier) :
    integral T f a b + integral T f b t = integral T f a t :=
  intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable hf ha hb)
    (intervalIntegrable hf hb ht)

/-- A relative derivative at dense points and continuity even at jump points. -/
theorem primitive_within (hf : ContinuousOn f T.carrier) (ha : a ∈ T.carrier)
    (ht : t ∈ T.carrier) : HasDerivWithinAt (integral T f a) (f t) T.carrier t := by
  rw [hasDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := Metric.continuousWithinAt_iff.mp (hf t ht) ε hε
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)]
    with s hs hst
  have heq : integral T f a s - integral T f a t - (s-t) • f t =
      ∫ x in t..s, f (floorTime T x) - f t := by
    rw [intervalIntegral.integral_sub (intervalIntegrable hf ht hs) intervalIntegrable_const,
      intervalIntegral.integral_const, ← integral_append hf ha ht hs]
    unfold integral
    simp
  rw [heq, Real.norm_eq_abs (s-t)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  have h := floor_between T ht hs (uIoc_subset_uIcc hx)
  have hl : dist (floorTime T x) t < δ :=
    (Real.dist_le_of_mem_uIcc h.2 left_mem_uIcc).trans_lt (by rwa [dist_comm])
  simpa only [dist_eq_norm] using (he h.1 hl).le

theorem firstFTC (hf : ContinuousOn f T.carrier) (ha : a ∈ T.carrier) (ht : Active T t) :
    HasDelta T (integral T f a) (f t) t := by
  by_cases hs : sigma T t = t
  · exact (dense_iff ht hs).mpr (primitive_within hf ha ht.1)
  · refine (scattered_iff ht.1 hs).mpr ⟨(primitive_within hf ha ht.1).continuousWithinAt, ?_⟩
    rw [← integral_append hf ha ht.1 (sigma_mem T ht.1), integral_jump T ht.1]


theorem delta_const (ht : Active T t) (c : ℝ) : HasDelta T (fun _ => c) 0 t := by
  refine ⟨ht, ?_⟩
  simp only [mul_zero, sub_self]
  exact isLittleO_zero _ _

/-- Comparison with a line. The last point satisfying the inequality
cannot stop before b, whether the next time is a jump or a limit. -/
private theorem zero_delta_le (ha : a ∈ T.carrier) (hb : b ∈ T.carrier) (hab : a < b)
    (hf : ContinuousOn f (T.carrier ∩ Icc a b))
    (hd : ∀ t ∈ T.carrier ∩ Ico a b, HasDelta T f 0 t) : f b ≤ f a := by
  by_contra! h
  let ε := (f b - f a) / (2*(b-a))
  have hba := sub_pos.mpr hab
  have he : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  let S := {x | x ∈ T.carrier ∩ Icc a b ∧ f x ≤ f a + ε*(x-a)}
  have hS : IsClosed S := (T.closed.inter isClosed_Icc).isClosed_le hf (by fun_prop)
  have hn : S.Nonempty := ⟨a, ⟨ha, left_mem_Icc.mpr hab.le⟩, by simp⟩
  have hu : BddAbove S := ⟨b, fun _ hx => hx.1.2.2⟩
  let u := sSup S
  have hm : u ∈ S := hS.csSup_mem hn hu
  have huT := hm.1.1
  have hau := hm.1.2.1
  have hline := hm.2
  have hub : u < b := by
    refine lt_of_le_of_ne hm.1.2.2 ?_
    intro heq
    rw [heq] at hline
    have he' : ε * (2*(b-a)) = f b - f a := div_mul_cancel₀ _ (by positivity)
    linarith
  have hd' := hd u ⟨huT,hau,hub⟩
  suffices ∃ v ∈ S, u < v by
    obtain ⟨v,hv,hlt⟩ := this
    exact (not_lt.mpr (le_csSup hu hv)) hlt
  rcases (le_sigma T u).eq_or_lt with hσ | hσ
  · haveI := right_dense T hb hub hσ.symm
    have hl := hd'.2.def he
    have hl' := hl.filter_mono (nhdsWithin_mono u
      (show T.carrier ∩ Ioi u ⊆ T.carrier from inter_subset_left))
    obtain ⟨v, ⟨⟨hv,hlt⟩,hb'⟩, hV⟩ := ((eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hub))).and hl').exists
    change u < v at hlt
    change v < b at hb'
    simp only [hσ.symm, mul_zero, sub_zero, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt)] at hV
    exact ⟨v, ⟨⟨hv, hau.trans hlt.le,hb'.le⟩, by linarith [le_abs_self (f v - f u)]⟩, hlt⟩
  · refine ⟨sigma T u, ⟨⟨sigma_mem T huT, hau.trans hσ.le, sigma_le T hb hub⟩, ?_⟩, hσ⟩
    rw [hd'.jump,mul_zero,add_zero]
    linarith [mul_pos he (sub_pos.mpr hσ)]

theorem zero_delta (ha : a ∈ T.carrier) (hb : b ∈ T.carrier) (hab : a < b)
    (hf : ContinuousOn f (T.carrier ∩ Icc a b))
    (hd : ∀ t ∈ T.carrier ∩ Ico a b, HasDelta T f 0 t) : f b = f a := by
  refine le_antisymm (zero_delta_le ha hb hab hf hd) ?_
  have h := zero_delta_le ha hb hab ((continuousOn_const : ContinuousOn (fun _ => (0:ℝ)) (T.carrier ∩ Icc a b)).sub hf)
    (fun t ht => by simpa only [sub_zero] using (delta_const (hd t ht).1 0).sub (hd t ht))
  linarith

/-- Integration of the Hilger derivative through arbitrary combinations of gaps and dense pieces. -/
theorem secondFTC (ha : a ∈ T.carrier) (hb : b ∈ T.carrier) (hab : a ≤ b)
    (hf : ContinuousOn f (T.carrier ∩ Icc a b)) (hg : ContinuousOn g T.carrier)
    (hd : ∀ t ∈ T.carrier ∩ Ico a b, HasDelta T f (g t) t) :
    integral T g a b = f b - f a := by
  rcases hab.eq_or_lt with h|h
  · simp [h,integral]
  have hc : ContinuousOn (integral T g a) (T.carrier ∩ Icc a b) :=
    fun t ht => (primitive_within hg ha ht.1).continuousWithinAt.mono inter_subset_left
  have he := zero_delta ha hb h (hf.sub hc)
    (fun t ht => by simpa only [sub_self] using (hd t ht).sub (firstFTC hg ha (hd t ht).1))
  have h0 : integral T g a a = 0 := intervalIntegral.integral_same
  rw [h0] at he
  linarith

end GK.Hilger
