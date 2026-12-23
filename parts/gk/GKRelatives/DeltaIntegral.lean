import GKRelatives.Hilger

/-!
# The delta integral and both fundamental theorems

Extend the integrand constantly across each missing interval using its left
endpoint. Integration is the ordinary oriented integral of this extension.
These theorems assume continuity relative to the time scale.

The extension holds the last available sample until the next one. A gap of
length h starting at t therefore contributes h times f(t) in forward order.
For a continuous integrand, the primitive has delta derivative f at every
active time. For the converse, subtract that primitive from a function with
the prescribed derivative. A line of small positive slope shows that the
difference cannot increase between the endpoints. Negating it rules out a
decrease as well.

Equation (2.2) and Proposition 2.5 of [Bohner2022] give the constant extension
and the integral formula on bounded time scales. Here we take the formula as
the definition on intervals with endpoints in the time scale. Theorem 3.14(a)
treats Bochner integrable functions and gives an almost everywhere derivative.
Both proofs compute the increment across a jump. Here continuity controls the
integrand throughout each short interval, giving the pointwise result.
Theorem 3.15 assumes delta absolute continuity and a derivative almost
everywhere. Its vector argument uses variation and linear functionals.
Here the scalar endpoint formula assumes continuity on the closed portion
of the scale and a continuous integrand on the scale that gives the derivative
from the left endpoint up to but excluding the right endpoint.

## References
[Bohner2022] M. Bohner, V. Lupulescu, D. O'Regan and W. A. Azhar,
"Vector-valued functions on time scales and random differential equations",
Computational and Applied Mathematics, 2022. doi:10.1007/s40314-022-01860-z
-/

noncomputable section
open Filter Set Topology Asymptotics MeasureTheory
open scoped Classical
namespace GK.Hilger
variable (T : TimeScale) {a b t x : ℝ} {f g : ℝ → ℝ}

/-- Use the latest sample time at or before x if there is one, and x otherwise.
Extension outside the lower end is immaterial for time-scale endpoints. -/
def floorTime (x : ℝ) := if (T.carrier ∩ Iic x).Nonempty then sSup (T.carrier ∩ Iic x) else x

/-- The last sample at or before x cannot exceed x. Without any such sample the fallback is x. -/
theorem floor_le (x : ℝ) : floorTime T x ≤ x := by
  unfold floorTime
  -- The supremum is bounded by x in the nonempty case. Otherwise the definition returns x.
  split
  · next h => exact csSup_le h (fun _ ht => ht.2)
  · exact le_rfl

/-- Any allowed time t at or before x is a candidate and so is bounded above by the floor. -/
theorem le_floor (ht : t ∈ T.carrier) (h : t ≤ x) : t ≤ floorTime T x := by
  have hm : t ∈ T.carrier ∩ Iic x := ⟨ht,h⟩
  rw [floorTime, if_pos (Set.nonempty_of_mem hm)]
  exact le_csSup ⟨x,fun _ hu => hu.2⟩ hm

/-- Given an allowed time at or before x, closedness puts the supremum of the candidates on the scale. -/
theorem floor_mem (ht : t ∈ T.carrier) (h : t ≤ x) : floorTime T x ∈ T.carrier := by
  have hm : (T.carrier ∩ Iic x).Nonempty := ⟨t,ht,h⟩
  rw [floorTime, if_pos hm]
  exact ((T.closed.inter isClosed_Iic).csSup_mem hm ⟨x, fun _ hu => hu.2⟩).1

/-- Moving the cutoff to the right cannot move the last sample to the left. -/
theorem floor_mono : Monotone (floorTime T) := by
  intro x y hxy
  -- An existing floor is an allowed candidate at the later cutoff.
  by_cases h : (T.carrier ∩ Iic x).Nonempty
  · obtain ⟨t,ht,h⟩ := h
    exact le_floor T (floor_mem T ht h) ((floor_le T x).trans hxy)
  -- With no earlier candidate the floor is x. Every newly available time must exceed x.
  · rw [floorTime, if_neg h]
    by_cases hy : (T.carrier ∩ Iic y).Nonempty
    · obtain ⟨t,ht,hy⟩ := hy
      have hxt : x < t := lt_of_not_ge (fun ht' => h ⟨t,ht,ht'⟩)
      exact hxt.le.trans (le_floor T ht hy)
    -- If both sets are empty the floors are just the two cutoffs.
    · rwa [floorTime, if_neg hy]

/-- Between two allowed endpoints, in either order, the floor stays on the scale between them. -/
theorem floor_between (ha : a ∈ T.carrier) (hb : b ∈ T.carrier) (hx : x ∈ uIcc a b) :
    floorTime T x ∈ T.carrier ∩ uIcc a b := by
  -- The smaller endpoint belongs to the scale, so it serves as a lower bound for the floor.
  have hm : min a b ∈ T.carrier := by
    rcases le_total a b with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  -- The upper bound follows because the floor never exceeds the input.
  exact ⟨floor_mem T hm hx.1, le_floor T hm hx.1, (floor_le T x).trans hx.2⟩

/-- From an allowed t up to but excluding its forward jump, the floor stays at t. A larger floor would be
an allowed time before the first possible successor. -/
theorem floor_gap (ht : t ∈ T.carrier) (hx : x ∈ Ico t (sigma T t)) : floorTime T x = t := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (le_floor T ht hx.1)
  exact (not_le.mpr hx.2) ((sigma_le T (floor_mem T ht hx.1) h).trans (floor_le T x))

/-- Integrate the held samples over an oriented interval. As with Lean's interval integral, this
expression is defined even without a proof of integrability. -/
def integral (f : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ x in a..b, f (floorTime T x)

/-- On the real line every point is its own floor, giving the usual oriented interval integral. -/
theorem integral_real (f : ℝ → ℝ) (a b : ℝ) :
    integral realTime f a b = ∫ t in a..b, f t := by
  have h (x : ℝ) : floorTime realTime x = x :=
    le_antisymm (floor_le _ x) (le_floor _ (mem_univ _) le_rfl)
  simp only [integral,h]

/-- Across one forward jump from an allowed time the integral is the grain times the initial value. -/
theorem integral_jump (ht : t ∈ T.carrier) (f : ℝ → ℝ) :
    integral T f t (sigma T t) = grain T t * f t := by
  -- Removing the endpoints does not change a Lebesgue integral, even when the interval is empty.
  have he : (∫ x in t..sigma T t, f (floorTime T x)) = ∫ _x in t..sigma T t, f t := by
    rw [intervalIntegral.integral_of_le (le_sigma _ _), intervalIntegral.integral_of_le (le_sigma _ _),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    -- Every point in the open gap has floor t, so the integrand is constant there.
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    exact congrArg f (floor_gap T ht ⟨hx.1.le,hx.2⟩)
  -- Integrating this constant multiplies it by the length of the jump.
  rw [integral, he, intervalIntegral.integral_const, smul_eq_mul, grain]

variable {T}

/-- Continuity on the time scale makes the held function integrable between any two allowed endpoints. -/
theorem intervalIntegrable (hf : ContinuousOn f T.carrier) (ha : a ∈ T.carrier)
    (hb : b ∈ T.carrier) : IntervalIntegrable (fun x => f (floorTime T x)) volume a b := by
  -- Compactness bounds f on the closed portion of the time scale between the endpoints.
  have hc := isCompact_uIcc (a := a) (b := b)
  obtain ⟨C,hC⟩ := (hc.inter_left T.closed).exists_bound_of_continuousOn
    (hf.mono inter_subset_left)
  -- Set f to zero off the scale for measurability, then compose with the monotone floor.
  let F := T.carrier.piecewise f (fun _ => (0:ℝ))
  have hF : Measurable F := hf.measurable_piecewise continuousOn_const T.closed.measurableSet
  have hm : Measurable (F ∘ floorTime T) := hF.comp (floor_mono T).measurable
  rw [intervalIntegrable_iff]
  -- On this interval every floor is on the scale, so those extra zero values are never used.
  have he : ∀ᵐ x ∂volume.restrict (uIoc a b), (F ∘ floorTime T) x = f (floorTime T x) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    simp [F, Set.piecewise, (floor_between T ha hb (uIoc_subset_uIcc hx)).1]
  -- The bound is integrable over a finite interval. Domination now gives integrability.
  have hc' : Integrable (fun _ : ℝ => C) (volume.restrict (uIoc a b)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine hc'.mono' (hm.aestronglyMeasurable.congr he) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  exact hC _ (floor_between T ha hb (uIoc_subset_uIcc hx))

/-- For a continuous integrand on the scale, integrals through three allowed times add in any order by
the ordinary rule for oriented intervals. -/
theorem integral_append (hf : ContinuousOn f T.carrier) (ha : a ∈ T.carrier)
    (hb : b ∈ T.carrier) (ht : t ∈ T.carrier) :
    integral T f a b + integral T f b t = integral T f a t :=
  intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable hf ha hb)
    (intervalIntegrable hf hb ht)

/-- The primitive of a continuous integrand, based at an allowed time a, has derivative f(t)
within the scale at each allowed time t. At an isolated point this test alone does not select
a unique slope. Even at jump points it supplies continuity for the delta derivative test. -/
theorem primitive_within (hf : ContinuousOn f T.carrier) (ha : a ∈ T.carrier)
    (ht : t ∈ T.carrier) : HasDerivWithinAt (integral T f a) (f t) T.carrier t := by
  -- For the ordinary derivative within the scale we need an error bounded by tolerance times distance.
  rw [hasDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  -- Continuity supplies one radius that controls all allowed samples near t.
  obtain ⟨δ,hδ,he⟩ := Metric.continuousWithinAt_iff.mp (hf t ht) ε hε
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)]
    with s hs hst
  -- Subtract the rectangle of height f(t) from the increment, leaving the integrated deviation.
  have heq : integral T f a s - integral T f a t - (s-t) • f t =
      ∫ x in t..s, f (floorTime T x) - f t := by
    rw [intervalIntegral.integral_sub (intervalIntegrable hf ht hs) intervalIntegrable_const,
      intervalIntegral.integral_const, ← integral_append hf ha ht hs]
    unfold integral
    simp
  -- Bound the integral by interval length times a uniform bound on the deviation.
  rw [heq, Real.norm_eq_abs (s-t)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  -- The floor lies between t and s, so it is an allowed sample inside the chosen radius.
  have h := floor_between T ht hs (uIoc_subset_uIcc hx)
  have hl : dist (floorTime T x) t < δ :=
    (Real.dist_le_of_mem_uIcc h.2 left_mem_uIcc).trans_lt (by rwa [dist_comm])
  simpa only [dist_eq_norm] using (he h.1 hl).le

/-- Starting at any allowed time, integrating a continuous function on the scale and taking the delta
derivative recovers the function at every active time. -/
theorem firstFTC (hf : ContinuousOn f T.carrier) (ha : a ∈ T.carrier) (ht : Active T t) :
    HasDelta T (integral T f a) (f t) t := by
  by_cases hs : sigma T t = t
  -- At zero grain use the derivative within the scale.
  · exact (dense_iff ht hs).mpr (primitive_within hf ha ht.1)
  -- At positive grain use its continuity consequence and add the exact integral over the jump.
  · refine (scattered_iff ht.1 hs).mpr ⟨(primitive_within hf ha ht.1).continuousWithinAt, ?_⟩
    rw [← integral_append hf ha ht.1 (sigma_mem T ht.1), integral_jump T ht.1]


/-- The constant function has delta derivative zero at each active time since its error is identically
zero. -/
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
  -- If the endpoint value rises, choose half the positive secant slope as the comparison slope.
  let ε := (f b - f a) / (2*(b-a))
  have hba := sub_pos.mpr hab
  have he : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  -- The times at or below the line form a closed bounded set containing a, so it has a last point.
  let S := {x | x ∈ T.carrier ∩ Icc a b ∧ f x ≤ f a + ε*(x-a)}
  have hS : IsClosed S := (T.closed.inter isClosed_Icc).isClosed_le hf (by fun_prop)
  have hn : S.Nonempty := ⟨a, ⟨ha, left_mem_Icc.mpr hab.le⟩, by simp⟩
  have hu : BddAbove S := ⟨b, fun _ hx => hx.1.2.2⟩
  let u := sSup S
  have hm : u ∈ S := hS.csSup_mem hn hu
  have huT := hm.1.1
  have hau := hm.1.2.1
  have hline := hm.2
  -- At b the line has covered only half the rise. Its last admissible point u must be earlier.
  have hub : u < b := by
    refine lt_of_le_of_ne hm.1.2.2 ?_
    intro heq
    rw [heq] at hline
    have he' : ε * (2*(b-a)) = f b - f a := div_mul_cancel₀ _ (by positivity)
    linarith
  -- The derivative vanishes at u. Any later point below or on the line contradicts maximality.
  have hd' := hd u ⟨huT,hau,hub⟩
  suffices ∃ v ∈ S, u < v by
    obtain ⟨v,hv,hlt⟩ := this
    exact (not_lt.mpr (le_csSup hu hv)) hlt
  rcases (le_sigma T u).eq_or_lt with hσ | hσ
  -- At zero grain there are later times arbitrarily close to u since b is later.
  · haveI := right_dense T hb hub hσ.symm
    have hl := hd'.2.def he
    have hl' := hl.filter_mono (nhdsWithin_mono u
      (show T.carrier ∩ Ioi u ⊆ T.carrier from inter_subset_left))
    -- Pick one before b where the derivative test bounds the change by slope times distance.
    obtain ⟨v, ⟨⟨hv,hlt⟩,hb'⟩, hV⟩ := ((eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hub))).and hl').exists
    change u < v at hlt
    change v < b at hb'
    -- The signed change is at most its absolute value, so v still lies on or below the line.
    simp only [hσ.symm, mul_zero, sub_zero, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt)] at hV
    exact ⟨v, ⟨⟨hv, hau.trans hlt.le,hb'.le⟩, by linarith [le_abs_self (f v - f u)]⟩, hlt⟩
  -- A positive jump reaches no further than b. The function stays fixed while the line rises.
  · refine ⟨sigma T u, ⟨⟨sigma_mem T huT, hau.trans hσ.le, sigma_le T hb hub⟩, ?_⟩, hσ⟩
    rw [hd'.jump,mul_zero,add_zero]
    linarith [mul_pos he (sub_pos.mpr hσ)]

/-- For allowed a below b, continuity on the closed portion and zero delta derivative there except
possibly at b force equal endpoint values. -/
theorem zero_delta (ha : a ∈ T.carrier) (hb : b ∈ T.carrier) (hab : a < b)
    (hf : ContinuousOn f (T.carrier ∩ Icc a b))
    (hd : ∀ t ∈ T.carrier ∩ Ico a b, HasDelta T f 0 t) : f b = f a := by
  refine le_antisymm (zero_delta_le ha hb hab hf hd) ?_
  -- Apply the same comparison to zero minus f to get the reverse inequality.
  have h := zero_delta_le ha hb hab ((continuousOn_const : ContinuousOn (fun _ => (0:ℝ)) (T.carrier ∩ Icc a b)).sub hf)
    (fun t ht => by simpa only [sub_zero] using (delta_const (hd t ht).1 0).sub (hd t ht))
  linarith

/-- Integration of the Hilger derivative through arbitrary combinations of gaps and dense pieces.
For ordered endpoints on the scale, assume f is continuous on the closed portion and g is continuous
on the scale. If g gives the delta derivative on the portion excluding b, its integral recovers
the increment of f. -/
theorem secondFTC (ha : a ∈ T.carrier) (hb : b ∈ T.carrier) (hab : a ≤ b)
    (hf : ContinuousOn f (T.carrier ∩ Icc a b)) (hg : ContinuousOn g T.carrier)
    (hd : ∀ t ∈ T.carrier ∩ Ico a b, HasDelta T f (g t) t) :
    integral T g a b = f b - f a := by
  -- With equal endpoints both sides vanish. Otherwise form the difference with the primitive.
  rcases hab.eq_or_lt with h|h
  · simp [h,integral]
  -- Continuity of the primitive on the scale restricts to the closed portion under consideration.
  have hc : ContinuousOn (integral T g a) (T.carrier ∩ Icc a b) :=
    fun t ht => (primitive_within hg ha ht.1).continuousWithinAt.mono inter_subset_left
  -- At each allowed time before b the derivatives cancel, so the endpoint differences agree.
  have he := zero_delta ha hb h (hf.sub hc)
    (fun t ht => by simpa only [sub_self] using (hd t ht).sub (firstFTC hg ha (hd t ht).1))
  -- The primitive starts at zero. Rearranging gives precisely the increment of f.
  have h0 : integral T g a a = 0 := intervalIntegral.integral_same
  rw [h0] at he
  linarith

end GK.Hilger
