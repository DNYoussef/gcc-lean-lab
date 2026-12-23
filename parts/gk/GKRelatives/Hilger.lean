import GrossmanKatz

/-!
# Hilger differentiation on arbitrary time scales

A time scale is a nonempty closed subset of ℝ. The punctured-neighborhood
test in Active removes an isolated maximum. All functions are ambient
representatives and the delta derivative reads only values on the time scale.
The little-o condition is Hilger's epsilon test written with reversed signs.

On a clock with gaps, a single derivative test handles both slopes and finite
differences. Let sigma be the first later time, or t itself when later times
approach t or there are none. Compare f(s) with a line through the value at
sigma as s approaches t along the clock. At an active time with sigma equal to t,
this is the derivative test restricted to the clock. If sigma is later, the line must pass
through the value at t too. Continuity at t then suffices for the resulting
secant slope to be the derivative.

Remark 2.3 of [Bohner2022] records the continuity, quotient, dense limit and
jump formulas for vector-valued functions. Here the functions are real-valued.
The proof derives the exact jump by testing the error at t, then uses this
identity to show continuity. The product rule shifts one factor to the next time
as in Section 2 of [Agarwal2007]. That paper assumes time scales unbounded above.
Here we also handle a finite last time if it is approached by other times.

## References
[Bohner2022] M. Bohner, V. Lupulescu, D. O'Regan and W. A. Azhar,
"Vector-valued functions on time scales and random differential equations",
Computational and Applied Mathematics, 2022. doi:10.1007/s40314-022-01860-z
[Agarwal2007] R. P. Agarwal, M. Bohner and S. R. Grace,
"Oscillation criteria for first-order forced nonlinear dynamic equations",
Canadian Applied Mathematics Quarterly, 2007.
-/

noncomputable section
open Filter Set Topology Asymptotics MeasureTheory
namespace GK.Hilger

/-- A nonempty set of allowed times containing all its limit points. -/
structure TimeScale where
  carrier : Set ℝ
  nonempty : carrier.Nonempty
  closed : IsClosed carrier

variable (T : TimeScale) {t s a b : ℝ} {f g : ℝ → ℝ} {d e : ℝ}
open scoped Classical

/-- The infimum of allowed times strictly after t, with t as the fallback if there are none. -/
def sigma (t : ℝ) : ℝ :=
  if (T.carrier ∩ Ioi t).Nonempty then sInf (T.carrier ∩ Ioi t) else t

/-- The graininess is the length of the forward jump. It can be zero. -/
def grain (t : ℝ) := sigma T t - t

/-- An allowed time supports a slope test if it has a forward jump or other allowed times arbitrarily
close to it. -/
def Active (t : ℝ) : Prop :=
  t ∈ T.carrier ∧ (sigma T t ≠ t ∨ (𝓝[T.carrier \ {t}] t).NeBot)

/-- The forward jump never moves backwards, even for a starting point outside the time scale. -/
theorem le_sigma (t : ℝ) : t ≤ sigma T t := by
  unfold sigma
  -- Every later time is bounded below by t. With no later time the fallback is equality.
  split
  · next h => exact le_csInf h (fun _ hu => hu.2.le)
  · exact le_rfl

/-- The graininess is nonnegative because the jump cannot move left. -/
theorem grain_nonneg (t : ℝ) : 0 ≤ grain T t := sub_nonneg.mpr (le_sigma T t)

/-- Starting from an allowed time, the forward jump stays on the time scale. -/
theorem sigma_mem (ht : t ∈ T.carrier) : sigma T t ∈ T.carrier := by
  unfold sigma
  split
  · next h =>
    -- The infimum is in the closure of the later times. The closed carrier contains that closure.
    exact closure_minimal inter_subset_left T.closed
      (csInf_mem_closure h ⟨t, fun _ hu => hu.2.le⟩)
  -- If there is no later time, the starting time itself is allowed.
  · exact ht

/-- Every later allowed time bounds the forward jump from above by the definition of infimum. -/
theorem sigma_le (hs : s ∈ T.carrier) (h : t < s) : sigma T t ≤ s := by
  have hm : s ∈ T.carrier ∩ Ioi t := ⟨hs,h⟩
  rw [sigma, if_pos (Set.nonempty_of_mem hm)]
  exact csInf_le ⟨t, fun _ hu => hu.2.le⟩ hm

/-- If s is the least allowed time strictly after t, the forward jump lands there. -/
theorem sigma_eq_of_next (hs : s ∈ T.carrier) (h : t < s)
    (hnext : ∀ z ∈ T.carrier, t < z → s ≤ z) : sigma T t = s := by
  -- Membership gives the upper bound. Minimality makes s a lower bound for all later times.
  refine le_antisymm (sigma_le T hs h) ?_
  have hm : s ∈ T.carrier ∩ Ioi t := ⟨hs,h⟩
  rw [sigma, if_pos (Set.nonempty_of_mem hm)]
  exact le_csInf (Set.nonempty_of_mem hm) fun z hz => hnext z hz.1 hz.2

/-- At a dense point with a later time, arbitrarily close later times exist. -/
theorem right_dense (hb : b ∈ T.carrier) (htb : t < b) (hσ : sigma T t = t) :
    (𝓝[T.carrier ∩ Ioi t] t).NeBot := by
  -- The witness b excludes an empty set of later times, so the jump really is their infimum.
  have hn : (T.carrier ∩ Ioi t).Nonempty := ⟨b,hb,htb⟩
  rw [sigma, if_pos hn] at hσ
  -- A nonempty bounded-below set approaches its infimum, which here equals t.
  have h := csInf_mem_closure hn ⟨t,fun _ hu => hu.2.le⟩
  rw [hσ] at h
  exact mem_closure_iff_nhdsWithin_neBot.mp h

/-- Every allowed time before another allowed time is active, even if it has no immediate successor. -/
theorem active_of_lt (ht : t ∈ T.carrier) (hb : b ∈ T.carrier) (htb : t < b) :
    Active T t := by
  refine ⟨ht,or_iff_not_imp_left.mpr fun h => ?_⟩
  -- In the absence of a positive jump the later times approach t, so the punctured test works.
  have h' := right_dense T hb htb (not_ne_iff.mp h)
  exact h'.mono (nhdsWithin_mono t (fun _ hx => ⟨hx.1,hx.2.ne'⟩))

/-- The delta derivative d at an active time t fits a line through the jump value. For every positive
tolerance, the absolute error near t on the scale must be at most that tolerance times the distance to
the jump time. -/
def HasDelta (f : ℝ → ℝ) (d t : ℝ) : Prop :=
  Active T t ∧
    (fun s => f s - f (sigma T t) - (s - sigma T t) * d) =o[𝓝[T.carrier] t]
      fun s => s - sigma T t

variable {T}

/-- At an active point with zero jump, the line is based at t and gives the derivative within the time
scale. -/
theorem dense_iff (ht : Active T t) (hσ : sigma T t = t) :
    HasDelta T f d t ↔ HasDerivWithinAt f d T.carrier t := by
  rw [HasDelta, and_iff_right ht, hσ, hasDerivWithinAt_iff_isLittleO]
  rfl

/-- A delta derivative determines the exact increment across the jump, including a zero increment at zero
grain. -/
theorem HasDelta.jump (h : HasDelta T f d t) :
    f (sigma T t) = f t + grain T t * d := by
  let l := 𝓝[T.carrier] t
  have hi : Tendsto (fun s : ℝ => s) l (𝓝 t) := nhdsWithin_le_nhds
  -- The comparison distance stays bounded near t, so the little-o error tends to zero.
  have hz := h.2.tendsto_zero_of_tendsto (hi.sub_const (sigma T t))
  -- Since t itself is allowed, the constant approach at t forces its error to equal this limit.
  have h0 := tendsto_nhds_unique (hz.mono_left (pure_le_nhdsWithin h.1.1))
    (tendsto_pure_nhds (fun s => f s - f (sigma T t) - (s - sigma T t) * d) t)
  -- Move the two function values to opposite sides and reverse the sign of the time difference.
  unfold grain
  linarith

/-- Delta differentiability implies continuity along the time scale by adding the fitted line back to the
error. -/
theorem HasDelta.continuous (h : HasDelta T f d t) : ContinuousWithinAt f T.carrier t := by
  have hi : Tendsto (fun s : ℝ => s) (𝓝[T.carrier] t) (𝓝 t) := nhdsWithin_le_nhds
  have hj := hi.sub_const (sigma T t)
  -- The error tends to zero. Add the linear term and the constant value at the jump time.
  have hz := ((h.2.tendsto_zero_of_tendsto hj).add (hj.mul_const d)).add_const (f (sigma T t))
  -- The exact jump identity makes the line's limiting value equal to f at t.
  have he : 0 + (t - sigma T t) * d + f (sigma T t) = f t := by
    rw [h.jump, grain]
    ring
  -- Cancelling the subtracted terms recovers the original function on the left.
  rw [he] at hz
  simpa only [sub_add_cancel] using hz

/-- At an allowed time with a positive jump, continuity on the scale and the exact jump formula
characterize delta differentiability. -/
theorem scattered_iff (ht : t ∈ T.carrier) (hσ : sigma T t ≠ t) :
    HasDelta T f d t ↔ ContinuousWithinAt f T.carrier t ∧
      f (sigma T t) = f t + grain T t * d := by
  -- Both conditions have already been deduced from the derivative test.
  refine ⟨fun h => ⟨h.continuous,h.jump⟩, ?_⟩
  rintro ⟨hc,hj⟩
  -- For the converse use the error quotient. Where its denominator vanishes, the error vanishes too.
  refine ⟨⟨ht,Or.inl hσ⟩, (isLittleO_iff_tendsto (by
    intro x h
    rw [sub_eq_zero.mp h]
    ring)).mpr ?_⟩
  -- Continuity gives the numerator limit. Division is valid since the jump is nonzero.
  have hi : Tendsto (fun s : ℝ => s) (𝓝[T.carrier] t) (𝓝 t) := nhdsWithin_le_nhds
  have hm := hi.sub_const (sigma T t)
  have h := ((hc.tendsto.sub_const (f (sigma T t))).sub (hm.mul_const d)).div hm
    (sub_ne_zero.mpr (Ne.symm hσ))
  -- The jump formula cancels the numerator at t, so the quotient tends to zero.
  have he : f t - f (sigma T t) - (t - sigma T t) * d = 0 := by rw [hj, grain]; ring
  rwa [he, zero_div] at h

/-- At an allowed time with positive grain, continuity along the scale gives the forward difference
divided by the grain as the delta derivative. -/
theorem scattered_quotient (ht : t ∈ T.carrier) (hσ : sigma T t ≠ t)
    (hc : ContinuousWithinAt f T.carrier t) :
    HasDelta T f ((f (sigma T t) - f t) / grain T t) t := by
  refine (scattered_iff ht hσ).mpr ⟨hc, ?_⟩
  -- Cancel the nonzero grain in the jump identity and add the initial value back.
  rw [mul_div_cancel₀ _ (show grain T t ≠ 0 from sub_ne_zero.mpr hσ)]
  ring

/-- Two delta derivatives agree, by uniqueness of a slope limit or by cancellation of a nonzero grain. -/
theorem HasDelta.unique (h : HasDelta T f d t) (h' : HasDelta T f e t) : d = e := by
  by_cases hs : sigma T t = t
  -- At zero grain, activity ensures that other points approach t, so the slope limit is unique.
  · haveI := h.1.2.resolve_left (not_not.mpr hs)
    exact tendsto_nhds_unique
      (hasDerivWithinAt_iff_tendsto_slope.mp ((dense_iff h.1 hs).mp h))
      (hasDerivWithinAt_iff_tendsto_slope.mp ((dense_iff h.1 hs).mp h'))
  -- At positive grain, the same increment equals the grain times either derivative.
  · exact mul_left_cancel₀ (show grain T t ≠ 0 from sub_ne_zero.mpr hs)
      (add_left_cancel (h.jump.symm.trans h'.jump))

/-- The delta derivative of a sum of two delta differentiable functions is the sum of their derivatives.
-/
theorem HasDelta.add (hf : HasDelta T f d t) (hg : HasDelta T g e t) :
    HasDelta T (fun x => f x + g x) (d+e) t := by
  by_cases hs : sigma T t = t
  -- At zero grain add the derivatives within the scale.
  · exact (dense_iff hf.1 hs).mpr (((dense_iff hf.1 hs).mp hf).add ((dense_iff hg.1 hs).mp hg))
  -- Across a gap add the continuous functions and factor the common grain out of their increments.
  · exact (scattered_iff hf.1.1 hs).mpr ⟨hf.continuous.add hg.continuous, by
      rw [hf.jump, hg.jump]; ring⟩

/-- For two delta differentiable functions, subtract their delta derivatives to differentiate the
difference. -/
theorem HasDelta.sub (hf : HasDelta T f d t) (hg : HasDelta T g e t) :
    HasDelta T (fun x => f x - g x) (d-e) t := by
  by_cases hs : sigma T t = t
  -- At zero grain subtract the derivatives within the scale.
  · exact (dense_iff hf.1 hs).mpr (((dense_iff hf.1 hs).mp hf).sub ((dense_iff hg.1 hs).mp hg))
  -- Across a gap subtract the jump identities and collect the common grain.
  · exact (scattered_iff hf.1.1 hs).mpr ⟨hf.continuous.sub hg.continuous, by
      rw [hf.jump, hg.jump]; ring⟩

/-- For a product of delta differentiable functions, the term containing the derivative of g uses the
value of f at the jump time. -/
theorem HasDelta.mul (hf : HasDelta T f d t) (hg : HasDelta T g e t) :
    HasDelta T (fun x => f x * g x) (d * g t + f (sigma T t) * e) t := by
  by_cases hs : sigma T t = t
  -- At zero grain the shifted value is the ordinary one, giving the usual product rule.
  · rw [hs]
    exact (dense_iff hf.1 hs).mpr (((dense_iff hf.1 hs).mp hf).mul ((dense_iff hg.1 hs).mp hg))
  -- Expand the two jump identities. The shifted f absorbs the product of the two increments.
  · exact (scattered_iff hf.1.1 hs).mpr ⟨hf.continuous.mul hg.continuous, by
      rw [hf.jump, hg.jump]; ring⟩

/-- The identity has derivative one at every active point because its linear approximation is exact. -/
theorem delta_id (ht : Active T t) : HasDelta T (fun x => x) 1 t := by
  refine ⟨ht, ?_⟩
  simp only [mul_one, sub_self]
  exact isLittleO_zero _ _

/-- Take every real number as an allowed time to recover ordinary calculus. -/
def realTime : TimeScale := ⟨univ,univ_nonempty,isClosed_univ⟩

/-- Every real time has forward jump equal to itself because larger reals come arbitrarily close. -/
@[simp] theorem realTime_sigma (t : ℝ) : sigma realTime t = t := by
  -- The larger reals form a nonempty open ray whose infimum is its endpoint.
  have h : (realTime.carrier ∩ Ioi t).Nonempty := ⟨t+1,mem_univ _,by simp⟩
  rw [sigma, if_pos h]
  change sInf (univ ∩ Ioi t) = t
  rw [univ_inter, csInf_Ioi]

/-- On the full real line delta differentiation is ordinary differentiation. -/
theorem realTime_iff : HasDelta realTime f d t ↔ HasDerivAt f d t := by
  -- A later time ensures activity, and a derivative within all reals is an unrestricted derivative.
  have ha := active_of_lt realTime (t := t) (mem_univ _) (b := t+1) (mem_univ _) (by linarith)
  rw [dense_iff ha (realTime_sigma t)]
  exact hasDerivWithinAt_univ

/-- A function has generated derivative d at x exactly when its coordinate form has real-time delta
derivative at the decoded input equal to the decoded value of d. -/
theorem generated_iff {A B : Type*} (α : Scale A) (β : Scale B) (f : A → B) (x : A) (d : B) :
    GK.HasD α β f d x ↔ HasDelta realTime (coord α β f) (β.symm d) (α.symm x) :=
  realTime_iff.symm

end GK.Hilger
