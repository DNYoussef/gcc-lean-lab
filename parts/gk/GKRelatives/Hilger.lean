import GrossmanKatz

/-!
# Hilger differentiation on arbitrary time scales

A time scale is a nonempty closed subset of ℝ. The punctured-neighborhood
test in Active removes an isolated maximum. All functions are ambient
representatives and the delta derivative reads only values on the time scale.
The little-o condition is Hilger's epsilon test written with reversed signs.
-/

noncomputable section
open Filter Set Topology Asymptotics MeasureTheory
namespace GK.Hilger

structure TimeScale where
  carrier : Set ℝ
  nonempty : carrier.Nonempty
  closed : IsClosed carrier

variable (T : TimeScale) {t s a b : ℝ} {f g : ℝ → ℝ} {d e : ℝ}
open scoped Classical

def sigma (t : ℝ) : ℝ :=
  if (T.carrier ∩ Ioi t).Nonempty then sInf (T.carrier ∩ Ioi t) else t

def grain (t : ℝ) := sigma T t - t

def Active (t : ℝ) : Prop :=
  t ∈ T.carrier ∧ (sigma T t ≠ t ∨ (𝓝[T.carrier \ {t}] t).NeBot)

theorem le_sigma (t : ℝ) : t ≤ sigma T t := by
  unfold sigma
  split
  · next h => exact le_csInf h (fun _ hu => hu.2.le)
  · exact le_rfl

theorem grain_nonneg (t : ℝ) : 0 ≤ grain T t := sub_nonneg.mpr (le_sigma T t)

theorem sigma_mem (ht : t ∈ T.carrier) : sigma T t ∈ T.carrier := by
  unfold sigma
  split
  · next h =>
    exact closure_minimal inter_subset_left T.closed
      (csInf_mem_closure h ⟨t, fun _ hu => hu.2.le⟩)
  · exact ht

theorem sigma_le (hs : s ∈ T.carrier) (h : t < s) : sigma T t ≤ s := by
  have hm : s ∈ T.carrier ∩ Ioi t := ⟨hs,h⟩
  rw [sigma, if_pos (Set.nonempty_of_mem hm)]
  exact csInf_le ⟨t, fun _ hu => hu.2.le⟩ hm

theorem sigma_eq_of_next (hs : s ∈ T.carrier) (h : t < s)
    (hnext : ∀ z ∈ T.carrier, t < z → s ≤ z) : sigma T t = s := by
  refine le_antisymm (sigma_le T hs h) ?_
  have hm : s ∈ T.carrier ∩ Ioi t := ⟨hs,h⟩
  rw [sigma, if_pos (Set.nonempty_of_mem hm)]
  exact le_csInf (Set.nonempty_of_mem hm) fun z hz => hnext z hz.1 hz.2

/-- At a dense point with a later time, arbitrarily close later times exist. -/
theorem right_dense (hb : b ∈ T.carrier) (htb : t < b) (hσ : sigma T t = t) :
    (𝓝[T.carrier ∩ Ioi t] t).NeBot := by
  have hn : (T.carrier ∩ Ioi t).Nonempty := ⟨b,hb,htb⟩
  rw [sigma, if_pos hn] at hσ
  have h := csInf_mem_closure hn ⟨t,fun _ hu => hu.2.le⟩
  rw [hσ] at h
  exact mem_closure_iff_nhdsWithin_neBot.mp h

theorem active_of_lt (ht : t ∈ T.carrier) (hb : b ∈ T.carrier) (htb : t < b) :
    Active T t := by
  refine ⟨ht,or_iff_not_imp_left.mpr fun h => ?_⟩
  have h' := right_dense T hb htb (not_ne_iff.mp h)
  exact h'.mono (nhdsWithin_mono t (fun _ hx => ⟨hx.1,hx.2.ne'⟩))

def HasDelta (f : ℝ → ℝ) (d t : ℝ) : Prop :=
  Active T t ∧
    (fun s => f s - f (sigma T t) - (s - sigma T t) * d) =o[𝓝[T.carrier] t]
      fun s => s - sigma T t

variable {T}

theorem dense_iff (ht : Active T t) (hσ : sigma T t = t) :
    HasDelta T f d t ↔ HasDerivWithinAt f d T.carrier t := by
  rw [HasDelta, and_iff_right ht, hσ, hasDerivWithinAt_iff_isLittleO]
  rfl

theorem HasDelta.jump (h : HasDelta T f d t) :
    f (sigma T t) = f t + grain T t * d := by
  let l := 𝓝[T.carrier] t
  have hi : Tendsto (fun s : ℝ => s) l (𝓝 t) := nhdsWithin_le_nhds
  have hz := h.2.tendsto_zero_of_tendsto (hi.sub_const (sigma T t))
  have h0 := tendsto_nhds_unique (hz.mono_left (pure_le_nhdsWithin h.1.1))
    (tendsto_pure_nhds (fun s => f s - f (sigma T t) - (s - sigma T t) * d) t)
  unfold grain
  linarith

theorem HasDelta.continuous (h : HasDelta T f d t) : ContinuousWithinAt f T.carrier t := by
  have hi : Tendsto (fun s : ℝ => s) (𝓝[T.carrier] t) (𝓝 t) := nhdsWithin_le_nhds
  have hj := hi.sub_const (sigma T t)
  have hz := ((h.2.tendsto_zero_of_tendsto hj).add (hj.mul_const d)).add_const (f (sigma T t))
  have he : 0 + (t - sigma T t) * d + f (sigma T t) = f t := by
    rw [h.jump, grain]
    ring
  rw [he] at hz
  simpa only [sub_add_cancel] using hz

theorem scattered_iff (ht : t ∈ T.carrier) (hσ : sigma T t ≠ t) :
    HasDelta T f d t ↔ ContinuousWithinAt f T.carrier t ∧
      f (sigma T t) = f t + grain T t * d := by
  refine ⟨fun h => ⟨h.continuous,h.jump⟩, ?_⟩
  rintro ⟨hc,hj⟩
  refine ⟨⟨ht,Or.inl hσ⟩, (isLittleO_iff_tendsto (by
    intro x h
    rw [sub_eq_zero.mp h]
    ring)).mpr ?_⟩
  have hi : Tendsto (fun s : ℝ => s) (𝓝[T.carrier] t) (𝓝 t) := nhdsWithin_le_nhds
  have hm := hi.sub_const (sigma T t)
  have h := ((hc.tendsto.sub_const (f (sigma T t))).sub (hm.mul_const d)).div hm
    (sub_ne_zero.mpr (Ne.symm hσ))
  have he : f t - f (sigma T t) - (t - sigma T t) * d = 0 := by rw [hj, grain]; ring
  rwa [he, zero_div] at h

theorem scattered_quotient (ht : t ∈ T.carrier) (hσ : sigma T t ≠ t)
    (hc : ContinuousWithinAt f T.carrier t) :
    HasDelta T f ((f (sigma T t) - f t) / grain T t) t := by
  refine (scattered_iff ht hσ).mpr ⟨hc, ?_⟩
  rw [mul_div_cancel₀ _ (show grain T t ≠ 0 from sub_ne_zero.mpr hσ)]
  ring

theorem HasDelta.unique (h : HasDelta T f d t) (h' : HasDelta T f e t) : d = e := by
  by_cases hs : sigma T t = t
  · haveI := h.1.2.resolve_left (not_not.mpr hs)
    exact tendsto_nhds_unique
      (hasDerivWithinAt_iff_tendsto_slope.mp ((dense_iff h.1 hs).mp h))
      (hasDerivWithinAt_iff_tendsto_slope.mp ((dense_iff h.1 hs).mp h'))
  · exact mul_left_cancel₀ (show grain T t ≠ 0 from sub_ne_zero.mpr hs)
      (add_left_cancel (h.jump.symm.trans h'.jump))

theorem HasDelta.add (hf : HasDelta T f d t) (hg : HasDelta T g e t) :
    HasDelta T (fun x => f x + g x) (d+e) t := by
  by_cases hs : sigma T t = t
  · exact (dense_iff hf.1 hs).mpr (((dense_iff hf.1 hs).mp hf).add ((dense_iff hg.1 hs).mp hg))
  · exact (scattered_iff hf.1.1 hs).mpr ⟨hf.continuous.add hg.continuous, by
      rw [hf.jump, hg.jump]; ring⟩

theorem HasDelta.sub (hf : HasDelta T f d t) (hg : HasDelta T g e t) :
    HasDelta T (fun x => f x - g x) (d-e) t := by
  by_cases hs : sigma T t = t
  · exact (dense_iff hf.1 hs).mpr (((dense_iff hf.1 hs).mp hf).sub ((dense_iff hg.1 hs).mp hg))
  · exact (scattered_iff hf.1.1 hs).mpr ⟨hf.continuous.sub hg.continuous, by
      rw [hf.jump, hg.jump]; ring⟩

theorem HasDelta.mul (hf : HasDelta T f d t) (hg : HasDelta T g e t) :
    HasDelta T (fun x => f x * g x) (d * g t + f (sigma T t) * e) t := by
  by_cases hs : sigma T t = t
  · rw [hs]
    exact (dense_iff hf.1 hs).mpr (((dense_iff hf.1 hs).mp hf).mul ((dense_iff hg.1 hs).mp hg))
  · exact (scattered_iff hf.1.1 hs).mpr ⟨hf.continuous.mul hg.continuous, by
      rw [hf.jump, hg.jump]; ring⟩

theorem delta_id (ht : Active T t) : HasDelta T (fun x => x) 1 t := by
  refine ⟨ht, ?_⟩
  simp only [mul_one, sub_self]
  exact isLittleO_zero _ _

def realTime : TimeScale := ⟨univ,univ_nonempty,isClosed_univ⟩

@[simp] theorem realTime_sigma (t : ℝ) : sigma realTime t = t := by
  have h : (realTime.carrier ∩ Ioi t).Nonempty := ⟨t+1,mem_univ _,by simp⟩
  rw [sigma, if_pos h]
  change sInf (univ ∩ Ioi t) = t
  rw [univ_inter, csInf_Ioi]

theorem realTime_iff : HasDelta realTime f d t ↔ HasDerivAt f d t := by
  have ha := active_of_lt realTime (t := t) (mem_univ _) (b := t+1) (mem_univ _) (by linarith)
  rw [dense_iff ha (realTime_sigma t)]
  exact hasDerivWithinAt_univ

theorem generated_iff {A B : Type*} (α : Scale A) (β : Scale B) (f : A → B) (x : A) (d : B) :
    GK.HasD α β f d x ↔ HasDelta realTime (coord α β f) (β.symm d) (α.symm x) :=
  realTime_iff.symm

end GK.Hilger
