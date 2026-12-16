import Discovery.Faults

/-! Exact ratio-window test and simultaneous finite compression of the
entire distinguishability curve of a fixed pair of positive signals. -/
noncomputable section
open Finset GK.ShapeTest
namespace Discovery
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {x z : ι → ℝ} {ε : ℝ} {e t : ℕ}

omit [DecidableEq ι] in
theorem ratio_iff (he : 0 ≤ ε) (he' : ε < 1)
    (hx : ∀ i ∈ s, 0 < x i) (hz : ∀ i ∈ s, 0 < z i) :
    Confusable s x z ε ↔ ∀ i ∈ s, ∀ j ∈ s,
      (1-ε)^2 * (x i/z i) ≤ (1+ε)^2 * (x j/z j) := by
  by_cases hs : s.Nonempty
  · rw [confusable_iff hs he he' hx hz]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (hz i hi) (hz j hj)]
  · rw [not_nonempty_iff_eq_empty.mp hs]
    exact ⟨fun _ i hi => False.elim (by simp at hi),
      fun _ => ⟨1,one_pos,x,by simp⟩⟩

/-- The anchor is an upper endpoint in ratio space. -/
def band (s : Finset ι) (x z : ι → ℝ) (ε : ℝ) (k : ι) : Finset ι :=
  s.filter fun i => x i/z i ≤ x k/z k ∧ (1-ε)^2 * (x k/z k) ≤ (1+ε)^2 * (x i/z i)

/-- A linear number of candidate windows suffices. The first alternative
covers the empty schedule and the case where all observations may be lost. -/
theorem collision_iff_band (he : 0 ≤ ε) (he' : ε < 1)
    (hx : ∀ i ∈ s, 0 < x i) (hz : ∀ i ∈ s, 0 < z i) :
    Collision s x z ε e t ↔ s.card ≤ e + 2*t ∨
      ∃ k ∈ s, s.card ≤ (band s x z ε k).card + (e + 2*t) := by
  rw [collision_iff_trim he (fun i hi => (hx i hi).le) (fun i hi => (hz i hi).le)]
  constructor
  · rintro ⟨d,hd,H⟩
    have bound := card_le_card_sdiff_add_card (s := s) (t := d)
    by_cases hs : (s \ d).Nonempty
    · obtain ⟨k,hk,hm⟩ := (s \ d).exists_max_image (fun i => x i/z i) hs
      have test := (ratio_iff he he' (fun i hi => hx i (mem_sdiff.mp hi).1)
        (fun i hi => hz i (mem_sdiff.mp hi).1)).mp H
      have sub : s \ d ⊆ band s x z ε k := fun i hi =>
        mem_filter.mpr ⟨(mem_sdiff.mp hi).1, hm i hi, test k hk i hi⟩
      have := card_le_card sub
      exact .inr ⟨k,(mem_sdiff.mp hk).1,by omega⟩
    · rw [not_nonempty_iff_eq_empty.mp hs,card_empty] at bound
      exact .inl (by omega)
  · rintro (h|⟨k,_,hk⟩)
    · exact ⟨s,h,1,one_pos,x,by simp⟩
    · have sub : band s x z ε k ⊆ s := filter_subset _ _
      have sub' : s \ (s \ band s x z ε k) ⊆ band s x z ε k := by
        intro i hi
        have h := mem_sdiff.mp hi
        exact by_contra fun hn => h.2 (mem_sdiff.mpr ⟨h.1, hn⟩)
      refine ⟨s \ band s x z ε k, by rw [card_sdiff_of_subset sub]; omega, ?_⟩
      apply (ratio_iff he he' (fun i hi => hx i (sub (sub' hi)))
        (fun i hi => hz i (sub (sub' hi)))).mpr
      intro i hi j hj
      exact (mul_le_mul_of_nonneg_left (mem_filter.mp (sub' hi)).2.1
        (sq_nonneg (1-ε))).trans (mem_filter.mp (sub' hj)).2.2

/-- Select the b+1 largest entries (or all if fewer). For every deletion
pattern of size at most b this preserves a maximum, ties allowed. -/
theorem keep_top (s : Finset ι) (f : ι → ℝ) (b : ℕ) :
    ∃ a ⊆ s, a.card ≤ b+1 ∧ ∀ d : Finset ι, d.card ≤ b →
      ∀ i ∈ s \ d, ∃ j ∈ a \ d, f i ≤ f j := by
  induction b generalizing s with
  | zero =>
    by_cases h : s.Nonempty
    · obtain ⟨k,hk,hm⟩ := s.exists_max_image f h
      refine ⟨{k},singleton_subset_iff.mpr hk,by simp,fun d hd i hi => ?_⟩
      have eq := card_eq_zero.mp (show d.card = 0 by omega)
      exact ⟨k,by simp [eq],hm i (mem_sdiff.mp hi).1⟩
    ·
      rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,by simp⟩
  | succ b ih =>
    by_cases h : s.Nonempty
    · obtain ⟨k,hk,hm⟩ := s.exists_max_image f h
      obtain ⟨a,ha,hc,ha'⟩ := ih (s.erase k)
      refine ⟨insert k a, insert_subset hk (ha.trans (erase_subset _ _)),
        (card_insert_le _ _).trans (by omega),fun d hd i hi => ?_⟩
      obtain ⟨si,di⟩ := mem_sdiff.mp hi
      by_cases kd : k ∈ d
      · have ik : i ≠ k := fun e => di (e.symm ▸ kd)
        obtain ⟨j,hj,le⟩ := ha' (d.erase k) (by rw [card_erase_of_mem kd]; omega)
          i (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ik,si⟩,fun e => di (mem_erase.mp e).2⟩)
        obtain ⟨aj,dj⟩ := mem_sdiff.mp hj
        exact ⟨j,mem_sdiff.mpr ⟨mem_insert_of_mem aj, fun h' =>
          dj (mem_erase.mpr ⟨(mem_erase.mp (ha aj)).1,h'⟩)⟩,le⟩
      · exact ⟨k,mem_sdiff.mpr ⟨mem_insert_self _ _,kd⟩,hm i si⟩
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,by simp⟩

/-- One subschedule works for every admissible relative noise and every
allocation of the budget. It even preserves the answer for each fixed mask. -/
theorem compress_pair (s : Finset ι) (b : ℕ)
    (hx : ∀ i ∈ s, 0 < x i) (hz : ∀ i ∈ s, 0 < z i) :
    ∃ a ⊆ s, a.card ≤ 2*(b+1) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ d : Finset ι, d.card ≤ b →
        (Confusable (a \ d) x z ε ↔ Confusable (s \ d) x z ε) := by
  obtain ⟨u,hu,cu,top⟩ := keep_top s (fun i => x i/z i) b
  obtain ⟨v,hv,cv,bot⟩ := keep_top s (fun i => -(x i/z i)) b
  have sub := union_subset hu hv
  refine ⟨u ∪ v, sub, by have := card_union_le u v; omega,fun δ hδ lt d hd => ?_⟩
  constructor
  · intro H
    have T := (ratio_iff hδ lt (fun i hi => hx i (sub (mem_sdiff.mp hi).1))
      (fun i hi => hz i (sub (mem_sdiff.mp hi).1))).mp H
    apply (ratio_iff hδ lt (fun i hi => hx i (mem_sdiff.mp hi).1)
      (fun i hi => hz i (mem_sdiff.mp hi).1)).mpr
    intro i hi j hj
    obtain ⟨k,hk,ik⟩ := top d hd i hi
    obtain ⟨l,hl,jl⟩ := bot d hd j hj
    have h := T k (mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hk).1,(mem_sdiff.mp hk).2⟩)
      l (mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp hl).1,(mem_sdiff.mp hl).2⟩)
    exact (mul_le_mul_of_nonneg_left ik (sq_nonneg _)).trans
      (h.trans (mul_le_mul_of_nonneg_left (neg_le_neg_iff.mp jl) (sq_nonneg _)))
  · rintro ⟨c,hc,y,hy⟩
    exact ⟨c,hc,y,fun i hi => hy i
      (mem_sdiff.mpr ⟨sub (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)⟩

theorem compress_robust (s : Finset ι) (b : ℕ)
    (hx : ∀ i ∈ s, 0 < x i) (hz : ∀ i ∈ s, 0 < z i) :
    ∃ a ⊆ s, a.card ≤ 2*(b+1) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ e t : ℕ, e + 2*t ≤ b →
        (Collision a x z ε e t ↔ Collision s x z ε e t) := by
  obtain ⟨a,ha,hc,h⟩ := compress_pair s b hx hz
  refine ⟨a,ha,hc,fun δ hδ lt e t hb => ?_⟩
  rw [collision_iff_trim hδ (fun i hi => (hx i (ha hi)).le) (fun i hi => (hz i (ha hi)).le),
    collision_iff_trim hδ (fun i hi => (hx i hi).le) (fun i hi => (hz i hi).le)]
  exact exists_congr fun d => and_congr_right fun hd => h δ hδ lt d (hd.trans hb)
end Discovery
