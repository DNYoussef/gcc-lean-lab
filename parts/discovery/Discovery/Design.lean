import Discovery.Faults

/-! Exact ratio-window test and simultaneous finite compression of the
entire distinguishability curve of a fixed pair of positive signals.

What is proved, in plain words. Two hypotheses predict positive readings x i and z i at the slots
i of a schedule s. The second hypothesis may be scaled by one unknown positive gain c, and every
reading carries relative error at most eps (`GK.ShapeTest.Confusable`). The two explanations
share a set of at most e erased slots, and each may also ignore its own set of at most t corrupted
slots (`Discovery.Collision`, see `Discovery.Faults`); the equivalent trim test omits at most
e + 2t slots.
Write r_i = x i / z i for the ratio at slot i.
* `ratio_iff`: for positive signals and 0 <= eps < 1, the two hypotheses are confusable iff
  (1-eps)^2 r_i <= (1+eps)^2 r_j for every pair of slots i, j. The unknown gain drops out.
* `band`, `collision_iff_band`: a collision occurs if the whole schedule fits within the trim
  budget, or if all but at most e + 2t slots have ratios inside one window whose top end is the
  ratio of some slot k. There is at most one candidate window per slot (ties can give the same
  window), not one per choice of discarded set.
* `keep_top`: after any b deletions, every surviving value is dominated by a surviving one among
  the b+1 largest (or all, if fewer), so a surviving maximum is kept whenever anything survives
  (ties allowed).
* `compress_pair`, `compress_robust`: keeping the b+1 largest and the b+1 smallest ratios gives at
  most 2(b+1) slots on which the verdict is the same as on the whole schedule, for every noise
  level eps in [0,1), every deletion pattern of size at most b, and every e, t with e + 2t <= b.

Idea of the argument. At each slot the error intervals around x_i and c z_i must overlap, which
needs (1-eps) x_i <= (1+eps) c z_i and (1-eps) c z_i <= (1+eps) x_i. Solving gives that c lies in
[(1-eps) x_i / ((1+eps) z_i), (1+eps) x_i / ((1-eps) z_i)]. A finite family of closed intervals on
a line has a common point iff every two of them meet (the one-dimensional case of Helly's theorem,
[WikiHelly2026]); so the gain is feasible exactly when each lower endpoint is at most each upper
endpoint. Cross-multiplying the positive denominators turns that into (1-eps)^2 r_i <= (1+eps)^2 r_j,
the test of `ratio_iff`. For the empty schedule gain 1 works. The test uses only the largest and
smallest surviving ratios. Among the b+1 largest original slots at least one survives and realizes the
surviving maximum; the b+1 smallest give the same guarantee for the minimum. Hence 2(b+1) slots
suffice.

Comparison with the literature. The pairwise test for unknown-gain comparison with relative
errors, and the compression to 2(b+1) slots, were not found stated in the sources consulted. The
one-dimensional Helly fact is classical; [WikiHelly2026] states Helly's theorem for convex sets
in R^d (section "Statement"), and the case d = 1 is the line case used here (the page does not
spell out d = 1). No published proof of the compression statement was read, so no route
comparison is made. Sharpness of the constant 2(b+1) is `Discovery.compression_sharp`.

References
[WikiHelly2026] Wikipedia contributors, "Helly's theorem", Wikipedia, page read in 2026. -/
noncomputable section
open Finset GK.ShapeTest
namespace Discovery
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {x z : ι → ℝ} {ε : ℝ} {e t : ℕ}

omit [DecidableEq ι] in
/-- Exact test with the unknown gain removed. For positive signals and 0 <= eps < 1, the two
signals are confusable on s iff for all slots i, j in s we have
(1-eps)^2 (x i / z i) <= (1+eps)^2 (x j / z j). This is `GK.ShapeTest.confusable_iff` with the
cross-multiplied form divided out. An empty schedule is confusable and the right side is vacuous. -/
theorem ratio_iff (he : 0 ≤ ε) (he' : ε < 1)
    (hx : ∀ i ∈ s, 0 < x i) (hz : ∀ i ∈ s, 0 < z i) :
    Confusable s x z ε ↔ ∀ i ∈ s, ∀ j ∈ s,
      (1-ε)^2 * (x i/z i) ≤ (1+ε)^2 * (x j/z j) := by
  by_cases hs : s.Nonempty
  -- Nonempty case: the library test is stated with cross products; peel the four quantifiers
  -- and turn each cross-multiplied inequality into the ratio form by dividing by z i * z j > 0.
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
  -- Empty schedule: nothing to compare, so the gain c = 1 and the reading y = x work.
  · rw [not_nonempty_iff_eq_empty.mp hs]
    exact ⟨fun _ i hi => False.elim (by simp at hi),
      fun _ => ⟨1,one_pos,x,by simp⟩⟩

/-- The anchor is an upper endpoint in ratio space. The band of anchor k keeps the slots i of s
with r_i <= r_k and (1-eps)^2 r_k <= (1+eps)^2 r_i. For positive ratios and 0 <= eps < 1 this is
the interval from r_k times ((1-eps)/(1+eps))^2 up to r_k. -/
def band (s : Finset ι) (x z : ι → ℝ) (ε : ℝ) (k : ι) : Finset ι :=
  s.filter fun i => x i/z i ≤ x k/z k ∧ (1-ε)^2 * (x k/z k) ≤ (1+ε)^2 * (x i/z i)

/-- A linear number of candidate windows suffices: for positive readings and 0 <= eps < 1, at most
one candidate band per slot. The first alternative
covers the empty schedule and the case where all observations may be lost. The second says: some
anchor k has a band that contains all slots except at most e + 2t. Reason for "if": discard the
slots outside the band; any two ratios inside it satisfy the pairwise test of `ratio_iff`.
Reason for "only if": take the slot with the largest surviving ratio as the anchor; the pairwise
test puts every survivor inside its band. -/
theorem collision_iff_band (he : 0 ≤ ε) (he' : ε < 1)
    (hx : ∀ i ∈ s, 0 < x i) (hz : ∀ i ∈ s, 0 < z i) :
    Collision s x z ε e t ↔ s.card ≤ e + 2*t ∨
      ∃ k ∈ s, s.card ≤ (band s x z ε k).card + (e + 2*t) := by
  -- A collision is the same as discarding a set d of at most e + 2t slots and being confusable
  -- on the rest (`collision_iff_trim`).
  rw [collision_iff_trim he (fun i hi => (hx i hi).le) (fun i hi => (hz i hi).le)]
  constructor
  · rintro ⟨d,hd,H⟩
    -- |s| <= |s \ d| + |d|, the counting fact behind every card bound below.
    have bound := card_le_card_sdiff_add_card (s := s) (t := d)
    by_cases hs : (s \ d).Nonempty
    -- Some slot survives: anchor the window at the survivor k with the largest ratio.
    · obtain ⟨k,hk,hm⟩ := (s \ d).exists_max_image (fun i => x i/z i) hs
      -- The pairwise test on the survivors (`ratio_iff`).
      have test := (ratio_iff he he' (fun i hi => hx i (mem_sdiff.mp hi).1)
        (fun i hi => hz i (mem_sdiff.mp hi).1)).mp H
      -- Every survivor lies in the band of k: its ratio is at most that of k (k is the
      -- maximum) and the pairwise test applied to the pair (k, i) gives the lower window edge.
      have sub : s \ d ⊆ band s x z ε k := fun i hi =>
        mem_filter.mpr ⟨(mem_sdiff.mp hi).1, hm i hi, test k hk i hi⟩
      have := card_le_card sub
      -- |s| <= |s \ d| + |d| <= |band| + (e + 2t).
      exact .inr ⟨k,(mem_sdiff.mp hk).1,by omega⟩
    -- Nothing survives, so every slot of s belongs to d and |s| <= |d| <= e + 2t.
    · rw [not_nonempty_iff_eq_empty.mp hs,card_empty] at bound
      exact .inl (by omega)
  · rintro (h|⟨k,_,hk⟩)
    -- The whole schedule can be discarded: the empty remainder is trivially confusable.
    · exact ⟨s,h,1,one_pos,x,by simp⟩
    -- Discard the slots outside the band of k; there are |s| - |band| <= e + 2t of them.
    · have sub : band s x z ε k ⊆ s := filter_subset _ _
      -- What remains after discarding is exactly the band (a subset of it suffices).
      have sub' : s \ (s \ band s x z ε k) ⊆ band s x z ε k := by
        intro i hi
        have h := mem_sdiff.mp hi
        exact by_contra fun hn => h.2 (mem_sdiff.mpr ⟨h.1, hn⟩)
      refine ⟨s \ band s x z ε k, by rw [card_sdiff_of_subset sub]; omega, ?_⟩
      -- Confusability of the remainder is the pairwise test, checked for any i, j in the band.
      apply (ratio_iff he he' (fun i hi => hx i (sub (sub' hi)))
        (fun i hi => hz i (sub (sub' hi)))).mpr
      intro i hi j hj
      -- (1-eps)^2 r_i <= (1-eps)^2 r_k (since r_i <= r_k) <= (1+eps)^2 r_j (j is in the band).
      exact (mul_le_mul_of_nonneg_left (mem_filter.mp (sub' hi)).2.1
        (sq_nonneg (1-ε))).trans (mem_filter.mp (sub' hj)).2.2

/-- Select the b+1 largest entries (or all if fewer). For every deletion
pattern of size at most b with a survivor this preserves a surviving maximum, ties allowed.
Precisely: some set a of s with at most b+1 elements has the property that, whatever set d of
at most b elements is deleted, every surviving i of s is dominated by a surviving j of a
(f i <= f j). Proof by induction on b: keep a
maximum k and recurse on the rest of s with budget b - 1; if the adversary deletes k, remove it
from the deletion set and use the recursive answer, otherwise k itself dominates everything. -/
theorem keep_top (s : Finset ι) (f : ι → ℝ) (b : ℕ) :
    ∃ a ⊆ s, a.card ≤ b+1 ∧ ∀ d : Finset ι, d.card ≤ b →
      ∀ i ∈ s \ d, ∃ j ∈ a \ d, f i ≤ f j := by
  induction b generalizing s with
  | zero =>
    by_cases h : s.Nonempty
    -- Budget zero: keep one maximum k; the only deletion set is empty, so k dominates.
    · obtain ⟨k,hk,hm⟩ := s.exists_max_image f h
      refine ⟨{k},singleton_subset_iff.mpr hk,by simp,fun d hd i hi => ?_⟩
      have eq := card_eq_zero.mp (show d.card = 0 by omega)
      exact ⟨k,by simp [eq],hm i (mem_sdiff.mp hi).1⟩
    ·
      -- Empty s: keep nothing, the claim about elements of s \ d is vacuous.
      rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,by simp⟩
  | succ b ih =>
    by_cases h : s.Nonempty
    -- Keep a maximum k of s, plus the recursive answer a for the rest s.erase k with budget b.
    · obtain ⟨k,hk,hm⟩ := s.exists_max_image f h
      obtain ⟨a,ha,hc,ha'⟩ := ih (s.erase k)
      -- The new set insert k a has at most (b+1)+1 elements.
      refine ⟨insert k a, insert_subset hk (ha.trans (erase_subset _ _)),
        (card_insert_le _ _).trans (by omega),fun d hd i hi => ?_⟩
      obtain ⟨si,di⟩ := mem_sdiff.mp hi
      by_cases kd : k ∈ d
      -- The adversary deleted k. Then i is not k, and d minus k has at most b elements,
      -- so the recursive answer gives a dominating survivor j in a.
      · have ik : i ≠ k := fun e => di (e.symm ▸ kd)
        obtain ⟨j,hj,le⟩ := ha' (d.erase k) (by rw [card_erase_of_mem kd]; omega)
          i (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ik,si⟩,fun e => di (mem_erase.mp e).2⟩)
        obtain ⟨aj,dj⟩ := mem_sdiff.mp hj
        -- j is in a, so j is not k (a lives in s.erase k), hence j survives d as well.
        exact ⟨j,mem_sdiff.mpr ⟨mem_insert_of_mem aj, fun h' =>
          dj (mem_erase.mpr ⟨(mem_erase.mp (ha aj)).1,h'⟩)⟩,le⟩
      -- k survives and is a maximum of s, so it dominates i.
      · exact ⟨k,mem_sdiff.mpr ⟨mem_insert_self _ _,kd⟩,hm i si⟩
    -- Empty s: keep nothing.
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅,by simp⟩

/-- One subschedule works for every admissible relative noise and every
allocation of the budget. It even preserves the answer for each fixed mask. Precisely: some subset
a of s with at most 2(b+1) slots satisfies, for every eps in [0,1) and every set d of at most b
deleted slots, that the two signals are confusable on a \ d iff they are confusable on s \ d. -/
theorem compress_pair (s : Finset ι) (b : ℕ)
    (hx : ∀ i ∈ s, 0 < x i) (hz : ∀ i ∈ s, 0 < z i) :
    ∃ a ⊆ s, a.card ≤ 2*(b+1) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ d : Finset ι, d.card ≤ b →
        (Confusable (a \ d) x z ε ↔ Confusable (s \ d) x z ε) := by
  -- u keeps the b+1 largest ratios and v the b+1 smallest (largest of the negated ratio).
  obtain ⟨u,hu,cu,top⟩ := keep_top s (fun i => x i/z i) b
  obtain ⟨v,hv,cv,bot⟩ := keep_top s (fun i => -(x i/z i)) b
  have sub := union_subset hu hv
  -- The kept set is u union v, of size at most 2(b+1) by the union bound.
  refine ⟨u ∪ v, sub, by have := card_union_le u v; omega,fun δ hδ lt d hd => ?_⟩
  constructor
  · intro H
    -- Confusable on the kept survivors means the pairwise test holds between them.
    have T := (ratio_iff hδ lt (fun i hi => hx i (sub (mem_sdiff.mp hi).1))
      (fun i hi => hz i (sub (mem_sdiff.mp hi).1))).mp H
    -- To prove the pairwise test on all survivors, take any i, j in s \ d.
    apply (ratio_iff hδ lt (fun i hi => hx i (mem_sdiff.mp hi).1)
      (fun i hi => hz i (mem_sdiff.mp hi).1)).mpr
    intro i hi j hj
    -- A kept survivor k dominates i from above and a kept survivor l is dominated by j.
    obtain ⟨k,hk,ik⟩ := top d hd i hi
    obtain ⟨l,hl,jl⟩ := bot d hd j hj
    -- The test between the kept pair (k, l).
    have h := T k (mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hk).1,(mem_sdiff.mp hk).2⟩)
      l (mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp hl).1,(mem_sdiff.mp hl).2⟩)
    -- Chain: (1-eps)^2 r_i <= (1-eps)^2 r_k <= (1+eps)^2 r_l <= (1+eps)^2 r_j. The first and
    -- last steps multiply the order relations r_i <= r_k and r_l <= r_j by nonnegative squares.
    exact (mul_le_mul_of_nonneg_left ik (sq_nonneg _)).trans
      (h.trans (mul_le_mul_of_nonneg_left (neg_le_neg_iff.mp jl) (sq_nonneg _)))
  -- Converse: a witness (gain and readings) on s \ d restricts to the subset (u union v) \ d.
  · rintro ⟨c,hc,y,hy⟩
    exact ⟨c,hc,y,fun i hi => hy i
      (mem_sdiff.mpr ⟨sub (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)⟩

/-- The same compression for collisions with fault budget e + 2t <= b: the verdict of
`Collision` on the at most 2(b+1) kept slots equals the verdict on the full schedule, for every
noise level eps in [0,1). It follows from `compress_pair` and `collision_iff_trim`. -/
theorem compress_robust (s : Finset ι) (b : ℕ)
    (hx : ∀ i ∈ s, 0 < x i) (hz : ∀ i ∈ s, 0 < z i) :
    ∃ a ⊆ s, a.card ≤ 2*(b+1) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ e t : ℕ, e + 2*t ≤ b →
        (Collision a x z ε e t ↔ Collision s x z ε e t) := by
  obtain ⟨a,ha,hc,h⟩ := compress_pair s b hx hz
  refine ⟨a,ha,hc,fun δ hδ lt e t hb => ?_⟩
  -- Rewrite both collisions as "discard at most e + 2t slots, then be confusable".
  rw [collision_iff_trim hδ (fun i hi => (hx i (ha hi)).le) (fun i hi => (hz i (ha hi)).le),
    collision_iff_trim hδ (fun i hi => (hx i hi).le) (fun i hi => (hz i hi).le)]
  -- For each discarded set d of size at most e + 2t <= b, `compress_pair` gives the same verdict.
  exact exists_congr fun d => and_congr_right fun hd => h δ hδ lt d (hd.trans hb)
end Discovery
