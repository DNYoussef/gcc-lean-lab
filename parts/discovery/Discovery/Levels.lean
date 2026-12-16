import Discovery.Design

/-! Sharp bounds for binary-valued positive readouts.
No integrality assumption on the gain or observations. -/
noncomputable section
open Finset GK.ShapeTest
namespace Discovery
variable {ι : Type*} [DecidableEq ι] {s A B : Finset ι} {x z : ι → ℝ}
  {ε : ℝ} {e t : ℕ}

def level (A : Finset ι) (i : ι) : ℝ := if i ∈ A then 3 else 1

theorem level_pos (A : Finset ι) (i : ι) : 0 < level A i := by
  unfold level
  split <;> norm_num

/-- A sharp obstruction for any subschedule of a two-ratio experiment. -/
theorem two_level_necessary (he : 0 ≤ ε)
    (H : ¬Collision s (level A) (fun _ => 1) ε e t) :
    e+2*t < (s ∩ A).card ∧ e+2*t < (s \ A).card := by
  rw [collision_iff_trim he (fun i _ => (level_pos A i).le) (fun _ _ => zero_le_one)] at H
  constructor
  · by_contra! h
    apply H
    refine ⟨_,h,proportional he (fun i _ => (level_pos A i).le) one_pos ?_⟩
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    have n : i ∉ A := fun z => b (mem_inter.mpr ⟨a,z⟩)
    simp [level,n]
  · by_contra! h
    apply H
    refine ⟨_,h,proportional he (fun i _ => (level_pos A i).le) (show (0:ℝ) < 3 by norm_num) ?_⟩
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    have n : i ∈ A := by_contra fun hn => b (mem_sdiff.mpr ⟨a,hn⟩)
    simp [level,n]

theorem two_level_iff (he : 0 ≤ ε) (lt : ε < 1) (gap : (1+ε)^2 < 3*(1-ε)^2) :
    ¬Collision s (level A) (fun _ => 1) ε e t ↔
      e+2*t < (s ∩ A).card ∧ e+2*t < (s \ A).card := by
  refine ⟨two_level_necessary he,?_⟩
  rintro ⟨ca,cb⟩ H
  obtain ⟨d,hd,h⟩ := (collision_iff_trim he (fun i _ => (level_pos A i).le)
    (fun _ _ => zero_le_one)).mp H
  obtain ⟨i,hi⟩ := sdiff_nonempty_of_card_lt_card (hd.trans_lt ca)
  obtain ⟨j,hj⟩ := sdiff_nonempty_of_card_lt_card (hd.trans_lt cb)
  simp only [mem_sdiff,mem_inter] at hi hj
  have p := (ratio_iff he lt (fun i _ => level_pos A i) (fun _ _ => one_pos)).mp h
    i (mem_sdiff.mpr ⟨hi.1.1,hi.2⟩) j (mem_sdiff.mpr ⟨hj.1.1,hj.2⟩)
  simp only [level,if_pos hi.1.2,if_neg hj.1.2,div_one] at p
  linarith

/-- The bound in compress_pair cannot be uniformly decreased, even at
zero ordinary noise and against a constant comparison signal. -/
theorem compression_sharp (e t : ℕ) :
    ∃ s A : Finset ℕ, s.card = 2*(e+2*t+1) ∧
      ¬Collision s (level A) (fun _ => 1) 0 e t ∧
      ∀ a : Finset ℕ, a.card < s.card → Collision a (level A) (fun _ => 1) 0 e t := by
  let n := e+2*t+1
  let s := range (2*n)
  let A := range n
  have sub : A ⊆ s := range_mono (by omega)
  have ha : A.card = n := card_range _
  have hs : s.card = 2*n := card_range _
  refine ⟨s,A,hs,?_,?_⟩
  · rw [two_level_iff le_rfl (by norm_num) (by norm_num),inter_eq_right.mpr sub,card_sdiff_of_subset sub]
    omega
  · intro a h
    by_contra hn
    obtain ⟨h1,h2⟩ := two_level_necessary le_rfl hn
    have := card_sdiff_add_card_inter a A
    omega

/-- Small noise costs both mismatch classes. Intermediate noise costs one.
At and above the second threshold the entire record can collide. -/
def distance (r : ℕ) (ε : ℝ) : ℕ :=
  if (1+ε)^2 < 3*(1-ε)^2 then 2*r
  else if (1+ε)^2 < 9*(1-ε)^2 then r else 0

/-- The middle ratio is sufficiently frequent to obstruct a better attack.
The two exceptional sets represent ratios 3 and 1/3. -/
theorem three_ratios [Fintype ι] {u v : Finset ι} {r : ℕ}
    (he : 0 ≤ ε) (lt : ε < 1)
    (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i)
    (hi : ∀ i ∈ u, x i/z i = 3) (lo : ∀ i ∈ v, x i/z i = 1/3)
    (mid : ∀ i, i ∉ u → i ∉ v → x i/z i = 1)
    (hu : u.card = r) (hv : v.card = r) (size : 4*r ≤ Fintype.card ι) :
    Collision univ x z ε e t ↔ distance r ε ≤ e + 2*t := by
  have dis : Disjoint u v := disjoint_left.mpr (by
    intro i a b
    have eq := (hi i a).symm.trans (lo i b)
    norm_num at eq)
  have union : (u ∪ v).card = 2*r := by
    rw [card_union_of_disjoint dis,hu,hv]; omega
  have cm : 2*r ≤ (univ \ (u ∪ v)).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega
  have M := sq_nonneg (1-ε)
  have L : (1-ε)^2 ≤ (1+ε)^2 := by nlinarith
  have casesR (i : ι) : x i/z i = 3 ∨ x i/z i = 1/3 ∨ x i/z i = 1 := by
    by_cases a : i ∈ u
    · exact .inl (hi i a)
    by_cases b : i ∈ v
    · exact .inr (.inl (lo i b))
    exact .inr (.inr (mid i a b))
  rw [collision_iff_trim he (fun i _ => (hx i).le) (fun i _ => (hz i).le)]
  unfold distance
  constructor
  · rintro ⟨d,hd,H⟩
    have T := (ratio_iff he lt (fun i _ => hx i) (fun i _ => hz i)).mp H
    split
    · rename_i strict
      by_contra! bad
      obtain ⟨i,ai⟩ := sdiff_nonempty_of_card_lt_card
        (show d.card < (u ∪ v).card by omega)
      obtain ⟨j,aj⟩ := sdiff_nonempty_of_card_lt_card ((hd.trans_lt bad).trans_le cm)
      simp only [mem_sdiff,mem_union,not_or] at aj ai
      have h1 := T i (mem_sdiff.mpr ⟨mem_univ _,ai.2⟩) j (mem_sdiff.mpr ⟨mem_univ _,aj.2⟩)
      have h2 := T j (mem_sdiff.mpr ⟨mem_univ _,aj.2⟩) i (mem_sdiff.mpr ⟨mem_univ _,ai.2⟩)
      have eq := mid j aj.1.2.1 aj.1.2.2
      rcases ai.1 with a|a
      · rw [hi i a,eq] at h1; linarith
      · rw [lo i a,eq] at h2; linarith
    · split
      · rename_i strict
        by_contra! bad
        obtain ⟨i,ai⟩ := sdiff_nonempty_of_card_lt_card (show d.card < u.card by omega)
        obtain ⟨j,aj⟩ := sdiff_nonempty_of_card_lt_card (show d.card < v.card by omega)
        simp only [mem_sdiff] at ai aj
        have p := T i (mem_sdiff.mpr ⟨mem_univ _,ai.2⟩) j (mem_sdiff.mpr ⟨mem_univ _,aj.2⟩)
        rw [hi i ai.1,lo j aj.1] at p
        linarith
      · omega
  · intro H
    split at H
    · refine ⟨u ∪ v,by omega,proportional he (fun i _ => (hx i).le) one_pos ?_⟩
      intro i hi'
      have ne := (mem_sdiff.mp hi').2
      rw [one_mul]
      exact (div_eq_one_iff_eq (hz i).ne').mp
        (mid i (fun a => ne (mem_union_left _ a)) (fun b => ne (mem_union_right _ b)))
    · rename_i ge
      split at H
      · refine ⟨u,by omega,(ratio_iff he lt (fun i _ => hx i) (fun i _ => hz i)).mpr ?_⟩
        intro i a j b
        have rem (k : ι) (hk : k ∈ univ \ u) : x k/z k = 1/3 ∨ x k/z k = 1 := by
          by_cases m : k ∈ v
          · exact .inl (lo k m)
          exact .inr (mid k (mem_sdiff.mp hk).2 m)
        rcases rem i a with p|p <;> rcases rem j b with q|q <;> rw [p,q] <;> linarith
      · rename_i ge'
        refine ⟨∅,by simp,(ratio_iff he lt (fun i _ => hx i) (fun i _ => hz i)).mpr ?_⟩
        intro i _ j _
        rcases casesR i with p|p|p <;> rcases casesR j with q|q|q <;> rw [p,q] <;> linarith
end Discovery
