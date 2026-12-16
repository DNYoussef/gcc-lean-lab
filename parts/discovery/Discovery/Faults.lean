import GKResearchLab.ShapeTest
import Mathlib.Data.Finset.Card

/-! Exact adversarial decoding with an unknown, constant positive gain.
The two competing explanations may use different sets of corrupted readings.
A missing reading has a single position shared by both explanations. -/
noncomputable section
open Finset GK.ShapeTest
namespace Discovery
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {x z : ι → ℝ} {ε : ℝ}
  {e t : ℕ}

/-- There exists a single received record which both hypotheses can explain. -/
def Collision (s : Finset ι) (x z : ι → ℝ) (ε : ℝ) (e t : ℕ) : Prop :=
  ∃ E B C : Finset ι, E.card ≤ e ∧ B.card ≤ t ∧ C.card ≤ t ∧
    ∃ c : ℝ, 0 < c ∧ ∃ y : ι → ℝ,
      (∀ i ∈ s, i ∉ E → i ∉ B → |y i - x i| ≤ ε * x i) ∧
      (∀ i ∈ s, i ∉ E → i ∉ C → |y i - c * z i| ≤ ε * (c * z i))

theorem split_budget {d : Finset ι} (hd : d.card ≤ e + 2*t) :
    ∃ E B C : Finset ι, E.card ≤ e ∧ B.card ≤ t ∧ C.card ≤ t ∧
      ∀ i ∈ d, i ∈ E ∨ i ∈ B ∨ i ∈ C := by
  obtain ⟨E, hE, he⟩ := exists_subset_card_eq (min_le_right e d.card)
  obtain ⟨B, hB, hb⟩ := exists_subset_card_eq (min_le_right t (d \ E).card)
  refine ⟨E,B,(d \ E) \ B, by omega, by omega, ?_, ?_⟩
  · have a := card_sdiff_of_subset hE
    have b := card_sdiff_of_subset hB
    omega
  · intro i hi
    by_cases u : i ∈ E
    · exact Or.inl u
    by_cases v : i ∈ B
    · exact Or.inr (.inl v)
    exact .inr (.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,u⟩,v⟩))

/-- This equivalence allows exact zero signals, even when ε ≥ 1. -/
theorem collision_iff_trim (he : 0 ≤ ε) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hz : ∀ i ∈ s, 0 ≤ z i) :
    Collision s x z ε e t ↔
      ∃ d : Finset ι, d.card ≤ e + 2*t ∧ Confusable (s \ d) x z ε := by
  constructor
  · rintro ⟨E,B,C,hE,hB,hC,c,hc,y,u,v⟩
    refine ⟨E ∪ (B ∪ C), ?_, c,hc,y,?_⟩
    · have := card_union_le E (B ∪ C)
      have := card_union_le B C
      omega
    · intro i hi
      simp only [mem_sdiff, mem_union, not_or] at hi
      exact ⟨u i hi.1 hi.2.1 hi.2.2.1, v i hi.1 hi.2.1 hi.2.2.2⟩
  · rintro ⟨d,hd,c,hc,y,hy⟩
    obtain ⟨E,B,C,hE,hB,hC,cover⟩ := split_budget hd
    refine ⟨E,B,C,hE,hB,hC,c,hc,
      fun i => if i ∈ B then c*z i else if i ∈ C then x i else y i, ?_, ?_⟩
    · intro i hi a b
      simp only [if_neg b]
      by_cases u : i ∈ C
      · rw [if_pos u, sub_self, abs_zero]
        exact mul_nonneg he (hx i hi)
      rw [if_neg u]
      exact (hy i (mem_sdiff.mpr ⟨hi, fun h =>
        ((cover i h).resolve_left a).elim b u⟩)).1
    · intro i hi a u
      simp only [if_neg u]
      by_cases b : i ∈ B
      · rw [if_pos b, sub_self, abs_zero]
        exact mul_nonneg he (mul_nonneg hc.le (hz i hi))
      rw [if_neg b]
      exact (hy i (mem_sdiff.mpr ⟨hi, fun h =>
        ((cover i h).resolve_left a).elim b u⟩)).2

omit [DecidableEq ι] in
theorem proportional (he : 0 ≤ ε) (hx : ∀ i ∈ s, 0 ≤ x i)
    {c : ℝ} (hc : 0 < c) (h : ∀ i ∈ s, x i = c*z i) : Confusable s x z ε := by
  refine ⟨c,hc,x,fun i hi => ?_⟩
  rw [← h i hi, sub_self, abs_zero]
  exact ⟨mul_nonneg he (hx i hi),mul_nonneg he (hx i hi)⟩
omit [DecidableEq ι] in
/-- Pure relative error below one preserves the zero pattern. -/
theorem same_support (he : ε < 1) (hx : ∀ i ∈ s, 0 ≤ x i) (hz : ∀ i ∈ s, 0 ≤ z i)
    (H : Confusable s x z ε) {i : ι} (hi : i ∈ s) : x i = 0 ↔ z i = 0 := by
  obtain ⟨c,hc,y,hy⟩ := H
  obtain ⟨p,q⟩ := hy i hi
  rw [abs_le] at p q
  constructor
  · intro h
    by_contra hn
    have pos := mul_pos hc (lt_of_le_of_ne (hz i hi) (Ne.symm hn))
    have lt := mul_lt_of_lt_one_left pos he
    rw [h, mul_zero] at p
    linarith
  · intro h
    by_contra hn
    have pos := lt_of_le_of_ne (hx i hi) (Ne.symm hn)
    have lt := mul_lt_of_lt_one_left pos he
    rw [h, mul_zero, mul_zero] at q
    linarith

/-- If there are more copies than the deletion budget, every coordinate
has an intact copy and conversely the original witness lifts to all copies. -/
theorem copies_iff {n : ℕ} (hn : e + 2*t < n)
    (he : 0 ≤ ε) (hx : ∀ i ∈ s, 0 ≤ x i) (hz : ∀ i ∈ s, 0 ≤ z i) :
    Collision (s ×ˢ (univ : Finset (Fin n))) (fun i => x i.1) (fun i => z i.1) ε e t ↔
      Confusable s x z ε := by
  rw [collision_iff_trim he (fun i hi => hx _ (mem_product.mp hi).1)
    (fun i hi => hz _ (mem_product.mp hi).1)]
  constructor
  · rintro ⟨d,hd,c,hc,y,hy⟩
    have small := card_image_le (f := Prod.snd) (s := d)
    obtain ⟨j,hj⟩ := sdiff_nonempty_of_card_lt_card
      (show (d.image Prod.snd).card < (univ : Finset (Fin n)).card from by
        rw [card_univ,Fintype.card_fin]; omega)
    refine ⟨c,hc,fun i => y (i,j),fun i hi => hy (i,j) ?_⟩
    exact mem_sdiff.mpr ⟨mem_product.mpr ⟨hi,mem_univ _⟩,
      fun h => (mem_sdiff.mp hj).2 (mem_image.mpr ⟨(i,j),h,rfl⟩)⟩
  · rintro ⟨c,hc,y,hy⟩
    exact ⟨∅, by simp, c,hc,fun i => y i.1,fun i hi =>
      hy _ (mem_product.mp (mem_sdiff.mp hi).1).1⟩
end Discovery
