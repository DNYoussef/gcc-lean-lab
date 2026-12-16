import Discovery.Levels
import Observations.Contacts

/-! Unknown-gain discrimination of a hidden vertex of an optimal
240-direction code. One positive readout per labelled direction. -/
noncomputable section
open Finset Observations.Contacts
open Synergetics.RationalTrig Synergetics.RationalTrig.Kissing
namespace Discovery.Contacts
variable {I : Type*} [Fintype I] [DecidableEq I]
  (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
  (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
  {ε : ℝ} {e t : ℕ}

def response (i : I) : I → ℝ := level (neighbors p i)

include h sep size

omit [DecidableEq I] in
private theorem degree (i : I) : (neighbors p i).card = 56 :=
  (optimal_distribution p h sep size i).2.2.2

private theorem mismatch (i j : I) :
    (neighbors p i \ neighbors p j).card = 56 - common p i j := by
  have eq : neighbors p i ∩ neighbors p j =
      univ.filter (fun k => p i ⬝ᵥ p k = 1/2 ∧ p j ⬝ᵥ p k = 1/2) := by
    ext k
    simp [neighbors]
  have a := card_sdiff_add_card_inter (neighbors p i) (neighbors p j)
  rw [eq,degree p h sep size i] at a
  unfold common
  omega

/-- The entire fault/noise tradeoff follows from the contact intersection table.
It applies to every code satisfying the hypotheses, independently of coordinates. -/
theorem pair_iff (he : 0 ≤ ε) (lt : ε < 1) (i j : I) :
    Collision univ (response p i) (response p j) ε e t ↔
      distance (56 - common p i j) ε ≤ e + 2*t := by
  let A := neighbors p i
  let B := neighbors p j
  have ca : A.card = 56 := degree p h sep size i
  have cb : B.card = 56 := degree p h sep size j
  have cu : (A \ B).card = 56 - common p i j := mismatch p h sep size i j
  have cv : (B \ A).card = 56 - common p i j :=
    (card_sdiff_comm (ca.trans cb.symm)).symm.trans cu
  apply three_ratios he lt (fun k => level_pos A k) (fun k => level_pos B k)
    _ _ _ cu cv (by omega)
  · intro k hk
    obtain ⟨a,b⟩ := mem_sdiff.mp hk
    norm_num [level,a,b]
  · intro k hk
    obtain ⟨a,b⟩ := mem_sdiff.mp hk
    norm_num [level,a,b]
  · intro k a b
    by_cases ka : k ∈ A
    · have kb : k ∈ B := by_contra fun no => a (mem_sdiff.mpr ⟨ka,no⟩)
      norm_num [level,ka,kb]
    · have kb : k ∉ B := fun yes => b (mem_sdiff.mpr ⟨yes,ka⟩)
      norm_num [level,ka,kb]

omit [DecidableEq I] in
private theorem contact_pair : ∃ i j, i ≠ j ∧ common p i j = 27 := by
  have pos : 0 < Fintype.card I := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp pos
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (neighbors p i).card by
    rw [degree p h sep size]; norm_num)
  have dot := (mem_filter.mp hj).2
  have ne : i ≠ j := by
    rintro rfl
    have self : p i ⬝ᵥ p i = 1 := h i
    linarith
  refine ⟨i,j,ne,?_⟩
  rcases table p h sep size i j ne with a|a|a|a
  · linarith [a.1]
  · linarith [a.1]
  · linarith [a.1]
  · exact a.2

/-- Worst pair is attained, including both noise breakpoints. -/
theorem all_iff (he : 0 ≤ ε) (lt : ε < 1) :
    (∀ i j, i ≠ j → ¬ Collision univ (response p i) (response p j) ε e t) ↔
      e + 2*t < distance 29 ε := by
  constructor
  · intro H
    obtain ⟨i,j,ne,a⟩ := contact_pair p h sep size
    have hn := H i j ne
    rw [pair_iff p h sep size he lt,a] at hn
    exact lt_of_not_ge hn
  · intro b i j ne
    rw [pair_iff p h sep size he lt]
    have lim : common p i j ≤ 27 := by
      rcases table p h sep size i j ne with a|a|a|a <;> omega
    have le : distance 29 ε ≤ distance (56 - common p i j) ε := by
      unfold distance
      split_ifs <;> omega
    exact not_le.mpr (b.trans_le le)

theorem quarter :
    (∀ i j, i ≠ j → ¬ Collision univ (response p i) (response p j) (1/4) e t) ↔
      e + 2*t < 58 := by
  rw [all_iff p h sep size (by norm_num) (by norm_num)]
  norm_num [distance]

theorem third :
    (∀ i j, i ≠ j → ¬ Collision univ (response p i) (response p j) (1/3) e t) ↔
      e + 2*t < 29 := by
  rw [all_iff p h sep size (by norm_num) (by norm_num)]
  norm_num [distance]

theorem half :
    ∃ i j, i ≠ j ∧ Collision univ (response p i) (response p j) (1/2) 0 0 := by
  obtain ⟨i,j,ne,_⟩ := contact_pair p h sep size
  refine ⟨i,j,ne,?_⟩
  rw [pair_iff p h sep size (by norm_num) (by norm_num)]
  norm_num [distance]
end Discovery.Contacts
