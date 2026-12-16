import Discovery.Kernels

/-! Sharp entropy constants for the two unit-conductance networks on
an optimal 240-direction code. The Green functions are verified entrywise,
with no enumeration of a particular root system and no spectrum postulate. -/
noncomputable section
namespace Discovery.Code240
open Finset Synergetics.RationalTrig Synergetics.RationalTrig.Kissing Observations.Contacts
open Discovery.Green
open Discovery.Entropy (Controls StrictInf Near rates)
open GK GK.EntropyMixing

def contactC : Coeff := ⟨5339/292320,-61/292320,563/1169280,-157/1169280⟩
def orthoC : Coeff := ⟨107/13440,1/40320,1/17280,0⟩

variable {I : Type*} [Fintype I]
    (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)

include h sep size

private theorem options (i j : I) :
    p i ⬝ᵥ p j = 1 ∨ p i ⬝ᵥ p j = -1 ∨ p i ⬝ᵥ p j = -1/2 ∨
    p i ⬝ᵥ p j = 0 ∨ p i ⬝ᵥ p j = 1/2 := by
  by_cases ne : i = j
  · subst j; exact .inl (h i)
  · exact .inr (optimal_angles p h sep size i j ne)

private theorem realize (t : ℝ) (ok : t = -1 ∨ t = -1/2) :
    ∃ i k, p i ⬝ᵥ p k = t := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have count := optimal_distribution p h sep size i
  have ne : 0 < Kissing.multiplicity p i t := by
    rcases ok with rfl|rfl <;> omega
  obtain ⟨k,hk⟩ := card_pos.mp ne
  exact ⟨i,k,(mem_filter.mp hk).2⟩

private theorem certificate (t d : ℝ) (c : Coeff) (count : ℝ → ℝ)
    (row : ∀ k, (∑ l, adj p t k l) = d)
    (hit : ∀ i k, hits p t i k = count (p i ⬝ᵥ p k))
    (check : ∀ i k, action t d c count (p i ⬝ᵥ p k) = adj p 1 i k - 1/240)
    (R : ℝ) (pos : 0 < R)
    (bound : ∀ i k, 2*(value t c 1-value t c (p i ⬝ᵥ p k)) ≤ R)
    (attain : ∃ i k, 2*(value t c 1-value t c (p i ⬝ᵥ p k)) = R) (r : ℝ) :
    Controls Prod.fst Prod.snd (weight (adj p t)) r ↔ R ≤ r := by
  classical
  choose opp neg using optimal_antipodal p h sep size
  have ng (i : I) := (neg i).symm
  apply controls_iff (G := kernel p t c opp) (c := 1/240) (adj_sym p t) (adj_nn p t)
    _ _ _ pos r
  · intro i k
    rw [lap_eval p h sep opp ng t d c count row hit,check,delta_eq p i k h sep]
  · intro i k
    rw [drop_eval p h sep opp ng]
    exact bound i k
  · obtain ⟨i,k,m⟩ := attain
    exact ⟨i,k,(drop_eval p h sep opp ng t c i k).trans m⟩

set_option maxHeartbeats 800000 in
theorem contact_control (r : ℝ) :
    Controls Prod.fst Prod.snd (weight (adj p (1/2))) r ↔ 15/406 ≤ r := by
  apply certificate p h sep size (1/2) 56 contactC tally _ (hits_contact p h sep size) _
    (15/406) (by norm_num) _ _ r
  · intro k
    rw [degree,(optimal_distribution p h sep size k).2.2.2]
    norm_num
  · intro i k
    rcases options p h sep size i k with a|a|a|a|a <;>
      norm_num [adj,a,action,value,contactC,tally]
  · intro i k
    rcases options p h sep size i k with a|a|a|a|a <;>
      norm_num [a,value,contactC]
  · obtain ⟨i,k,eq⟩ := realize p h sep size (-1) (.inl rfl)
    exact ⟨i,k,by norm_num [eq,value,contactC]⟩

set_option maxHeartbeats 800000 in
theorem orthogonal_control (r : ℝ) :
    Controls Prod.fst Prod.snd (weight (adj p 0)) r ↔ 107/6720 ≤ r := by
  apply certificate p h sep size 0 126 orthoC orthoTally _ (hits_ortho p h sep size) _
    (107/6720) (by norm_num) _ _ r
  · intro k
    rw [degree,(optimal_distribution p h sep size k).2.2.1]
    norm_num
  · intro i k
    rcases options p h sep size i k with a|a|a|a|a <;>
      norm_num [adj,a,action,value,orthoC,orthoTally]
  · intro i k
    rcases options p h sep size i k with a|a|a|a|a <;>
      norm_num [a,value,orthoC]
  · obtain ⟨i,k,eq⟩ := realize p h sep size (-1/2) (.inr rfl)
    exact ⟨i,k,by norm_num [eq,value,orthoC]⟩

theorem contact_rate {test : (I → ℝ) → (I → Pos) → Prop} {ρ : ℝ} (hr : 0 < ρ)
    (incl : ∀ p u, (∀ k, 0 < p k) → Near ρ u → test p u) :
    StrictInf (rates Prod.fst Prod.snd (weight (adj p (1/2))) test) (3248/15) := by
  rw [show (3248:ℝ)/15 = 8/(15/406) by norm_num]
  exact rate_of_controls (adj_nn p _) (by norm_num) (contact_control p h sep size) hr incl

theorem orthogonal_rate {test : (I → ℝ) → (I → Pos) → Prop} {ρ : ℝ} (hr : 0 < ρ)
    (incl : ∀ p u, (∀ k, 0 < p k) → Near ρ u → test p u) :
    StrictInf (rates Prod.fst Prod.snd (weight (adj p 0)) test) (53760/107) := by
  rw [show (53760:ℝ)/107 = 8/(107/6720) by norm_num]
  exact rate_of_controls (adj_nn p _) (by norm_num) (orthogonal_control p h sep size) hr incl

theorem both_infima :
    sInf (rates Prod.fst Prod.snd (weight (adj p (1/2))) (fun _ _ => True)) = 3248/15 ∧
    sInf (rates Prod.fst Prod.snd (weight (adj p 0)) (fun _ _ => True)) = 53760/107 :=
  ⟨(contact_rate p h sep size one_pos (fun _ _ _ _ => trivial)).infimum,
   (orthogonal_rate p h sep size one_pos (fun _ _ _ _ => trivial)).infimum⟩

/-- Original neighbor-sum convention. Both orientations are divided by two. -/
theorem contact_entropy (μ : I → ℝ) (u : I → Pos) (hn : Normalized univ μ u) :
    3248/15 * entropy univ μ u ≤
      (∑ i, ∑ j ∈ neighbors p i, ((u j).val - (u i).val) *
        (Real.log (u j).val - Real.log (u i).val)) / 2 := by
  have cert := (contact_control p h sep size _).mpr le_rfl
  have up := (Discovery.Entropy.uniform_upper (weight_nn (adj_nn p (1/2)))
    (by norm_num) cert hn).1
  have id : Discovery.Entropy.prod Prod.fst Prod.snd (weight (adj p (1/2))) u =
      (∑ i, ∑ j ∈ neighbors p i, ((u j).val - (u i).val) *
        (Real.log (u j).val - Real.log (u i).val)) / 2 := by
    rw [Discovery.Entropy.prod,Fintype.sum_prod_type,sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [neighbors,sum_filter,sum_div]
    refine sum_congr rfl fun j _ => ?_
    simp only [weight,adj]
    split <;> ring
  rw [← id]
  linarith only [up]
end Discovery.Code240
