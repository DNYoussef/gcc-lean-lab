import Synergetics.ContactSymmetry

/-!
# Recover the two deleted directions up to symmetry from surviving degrees

All hypotheses are stated on an arbitrary optimal spherical code in dimension
eight. No E8 coordinate list or classification theorem is required.
-/
noncomputable section
namespace Observations.Contacts
open Synergetics.RationalTrig Synergetics.RationalTrig.Kissing Finset
variable {I : Type*} [Fintype I]
def indicator (x : ℝ) : ℝ := if x = 1/2 then 1 else 0
def quad (x : ℝ) : ℝ := 2*x^2 + x
def neighbors (p : I → Fin 8 → ℝ) (i : I) : Finset I :=
  univ.filter fun j => p i ⬝ᵥ p j = 1/2
def common (p : I → Fin 8 → ℝ) (i j : I) : ℕ :=
  (univ.filter fun k => p i ⬝ᵥ p k = 1/2 ∧ p j ⬝ᵥ p k = 1/2).card

variable (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
  (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
include h sep size

/-- Project the adjacency row onto a quadratic and correct the two exceptional terms. -/
theorem contact_sum (i : I) (g : (Fin 8 → ℝ) → ℝ) :
    (∑ j, indicator (p i ⬝ᵥ p j) * g (p j)) =
    (∑ j, quad (p i ⬝ᵥ p j) * g (p j)) - 3*g (p i) - g (-p i) := by
  classical
  have term (j : I) : indicator (p i ⬝ᵥ p j) * g (p j) =
      quad (p i ⬝ᵥ p j) * g (p j) -
        (if i = j then 3 * g (p i) else 0) -
        (if p i ⬝ᵥ p j = -1 then g (-p i) else 0) := by
    by_cases e : i = j
    · subst j
      have self : p i ⬝ᵥ p i = 1 := h i
      norm_num [self,indicator,quad]
    rw [if_neg e]
    rcases optimal_angles p h sep size i j e with r | r | r | r
    · have neg : p j = -p i := by
        apply eq_neg_of_add_eq_zero_left
        apply (q_zero _).mp
        have self (a : I) : p a ⬝ᵥ p a = 1 := h a
        rw [q,add_dotProduct,dotProduct_add,dotProduct_add,self,self,dotProduct_comm (p j) (p i),r]
        norm_num
      rw [r,neg]
      norm_num [indicator,quad]
    · norm_num [r,indicator,quad]
    · norm_num [r,indicator,quad]
    · norm_num [r,indicator,quad]
  have neg (t : ℝ) : (∑ j, if p i ⬝ᵥ p j = -1 then t else 0) = t := by
    have e := (optimal_distribution p h sep size i).1
    unfold Kissing.multiplicity at e
    rw [← sum_filter, sum_const, e, one_smul]
  simp only [term, sum_sub_distrib, Fintype.sum_ite_eq, neg]

theorem project (i j : I) :
    (∑ k, quad (p i ⬝ᵥ p k) * quad (p j ⬝ᵥ p k)) =
      12 + 24 * (p i ⬝ᵥ p j)^2 + 30 * (p i ⬝ᵥ p j) := by
  have term (k : I) : quad (p i ⬝ᵥ p k) * quad (p j ⬝ᵥ p k) =
      4*((p i ⬝ᵥ p k)^2 * (p j ⬝ᵥ p k)^2) + (p i ⬝ᵥ p k) * (p j ⬝ᵥ p k) +
      (2/3) * (((p i+p j) ⬝ᵥ p k)^3-(p i ⬝ᵥ p k)^3-(p j ⬝ᵥ p k)^3) := by
    rw [add_dotProduct]
    unfold quad
    ring
  have odd (x : Fin 8 → ℝ) : (∑ k, (x ⬝ᵥ p k)^3) = 0 :=
    optimal_odd_moments p h sep size x 1
  simp only [term, sum_add_distrib, sum_sub_distrib, ← mul_sum, odd,
    optimal_mixed_fourth p h sep size, optimal_mixed p h sep size, h]
  ring

/-- Two-step walk counts separate all four off-diagonal inner products. -/
theorem table (i j : I) (ne : i ≠ j) :
    (p i ⬝ᵥ p j = -1 ∧ common p i j = 0) ∨
    (p i ⬝ᵥ p j = -1/2 ∧ common p i j = 1) ∨
    (p i ⬝ᵥ p j = 0 ∧ common p i j = 12) ∨
    (p i ⬝ᵥ p j = 1/2 ∧ common p i j = 27) := by
  have count : (common p i j : ℝ) =
      ∑ k, indicator (p i ⬝ᵥ p k) * indicator (p j ⬝ᵥ p k) := by
    simp only [common,indicator,ite_mul,one_mul,zero_mul,← ite_and, ← sum_filter, sum_const,
      nsmul_eq_mul, mul_one]
  have first := contact_sum p h sep size i (fun x => indicator (p j ⬝ᵥ x))
  have second := contact_sum p h sep size j (fun x => quad (p i ⬝ᵥ x))
  have rev (k : I) : indicator (p j ⬝ᵥ p k) * quad (p i ⬝ᵥ p k) =
      quad (p i ⬝ᵥ p k) * indicator (p j ⬝ᵥ p k) := mul_comm _ _
  have rev' (k : I) : quad (p j ⬝ᵥ p k) * quad (p i ⬝ᵥ p k) =
      quad (p i ⬝ᵥ p k) * quad (p j ⬝ᵥ p k) := mul_comm _ _
  simp only [rev,rev',project p h sep size,dotProduct_neg] at second
  rw [first,second,dotProduct_neg,dotProduct_comm (p j) (p i)] at count
  rcases optimal_angles p h sep size i j ne with r | r | r | r <;>
    norm_num [r,quad,indicator] at count ⊢ <;> exact_mod_cast count

variable [DecidableEq I]
/-- Surviving vertices are counted using only degrees in the induced subgraph. -/
def degree54 (v : I → Fin 8 → ℝ) (a b : I) : ℕ :=
  (univ.filter fun k => k ≠ a ∧ k ≠ b ∧ (((neighbors v k).erase a).erase b).card = 54).card

theorem remaining (a b : I) (ne : a ≠ b) : degree54 p a b = common p a b := by
  unfold degree54 common
  apply congrArg Finset.card
  ext k
  have ca : a ∈ neighbors p k ↔ p a ⬝ᵥ p k = 1/2 := by
    simp [neighbors,dotProduct_comm (p a) (p k)]
  have cb : b ∈ neighbors p k ↔ p b ⬝ᵥ p k = 1/2 := by
    simp [neighbors,dotProduct_comm (p b) (p k)]
  have ck : (neighbors p k).card = 56 := (optimal_distribution p h sep size k).2.2.2
  have self : k ∉ neighbors p k := by
    have ek : p k ⬝ᵥ p k = 1 := h k
    norm_num [neighbors,ek]
  simp only [mem_filter,mem_univ,true_and,← ca,← cb]
  by_cases ha : a ∈ neighbors p k
  · have nka : k ≠ a := fun e => self (e.symm ▸ ha)
    by_cases hb : b ∈ neighbors p k
    · have nkb : k ≠ b := fun e => self (e.symm ▸ hb)
      have hb' : b ∈ (neighbors p k).erase a := mem_erase.mpr ⟨ne.symm,hb⟩
      simp [card_erase_of_mem hb', card_erase_of_mem ha, ck, ha,hb,nka,nkb]
    · have hb' : b ∉ (neighbors p k).erase a := fun e => hb (mem_of_mem_erase e)
      simp [erase_eq_of_notMem hb',card_erase_of_mem ha,ck,hb]
  · rw [erase_eq_of_notMem ha]
    by_cases hb : b ∈ neighbors p k
    · simp [card_erase_of_mem hb,ck,ha]
    · simp [erase_eq_of_notMem hb,ck,ha]

theorem recover (a b c d : I) (ab : a ≠ b) (cd : c ≠ d) :
    degree54 p a b = degree54 p c d ↔ p a ⬝ᵥ p b = p c ⬝ᵥ p d := by
  rw [remaining p h sep size a b ab,remaining p h sep size c d cd]
  rcases table p h sep size a b ab with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩ <;>
    rcases table p h sep size c d cd with ⟨z,t⟩ | ⟨z,t⟩ | ⟨z,t⟩ | ⟨z,t⟩ <;>
      norm_num [x,y,z,t]

theorem deletion_orbit (a b c d : I) (ab : a ≠ b) (cd : c ≠ d) :
    degree54 p a b = degree54 p c d ↔ ∃ f : Equiv.Perm I, f a = c ∧ f b = d ∧
      ∀ x y, p (f x) ⬝ᵥ p (f y) = p x ⬝ᵥ p y :=
  (recover p h sep size a b c d ab cd).trans (optimal_pair_orbits p h sep size a b c d)

end Observations.Contacts
