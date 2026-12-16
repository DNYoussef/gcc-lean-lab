import Recon.Repair
noncomputable section
namespace Recon.Universal
open Finset Bridge.Probes
variable {T : Type*}
def solves (f : ℕ → T) := ∀ (I : Type) [Fintype I] [DecidableEq I] (S U : I → Finset I),
    simple S → simple U → (∀ i j, i ≠ j → f (shared S i j) = f (shared U i j) ∧
      f (shared (close S) i j) = f (shared (close U) i j)) → S = U
abbrev V (n : ℕ) := Fin n ⊕ (Bool × Bool)
def mate (b : Bool) (x : Bool × Bool) := if b then (!x.1,x.2) else (x.1,!x.2)
theorem invol (b : Bool) : Function.Involutive (mate b) := by
  intro x; cases x with | mk a c => cases b <;> simp [mate]
theorem free (b : Bool) (x : Bool × Bool) : mate b x ≠ x := by
  rcases x with ⟨a,c⟩; cases b <;> cases a <;> cases c <;> decide
variable {n : ℕ}
def core (n : ℕ) : Finset (V n) := univ.map (Function.Embedding.inl)
def graph (n : ℕ) (b : Bool) : V n → Finset (V n)
  | .inl i => univ.erase (.inl i)
  | .inr x => insert (.inr (mate b x)) (core n)
@[simp]
theorem left (i : Fin n) : (Sum.inl i : V n) ∈ core n := by simp [core]
@[simp]
theorem right (x : Bool × Bool) : (Sum.inr x : V n) ∉ core n := by simp [core]
theorem good (n : ℕ) (b : Bool) : simple (graph n b) := by
  constructor
  · intro i; cases i with
    | inl => simp [graph]
    | inr x => simp [graph,Ne.symm (free b x)]
  intro i j
  cases i <;> cases j <;> simp [graph,ne_comm]
  exact (invol b).eq_iff.symm.trans eq_comm
theorem inter (b : Bool) (i j : V n) :
    shared (graph n b) i j = (graph n b i ∩ graph n b j).card := by
  unfold shared
  congr 1
  ext k
  simp only [mem_filter,mem_univ,true_and,mem_inter,(good n b).2 i k,(good n b).2 j k]
theorem base (b : Bool) (x y : Bool × Bool) (ne : x ≠ y) :
    shared (graph n b) (.inr x) (.inr y) = n := by
  rw [inter]
  have e : graph n b (.inr x) ∩ graph n b (.inr y) = core n := by
    ext k; cases k <;> simp [graph]
    have bad := (invol b).injective.ne ne; grind
  rw [e];simp [core]
theorem mixed (b : Bool) (i : Fin n) (x : Bool × Bool) :
    shared (graph n b) (.inl i) (.inr x) = n := by
  rw [inter]
  have e : graph n b (.inl i) ∩ graph n b (.inr x) = (graph n b (.inr x)).erase (.inl i) := by
    ext k; cases k <;> simp [graph]
  rw [e,card_erase_of_mem (by simp [graph]),graph,card_insert_of_notMem (right _)]
  simp [core]
theorem classification (f : ℕ → T) : solves f ↔ ∀ n, f n ≠ f (n+2) := by
  constructor
  · intro solve n loss
    have h := solve (V n) _ _ (good n true) (good n false) (by
      intro i j ne
      rw [jump (good n true) i j ne,jump (good n false) i j ne]
      cases i with
      | inl i =>
        cases j with
        | inl j => simp only [inter,graph,and_self]
        | inr y => simp [mixed,graph]
      | inr x =>
        cases j with
        | inl j =>
          have e (b : Bool) : shared (graph n b) (.inr x) (.inl j) = n := by
            rw [inter,inter_comm,← inter,mixed]
          simp [e,graph]
        | inr y =>
          have a : x ≠ y := by simpa using ne
          rw [base true x y a,base false x y a]
          split_ifs <;> simp [loss])
    have bad := congrFun h (Sum.inr (false,false))
    have z := Finset.ext_iff.mp bad (Sum.inr (true,false))
    simp [graph,mate] at z
  intro toggle I _ _ S U s u same
  funext i
  ext j
  by_cases ne : i = j
  · subst j; simp [s.1,u.1]
  obtain ⟨a,b⟩ := same i j ne
  rw [jump s i j ne,jump u i j ne] at b
  split_ifs at b with c d d
  · exact iff_of_true c d
  · rw [add_zero,← a] at b; exact (toggle _ b.symm).elim
  · rw [add_zero,a] at b; exact (toggle _ b).elim
  exact iff_of_false c d
end Recon.Universal

namespace Recon
theorem crossField {I J : Type*} [Fintype J] (S : J → Finset I) (x : I → ℝ) :
    Bridge.Equivalence.field S x = ∑ j, CrossMath.Maslov.finiteSoft (S j) x 1 :=
  Finset.sum_congr rfl fun j _ => Bridge.Probes.same_soft_max (S j) x 1
end Recon

namespace Recon.Universal
def pattern (a b : Bool) (n : ℕ) : Bool :=
  if n%4 = 0 then a else if n%4 = 1 then b else if n%4 = 2 then !a else !b

theorem four (f : ℕ → Bool) : solves f ↔ f = pattern (f 0) (f 1) := by
  rw [classification]
  constructor
  · intro h
    have shift (n : ℕ) : f (n+2) = !f n := by
      have e := h n
      revert e
      cases f n <;> cases f (n+2) <;> decide
    have fix4 (n : ℕ) : f (n+4) = f n := by
      rw [show n+4 = n+2+2 from rfl,shift,shift,Bool.not_not]
    funext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n < 4
      · interval_cases n <;> norm_num [pattern,shift 0,shift 1]
      have a := ih (n-4) (by omega)
      have b := fix4 (n-4)
      rw [Nat.sub_add_cancel (by omega : 4 ≤ n)] at b
      rw [b,a,pattern,pattern,show (n-4)%4 = n%4 by omega]
  intro eq n
  rw [congrFun eq n,congrFun eq (n+2)]
  unfold pattern
  split_ifs <;> first | omega | simp
end Recon.Universal
