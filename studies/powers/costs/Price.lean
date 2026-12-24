import Exhaustion
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Price
open Exhaustion B109Menu
noncomputable section

def total (f : Bill) (p : Real) (j : Nat) : Real := (f j).1 + p * (f j).2

def Optimal (f : Bill) (ok : Nat -> Prop) (p : Real) (j : Nat) :=
  j < 400 /\ ok j /\ forall i, i < 400 -> ok i -> total f p j <= total f p i

def Pair (f : Bill) (ok : Nat -> Prop) :=
  forall j, Front f ok j <-> j = 223 \/ j = 228

-- The first equivalence prefers the square chart below the switch.
def Ranking (f : Bill) (cut p : Real) :=
  (total f p 228 < total f p 223 <-> p < cut) /\
  (total f p 228 = total f p 223 <-> p = cut) /\
  (total f p 223 < total f p 228 <-> cut < p)

theorem reducedRank (p : Real) : Ranking reduced (61/2) p := by
  unfold Ranking total
  rw [bills.1, bills.2.2.1]
  norm_num
  all_goals repeat' constructor
  all_goals intro h; linarith

theorem literalRank (p : Real) : Ranking literal (308/9) p := by
  unfold Ranking total
  rw [bills.2.1, bills.2.2.2.1]
  norm_num
  all_goals repeat' constructor
  all_goals intro h; linarith

variable {f : Bill} {p cut : Real} {ok : Nat -> Prop} {i j : Nat}

theorem cheaper (hp : 0 < p) (h : Dominates f i j) : total f p i < total f p j := by
  have w : ((f i).1:Real) <= (f j).1 := by exact_mod_cast h.1
  have s : ((f i).2:Real) <= (f j).2 := by exact_mod_cast h.2.1
  unfold total
  rcases h.2.2 with a | b
  next =>
    have lt : ((f i).1:Real) < (f j).1 := by exact_mod_cast a
    exact add_lt_add_of_lt_of_le lt (mul_le_mul_of_nonneg_left s hp.le)
  next =>
    have lt : ((f i).2:Real) < (f j).2 := by exact_mod_cast b
    exact add_lt_add_of_le_of_lt w (mul_lt_mul_of_pos_left lt hp)

theorem descend (hp : 0 < p) (hj : j < 400) (good : ok j) :
    exists k, Front f ok k /\ total f p k <= total f p j := by
  suffices aux : forall n x : Nat, (f x).1 + (f x).2 < n -> x < 400 -> ok x ->
      exists k, Front f ok k /\ total f p k <= total f p x from
    aux _ j (Nat.lt_succ_self _) hj good
  intro n
  induction n with
  | zero => intro x h; exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    intro x bound hx pass
    by_cases front : Front f ok x
    next => exact Exists.intro x (And.intro front le_rfl)
    have d : exists y, y < 400 /\ ok y /\ Dominates f y x := by
      apply Classical.byContradiction
      intro none
      exact front (And.intro hx (And.intro pass (fun y hy sy a =>
        none (Exists.intro y (And.intro hy (And.intro sy a))))))
    apply d.elim
    intro y gy
    have lt : (f y).1 + (f y).2 < (f x).1 + (f x).2 := by
      have h := gy.2.2
      exact h.2.2.elim (fun a => Nat.add_lt_add_of_lt_of_le a h.2.1)
        (fun b => Nat.add_lt_add_of_le_of_lt h.1 b)
    apply (ih y (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ bound)) gy.1 gy.2.1).elim
    intro k hk
    exact Exists.intro k (And.intro hk.1 (hk.2.trans (cheaper hp gy.2.2).le))

theorem optimal (hp : 0 < p) (pair : Pair f ok) (rank : Ranking f cut p) (j : Nat) :
    Optimal f ok p j <-> (j = 223 /\ cut <= p) \/ (j = 228 /\ p <= cut) := by
  have a := (pair 223).mpr (Or.inl rfl)
  have b := (pair 228).mpr (Or.inr rfl)
  constructor
  next =>
    intro win
    have front : Front f ok j := And.intro win.1 (And.intro win.2.1
      (fun i hi gi d => (not_lt.mpr (win.2.2 i hi gi)) (cheaper hp d)))
    rcases (pair j).mp front with rfl | rfl
    next => exact Or.inl (And.intro rfl (not_lt.mp (fun lt =>
      (not_lt.mpr (win.2.2 228 b.1 b.2.1)) (rank.1.mpr lt))))
    next => exact Or.inr (And.intro rfl (not_lt.mp (fun lt =>
      (not_lt.mpr (win.2.2 223 a.1 a.2.1)) (rank.2.2.mpr lt))))
  next =>
    intro h
    have best : Front f ok j /\ total f p j <= total f p 223 /\
        total f p j <= total f p 228 := by
      rcases h with h | h
      next =>
        rw [h.1]
        exact And.intro a (And.intro le_rfl (not_lt.mp (fun lt =>
          (not_lt.mpr h.2) (rank.1.mp lt))))
      next =>
        rw [h.1]
        exact And.intro b (And.intro (not_lt.mp (fun lt =>
          (not_lt.mpr h.2) (rank.2.2.mp lt))) le_rfl)
    refine And.intro best.1.1 (And.intro best.1.2.1 ?_)
    intro i hi gi
    apply (descend (f:=f) hp hi gi).elim
    intro k hk
    apply le_trans _ hk.2
    rcases (pair k).mp hk.1 with rfl | rfl
    exact best.2.1
    exact best.2.2

theorem reducedOpt (hp : 0 < p) (pair : Pair reduced ok) (j : Nat) :
    Optimal reduced ok p j <-> (j = 223 /\ 61/2 <= p) \/ (j = 228 /\ p <= 61/2) :=
  optimal hp pair (reducedRank p) j

theorem literalOpt (hp : 0 < p) (pair : Pair literal ok) (j : Nat) :
    Optimal literal ok p j <-> (j = 223 /\ 308/9 <= p) \/ (j = 228 /\ p <= 308/9) :=
  optimal hp pair (literalRank p) j

end
end Price

#print axioms Price.reducedRank
#print axioms Price.literalRank
#print axioms Price.cheaper
#print axioms Price.descend
#print axioms Price.optimal
#print axioms Price.reducedOpt
#print axioms Price.literalOpt
