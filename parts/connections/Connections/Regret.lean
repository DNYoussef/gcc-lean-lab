import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin

/-! How much can a fixed shortlist cover when observations coincide? -/
namespace Connections.Regret

/-- All worlds in the cell receive the same list. A hit may encode both
eligibility and a strict bound on excess loss. -/
theorem missed {W K : Type} [DecidableEq W] (cell : Finset W) (keys : Finset K)
    (hit : W -> K -> Prop)
    [dec : forall w k, Decidable (hit w k)] (capacity : Nat)
    (limited : forall k, Membership.mem keys k ->
      (cell.filter (fun w => hit w k)).card <= capacity)
    (small : keys.card * capacity < cell.card) :
    exists w, Membership.mem cell w /\ forall k, Membership.mem keys k -> Not (hit w k) := by
  let cover := fun k => cell.filter (fun w => hit w k)
  have bound := Finset.card_biUnion_le_card_mul keys cover capacity limited
  have witness := Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt bound small)
  let w := witness.choose
  have pair := witness.choose_spec
  have hw := pair.1
  have outside := pair.2
  refine Exists.intro w (And.intro hw ?_)
  intro k hk good
  exact outside (Finset.mem_biUnion.mpr (Exists.intro k
    (And.intro hk (Finset.mem_filter.mpr (And.intro hw good)))))

/-- Already normalized error, work and size, measured in quarters. -/
def profile (w : Fin 6) (k : Fin 7) : Prod Nat (Prod Nat Nat) :=
  if k.val = w.val then (1,1,0)
  else if k.val = 6 then (2,0,2)
  else if k.val % 3 = 0 then (4,0,0)
  else if k.val % 3 = 1 then (0,4,0)
  else (0,0,4)

def loss (w : Fin 6) (k : Fin 7) : Nat :=
  let v := profile w k
  max v.1 (max v.2.1 v.2.2)

set_option maxHeartbeats 800000 in
/-- No key is eliminated by the Pareto filter, even with tied triples. -/
theorem frontier : forall (w : Fin 6) (i j : Fin 7),
    (profile w i).1 <= (profile w j).1 ->
    (profile w i).2.1 <= (profile w j).2.1 ->
    (profile w i).2.2 <= (profile w j).2.2 ->
    profile w i = profile w j := by decide

theorem levels : forall (w : Fin 6) (k : Fin 7),
    loss w k = if k.val = w.val then 1 else if k.val = 6 then 2 else 4 := by decide

/-- The best key changes with the hidden world. -/
theorem best (w : Fin 6) :
    loss w w.castSucc = 1 /\ forall k, 1 <= loss w k := by
  constructor
  . simp [levels]
  . intro k
    rw [levels]
    split_ifs <;> decide

/-- Even choosing perfectly from a fixed five cannot ensure regret below one quarter. -/
theorem five (keys : Finset (Fin 7)) (budget : keys.card <= 5) :
    exists w, forall k, Membership.mem keys k -> loss w w.castSucc + 1 <= loss w k := by
  have small : keys.card * 1 < (Finset.univ : Finset (Fin 6)).card := by
    simpa using Nat.lt_succ_of_le budget
  have limited : forall k : Fin 7, Membership.mem keys k ->
      (Finset.univ.filter (fun w => loss w k < 2)).card <= 1 := by
    intro k _
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have x := (Finset.mem_filter.mp ha).2
    have y := (Finset.mem_filter.mp hb).2
    rw [levels] at x y
    split_ifs at x y <;> omega
  have witness := missed Finset.univ keys (fun w k => loss w k < 2) 1 limited small
  let w := witness.choose
  have pair := witness.choose_spec
  have bad := pair.2
  refine Exists.intro w ?_
  intro k hk
  rw [(best w).1]
  exact Nat.le_of_not_lt (bad k hk)

/-- The compromise attains that bound everywhere, although it never wins. -/
theorem fallback (w : Fin 6) : loss w 6 = loss w w.castSucc + 1 := by
  rw [(best w).1, levels]
  have h : (6 : Fin 7).val = 6 := rfl
  rw [h, if_neg (by omega), if_pos rfl]

/-- At most five choices achieve the quarter guarantee exactly when key 6 is included. -/
theorem guarantee (keys : Finset (Fin 7)) (budget : keys.card <= 5) :
    (forall w : Fin 6, exists k, Membership.mem keys k /\
      loss w k <= loss w w.castSucc + 1) <-> Membership.mem keys 6 := by
  constructor
  . intro ok
    have missedWorld := five keys budget
    let w := missedWorld.choose
    have offered := ok w
    let k := offered.choose
    have hk : Membership.mem keys k := offered.choose_spec.1
    have eq : loss w k = loss w w.castSucc + 1 :=
      Nat.le_antisymm offered.choose_spec.2 (missedWorld.choose_spec k hk)
    rw [(best w).1, levels] at eq
    have key : k = 6 := by
      apply Fin.ext
      change k.val = 6
      split_ifs at eq <;> omega
    rw [key] at hk
    exact hk
  . intro hk w
    exact Exists.intro 6 (And.intro hk (Nat.le_of_eq (fallback w)))

end Connections.Regret
