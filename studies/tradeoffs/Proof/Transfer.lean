import Witness
import Bounds
import Selection

namespace Transfer
open Tradeoffs Selection
variable {A C T : Type} [LE C] [LT C] [Std.IsLinearOrder C] [Std.LawfulOrderLT C]

omit [LT C] [Std.LawfulOrderLT C] in
private theorem extend {p q r : Scores C} (h : First p q) (le : NoWorse q r) :
    First p r := by
  refine And.intro (Std.le_trans h.1 (le 0)) ?_
  intro e
  have size := h.2 (Std.le_antisymm h.1 (by rw [e]; exact le 0))
  refine And.intro (Std.le_trans size.1 (le 2)) ?_
  intro eq
  exact Std.le_trans (size.2 (Std.le_antisymm size.1 (by rw [eq]; exact le 2))) (le 1)

theorem selected {legal kept : A -> Prop} {cost : A -> Scores C}
    (safe : SafePruning legal cost kept) (cap : C) (x : A) :
    Selected kept cost cap x <-> Selected legal cost cap x := by
  constructor
  case mp =>
    intro h
    refine And.intro (safe.subset x h.1) (And.intro h.2.1 ?_)
    intro y hy ok
    by_cases inside : kept y
    case pos => exact h.2.2 y inside ok
    apply (safe.witness y hy inside).elim
    intro z hz
    exact extend (h.2.2 z hz.1 (Std.le_trans (hz.2.1 1) ok)) hz.2.1
  case mpr =>
    intro h
    have good := (Witness.front safe x).mpr (efficient h)
    exact And.intro good.1 (And.intro h.2.1 (fun y hy => h.2.2 y (safe.subset y hy)))

-- A mask chosen on another task is intersected with each target's valid pool.
-- A replacement may depend on BOTH the target and the excluded configuration.
theorem region (legal : T -> A -> Prop) (mask : A -> Prop)
    (cost lo hi : T -> A -> Scores C) (cap : T -> C)
    (valid : forall t, ValidBounds (legal t) (fun x => legal t x /\ mask x)
      (lo t) (hi t) (cost t))
    (cert : forall t y, legal t y -> Not (mask y) ->
      exists z, (legal t z /\ mask z) /\ Dominates (hi t z) (lo t y))
    (t : T) (x : A) :
    (Pareto (fun y => legal t y /\ mask y) (cost t) x <-> Pareto (legal t) (cost t) x) /\
    (Selected (fun y => legal t y /\ mask y) (cost t) (cap t) x <->
      Selected (legal t) (cost t) (cap t) x) := by
  have safe := strictBounds
    (fun y hy out => cert t y hy (fun m => out (And.intro hy m))) (valid t)
  exact And.intro (Witness.front safe x) (selected safe (cap t) x)

-- Only the error of row 0 changes. Both tasks use passing credit zero.
def keep (x : Fin 3) := Not (x = 1)
def menu (target : Bool) (x : Fin 3) (i : Fin 3) : Nat :=
  if i = 0 then x.val + 1 else if i = 1 then
    (if target && x == 0 then 2 else 0) else if x = 2 then 1 else 2

theorem sourceSafe : SafePruning (bounded 3) (menu false) keep := by
  refine { subset := fun _ _ => trivial, witness := ?_ }
  intro y _ out
  have e : y = 1 := Classical.byContradiction out
  subst y
  refine Exists.intro 0 (And.intro (by unfold keep; decide) ?_)
  simp [Dominates, NoWorse, Loses, Fin.forall_fin_succ, Fin.exists_fin_succ, menu]

theorem swap :
    (forall x, Pareto (bounded 3) (menu false) x <-> keep x) /\
    (forall x, Selected (bounded 3) (menu false) 1 x <-> x = 0) /\
    (forall x, Selected (bounded 3) (menu true) 1 x <-> x = 1) /\
    (forall x, Selected keep (menu true) 1 x <-> x = 2) /\
    Not (SafePruning (bounded 3) (menu true) keep) := by
  constructor
  next => simp [Pareto, Dominates, NoWorse, Loses, bounded, keep, Fin.forall_fin_succ,
    Fin.exists_fin_succ, menu]
  have winners : forall x, Selected (bounded 3) (menu true) 1 x <-> x = 1 := by
    simp [Selected, First, bounded, Fin.forall_fin_succ, menu]
  refine And.intro ?_ (And.intro winners (And.intro ?_ ?_))
  next => simp [Selected, First, bounded, Fin.forall_fin_succ, menu]
  next => simp [Selected, First, keep, Fin.forall_fin_succ, menu]
  next =>
    intro bad
    exact ((selected bad 1 1).mpr ((winners 1).mpr rfl)).1 rfl

end Transfer

#print axioms Transfer.selected
#print axioms Transfer.region
#print axioms Transfer.sourceSafe
#print axioms Transfer.swap
