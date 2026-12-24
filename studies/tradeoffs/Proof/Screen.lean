import Tradeoffs

open Tradeoffs
namespace Screen

-- A rule sees only the observed coordinates. Any additional restrictions
-- on realizable scores must be included in allowed.
variable {A C : Type} [LE C] [LT C]
abbrev Menu (A C : Type) := A -> Scores C
def view (seen : A -> Fin 3 -> Bool) (m : Menu A C) (x : A) (i : Fin 3) :=
  if seen x i then some (m x i) else none

theorem mustKeep (legal : A -> Prop) (allowed : Menu A C -> Prop)
    (seen : A -> Fin 3 -> Bool)
    (drop : (A -> Fin 3 -> Option C) -> A -> Prop)
    (sound : forall m, allowed m -> forall x, Pareto legal m x -> Not (drop (view seen m) x))
    (actual possible : Menu A C) (x : A)
    (agree : forall y i, seen y i = true -> actual y i = possible y i)
    (ok : allowed possible) (efficient : Pareto legal possible x) :
    Not (drop (view seen actual) x) := by
  have eq : view seen actual = view seen possible := by
    funext y i
    unfold view
    split
    case isTrue h => rw [agree y i h]
    case isFalse => rfl
  rw [eq]
  exact sound possible ok x efficient

-- IDs 0..7 stand for 0,100,480,490,510,498,500,502 in Results.md.
-- Columns are work, error, added size. Only the last three errors are hidden.
def seen (x : Fin 8) (i : Fin 3) := decide (Or (x.val < 5) (Not (i = 1)))
def row (work error size : Nat) (i : Fin 3) :=
  if i = 0 then work else if i = 1 then error else size

def menu (a b c : Nat) (x : Fin 8) : Scores Nat :=
  match x.val with
  | 0 => row 5 0 2
  | 1 => row 4 2 1
  | 5 => row 7 a 3
  | 6 => row 6 b 1
  | 7 => row 5 c 2
  | _ => row 9 9 9

theorem agree : forall x i, seen x i = true -> menu 0 9 0 x i = menu 0 0 0 x i := by
  simp [Fin.forall_fin_succ, seen, menu, row]

theorem efficient : Pareto (bounded 8) (menu 0 0 0) 6 := by
  simp [Pareto, bounded, Dominates, NoWorse, Loses, Fin.forall_fin_succ,
    Fin.exists_fin_succ, menu, row]

theorem dominated : Dominates (menu 0 9 0 1) (menu 0 9 0 6) := by
  simp [Dominates, NoWorse, Loses, Fin.forall_fin_succ, Fin.exists_fin_succ, menu, row]

theorem safeCut (a b c : Nat) : Dominates (menu a b c 0) (menu a b c 5) := by
  simp [Dominates, NoWorse, Loses, Fin.forall_fin_succ, Fin.exists_fin_succ, menu, row]

def allowed (m : Menu (Fin 8) Nat) := exists a b c, m = menu a b c

theorem keep500 (drop : (Fin 8 -> Fin 3 -> Option Nat) -> Fin 8 -> Prop)
    (sound : forall m, allowed m -> forall x,
      Pareto (bounded 8) m x -> Not (drop (view seen m) x)) :
    Not (drop (view seen (menu 0 9 0)) 6) :=
  mustKeep (bounded 8) allowed seen drop sound _ _ 6 agree
    (Exists.intro 0 (Exists.intro 0 (Exists.intro 0 rfl))) efficient

#print axioms keep500
#print axioms mustKeep
#print axioms agree
#print axioms efficient
#print axioms dominated
#print axioms safeCut
end Screen
