import Tradeoffs

-- Check with Lean 4.28.0, -j1 -DwarningAsError=true. Compile Tradeoffs.lean
-- to a temporary directory and set LEAN_PATH to it before checking this file.
-- Control: attempting Strong for tied 0 by unfolding and simplification left
-- the goal False. Below, touchingFails proves the obstruction directly.
-- These are score comparisons. They cannot identify physical frames.
namespace Tradeoffs
variable {A C : Type} [LT C]
variable {legal : A -> Prop} {cost : A -> Scores C} {x : A}

theorem uniqueMinimum (i : Fin 3) (hx : legal x)
    (best : forall y, legal y -> Not (y = x) -> cost x i < cost y i) :
    Strong legal cost x :=
  And.intro hx fun y hy ne => Exists.intro i (best y hy ne)

-- Choice zero takes four steps and misses any specified error cap.
-- Choice one takes five steps and has zero error. Size is identical.
def steps (cap : Nat) (y : Fin 2) (i : Fin 3) : Nat :=
  if i = 0 then 4 + y.val else if i = 1 then (if y = 0 then cap + 1 else 0) else 1

variable [LE C] [Std.IsLinearOrder C] [Std.LawfulOrderLT C]

def feasible (legal : A -> Prop) (cost : A -> Scores C) (cap : C) (y : A) :=
  And (legal y) (cost y 1 <= cap)

theorem fourSteps (cap : Nat) : And (Strong (bounded 2) (steps cap) 0)
    (Not (feasible (bounded 2) (steps cap) cap 0)) := by
  constructor
  case left =>
    apply uniqueMinimum 0 trivial
    simp [Fin.forall_fin_succ, steps]
  case right => simp [feasible, steps]

-- A feasible winner automatically beats every excluded legal choice on
-- error. This depends on excluding only violations of the same error cap.
theorem capCriterion (cap : C) :
    Strong (feasible legal cost cap) cost x <->
      And (Strong legal cost x) (cost x 1 <= cap) := by
  constructor
  case mp =>
    intro h
    refine And.intro (And.intro h.1.1 ?_) h.1.2
    intro y hy ne
    by_cases ok : cost y 1 <= cap
    case pos => exact h.2 y (And.intro hy ok) ne
    exact Exists.intro 1 (Std.lt_of_le_of_lt h.1.2 (Classical.byContradiction
      fun no => ok (Std.not_lt.mp no)))
  case mpr =>
    intro h
    exact And.intro (And.intro h.1.1 h.2) fun y hy => h.1.2 y hy.1

-- One simultaneous realization inside the bounds suffices as input.
-- No independence assumption is made. Touching endpoints do not separate.
theorem separated {lo hi : A -> Scores C} (hx : legal x)
    (gap : forall y, legal y -> Not (y = x) -> exists i, hi x i < lo y i)
    (inside : forall y, legal y -> And (NoWorse (lo y) (cost y)) (NoWorse (cost y) (hi y))) :
    Strong legal cost x := by
  refine And.intro hx ?_
  intro y hy ne
  apply (gap y hy ne).elim
  intro i lt
  exact Exists.intro i (Std.lt_of_le_of_lt ((inside x hx).2 i)
    (Std.lt_of_lt_of_le lt ((inside y hy).1 i)))

theorem fiveSteps (cap : Nat) :
    Strong (feasible (bounded 2) (steps cap) cap) (steps cap) 1 := by
  apply (capCriterion cap).mpr
  constructor
  case left =>
    apply uniqueMinimum 1 trivial
    simp [Fin.forall_fin_succ, steps]
  case right => simp [steps]

-- Negative control for replacing the strict gap by a weak inequality.
-- Singleton intervals around a tied score admit that very score.
theorem touchingFails : And
    (forall y : Fin 2, exists i, tied 0 i <= tied y i)
    (Not (Strong (bounded 2) tied 0)) :=
  And.intro (fun _ => Exists.intro 0 (Nat.le_refl 1)) tiedNotStrong

#print axioms fiveSteps
#print axioms touchingFails
#print axioms uniqueMinimum
#print axioms fourSteps
#print axioms capCriterion
#print axioms separated
end Tradeoffs
