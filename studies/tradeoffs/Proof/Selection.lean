import Tradeoffs

open Tradeoffs
namespace Selection
variable {A C : Type} [LE C] [LT C] [Std.IsLinearOrder C] [Std.LawfulOrderLT C]
variable {pool : A -> Prop} {cost : A -> Scores C} {cap : C} {x : A}

-- Columns remain work, error, size. Priority is work, size, error.
def First (p q : Scores C) :=
  And (p 0 <= q 0) (p 0 = q 0 ->
    And (p 2 <= q 2) (p 2 = q 2 -> p 1 <= q 1))

def Selected (pool : A -> Prop) (cost : A -> Scores C) (cap : C) (x : A) :=
  And (pool x) (And (cost x 1 <= cap)
    (forall y, pool y -> cost y 1 <= cap -> First (cost x) (cost y)))

-- A dominator must itself pass the cap and tie every successive minimum.
theorem efficient (h : Selected pool cost cap x) : Pareto pool cost x := by
  refine And.intro h.1 ?_
  intro y hy d
  have w := h.2.2 y hy (Std.le_trans (d.1 1) h.2.1)
  have s := w.2 (Std.le_antisymm w.1 (d.1 0))
  have e := s.2 (Std.le_antisymm s.1 (d.1 2))
  apply noLoss.mpr _ d.2
  unfold NoWorse
  simp only [Fin.forall_fin_succ]
  exact And.intro w.1 (And.intro e (And.intro s.1 (fun i => Fin.elim0 i)))

theorem passes (h : Selected pool cost cap x) :
    Strong pool cost x <-> NoTie pool cost x := by
  rw [criterion]
  exact Iff.intro (fun a => a.2) (And.intro (efficient h))

-- Checking only omitted feasible choices suffices in addition to local ties.
theorem globalPass {legal : A -> Prop} (sub : forall y, pool y -> legal y)
    (h : Selected pool cost cap x) :
    Strong legal cost x <-> And (NoTie pool cost x)
      (forall y, legal y -> Not (pool y) -> cost y 1 <= cap -> Loses (cost y) (cost x)) := by
  constructor
  case mp =>
    intro g
    have unique := ((criterion legal cost x).mp g).2
    refine And.intro (fun y hy => unique y (sub y hy)) ?_
    intro y hy out _
    exact g.2 y hy (fun eq => out (Eq.mpr (congrArg pool eq) h.1))
  case mpr =>
    intro ok
    refine And.intro (sub x h.1) ?_
    intro y hy ne
    by_cases inside : pool y
    case pos => exact ((passes h).mpr ok.1).2 y inside ne
    apply Classical.byContradiction
    intro no
    exact no (ok.2 y hy inside (Std.le_trans (noLoss.mp no 1) h.2.1))

-- The unvisited option costs one less unit of work at equal error and size.
def missed (x : Fin 2) (i : Fin 3) : Nat := if i = 0 then 1 + x.val else 1

theorem localChoice : Selected (fun x => x = 1) missed 1 1 := by
  simp [Selected, First, missed]

theorem localStrong : Strong (fun x => x = 1) missed 1 := by
  simp [Strong]

theorem globalFailure : Not (Pareto (bounded 2) missed 1) := by
  simp [Pareto, bounded, Dominates, NoWorse, Loses, missed,
    Fin.forall_fin_succ, Fin.exists_fin_succ]

theorem tiedChoice : Selected (bounded 2) tied 1 0 := by
  simp [Selected, First, bounded, tied]

#print axioms efficient
#print axioms passes
#print axioms globalPass
#print axioms localChoice
#print axioms localStrong
#print axioms globalFailure
#print axioms tiedChoice
end Selection

