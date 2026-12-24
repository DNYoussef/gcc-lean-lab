import Std

namespace Tradeoffs

-- Coordinates 0, 1, 2 are effort, error and size. Lower is better.
-- A common ordered scale needs no conversion between coordinates.
abbrev Scores (C : Type) := Fin 3 -> C
variable {A C : Type} [LE C] [LT C] [Std.IsLinearOrder C] [Std.LawfulOrderLT C]

def NoWorse (p q : Scores C) := forall i, p i <= q i
def Loses (p q : Scores C) := exists i, q i < p i
def Dominates (p q : Scores C) := And (NoWorse p q) (Loses q p)

variable (legal : A -> Prop) (cost : A -> Scores C)

def Pareto (x : A) := And (legal x)
  (forall y, legal y -> Not (Dominates (cost y) (cost x)))

def Strong (x : A) := And (legal x)
  (forall y, legal y -> Not (y = x) -> Loses (cost y) (cost x))

def NoTie (x : A) := forall y, legal y -> cost y = cost x -> y = x

-- This requires exact ordered measurements for every legal choice.
-- Missing scores and pairwise near-equality do not supply those hypotheses.
theorem noLoss {p q : Scores C} : Not (Loses p q) <-> NoWorse p q := by
  constructor
  case mp =>
    intro h i
    exact Std.not_lt.mp (fun lt => h (Exists.intro i lt))
  case mpr =>
    intro h loss
    exact loss.elim fun i lt => Std.not_lt_of_ge (h i) lt

theorem criterion (x : A) : Strong legal cost x <->
    And (Pareto legal cost x) (NoTie legal cost x) := by
  constructor
  case mp =>
    intro win
    have same : forall y, legal y -> NoWorse (cost y) (cost x) -> y = x := by
      intro y hy le
      exact Classical.byContradiction fun ne => noLoss.mpr le (win.2 y hy ne)
    constructor
    case left =>
      refine And.intro win.1 ?_
      intro y hy d
      have loss := d.2
      rw [same y hy d.1] at loss
      exact noLoss.mpr (fun _ => Std.le_refl _) loss
    case right =>
      intro y hy eq
      apply same y hy
      rw [eq]
      exact fun _ => Std.le_refl _
  case mpr =>
    intro h
    refine And.intro h.1.1 ?_
    intro y hy ne
    apply Classical.byContradiction
    intro fails
    have le := noLoss.mp fails
    have ge : NoWorse (cost x) (cost y) :=
      noLoss.mp (fun loss => h.1.2 y hy (And.intro le loss))
    exact ne (h.2 y hy (funext fun i => Std.le_antisymm (le i) (ge i)))

-- A retained witness must strictly improve somewhere. Weak improvement
-- alone could erase a distinct choice with identical scores.
variable (kept : A -> Prop)
structure SafePruning : Prop where
  subset : forall y, kept y -> legal y
  witness : forall y, legal y -> Not (kept y) ->
    exists z, And (kept z) (Dominates (cost z) (cost y))

theorem liftPareto (safe : SafePruning legal cost kept) {x : A}
    (h : Pareto kept cost x) : Pareto legal cost x := by
  refine And.intro (safe.subset x h.1) ?_
  intro y hy d
  by_cases k : kept y
  case pos => exact h.2 y k d
  apply (safe.witness y hy k).elim
  intro z witness
  have le := witness.2.1
  apply h.2 z witness.1
  refine And.intro (fun j => Std.le_trans (le j) (d.1 j)) ?_
  exact d.2.elim fun i lt => Exists.intro i (Std.lt_of_le_of_lt (le i) lt)

theorem liftStrong (safe : SafePruning legal cost kept) {x : A}
    (h : Strong kept cost x) : Strong legal cost x := by
  have result := (criterion kept cost x).mp h
  refine (criterion legal cost x).mpr (And.intro (liftPareto legal cost kept safe result.1) ?_)
  intro y hy eq
  by_cases k : kept y
  case pos => exact result.2 y k eq
  apply (safe.witness y hy k).elim
  intro z witness
  have d := witness.2
  rw [eq] at d
  exact False.elim (result.1.2 z witness.1 d)

-- Each identifier is below n. A predicate can impose further restrictions.
def bounded (n : Nat) (_ : Fin n) : Prop := True

-- Two alternatives, one cheaper in effort and one cheaper in error.
def trade (x : Fin 2) (i : Fin 3) : Nat :=
  if i = 0 then x.val else if i = 1 then 1 - x.val else 1

theorem twoStrong : forall x, Strong (bounded 2) trade x := by
  simp [Strong, bounded, Loses, Fin.forall_fin_succ, Fin.exists_fin_succ, trade]

theorem noBest : Not (exists x, forall y, NoWorse (trade x) (trade y)) := by
  simp [NoWorse, Fin.forall_fin_succ, trade]

def tied (_ : Fin 2) (_ : Fin 3) : Nat := 1

theorem tiedPareto : Pareto (bounded 2) tied 0 := by
  simp [Pareto, bounded, Dominates, Loses, tied]

theorem tiedNotStrong : Not (Strong (bounded 2) tied 0) := by
  simp [Strong, bounded, Loses, tied, Fin.forall_fin_succ]

theorem hidingTie : Strong (fun x => x = 0) tied 0 := by
  simp [Strong]

-- Negative control. Lean must reject declaring a tied choice strong.
example : True := by
  fail_if_success
    have : Strong (bounded 2) tied 0 := by
      simp [Strong, bounded, Loses, tied, Fin.forall_fin_succ]
  trivial

#print axioms criterion
#print axioms liftPareto
#print axioms liftStrong
#print axioms twoStrong
#print axioms noBest
#print axioms tiedPareto
#print axioms tiedNotStrong
#print axioms hidingTie

end Tradeoffs
