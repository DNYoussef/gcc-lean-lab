import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

/-! A common ranking of observed points, allowing ties in the choices. -/
namespace Connections.SharedOrdering

variable {X S : Type} [LinearOrder S]

/-- Each observed selection scores no higher than its available rivals.
The second relation specifies every required strict preference. -/
def Fits (weak strict : X -> X -> Prop) (score : X -> S) : Prop :=
  (forall x y, weak x y -> score x <= score y) /\
  (forall x y, strict x y -> score x < score y)

/-- Paths may mix revealed weak preferences with strict improvements. -/
def Path (weak strict : X -> X -> Prop) :=
  Relation.ReflTransGen (fun x y => weak x y \/ strict x y)

/-- No strict edge can be followed by a path back to its start. -/
def Consistent (weak strict : X -> X -> Prop) : Prop :=
  forall x y, strict x y -> Not (Path weak strict y x)

theorem necessary {weak strict : X -> X -> Prop} {score : X -> S}
    (fit : Fits weak strict score) : Consistent weak strict := by
  intro x y better back
  have ordered (u v : X) (walk : Path weak strict u v) : score u <= score v := by
    induction walk with
    | refl => exact le_refl _
    | tail _ edge ih =>
      apply le_trans ih
      exact edge.elim (fit.1 _ _) (fun h => le_of_lt (fit.2 _ _ h))
  exact (not_lt_of_ge (ordered y x back)) (fit.2 x y better)

/-- Count predecessors, including the point itself. A strict edge adds
at least its endpoint to the predecessor set. Weak cycles remain ties. -/
theorem represent [Fintype X] (weak strict : X -> X -> Prop) :
    (exists score : X -> Nat, Fits weak strict score) <-> Consistent weak strict := by
  classical
  constructor
  . intro h
    exact necessary h.choose_spec
  . intro ok
    let pred (x : X) := Finset.univ.filter (fun z => Path weak strict z x)
    have mem (x z : X) : Membership.mem (pred x) z <-> Path weak strict z x := by
      simp [pred]
    have sub (x y : X) (edge : weak x y \/ strict x y) : pred x <= pred y := by
      intro z hz
      exact (mem y z).mpr (((mem x z).mp hz).tail edge)
    refine Exists.intro (fun x => (pred x).card) (And.intro ?_ ?_)
    . intro x y xy
      exact Finset.card_le_card (sub x y (Or.inl xy))
    . intro x y xy
      apply Finset.card_lt_card
      refine And.intro (sub x y (Or.inr xy)) ?_
      intro rev
      have yy := (mem y y).mpr Relation.ReflTransGen.refl
      exact ok x y xy ((mem x y).mp (rev yy))

/-- Two observed comparisons suffice when each rival strictly improves
on the other menu's chosen point. -/
theorem twoChoices {strict : X -> X -> Prop} {score : X -> S}
    (preserves : forall x y, strict x y -> score x < score y)
    {a b c d : X} (bc : strict b c) (da : strict d a)
    (ab : score a <= score b) : score d < score c :=
  lt_trans (preserves d a da) (lt_of_le_of_lt ab (preserves b c bc))

structure Row where
  err : Nat
  work : Nat
  size : Nat

/-- This example needs strict improvement on all three axes only. -/
def Better (x y : Row) : Prop :=
  x.err < y.err /\ x.work < y.work /\ x.size < y.size

/-- Errors in units of 1e-24. -/
def a795 : Row := Row.mk 15411738900995820 32776 50
def b11 : Row := Row.mk 64154973868451940 18434 30
def c123 : Row := Row.mk 74584152561056500 26628 39
def d682 : Row := Row.mk 4326290371719486 14340 41

theorem comparisons : Better b11 c123 /\ Better d682 a795 := by
  unfold Better
  decide

/-- Even allowing A to tie with B, C cannot tie or beat D. -/
theorem fourRows (score : Row -> S)
    (preserves : forall x y, Better x y -> score x < score y)
    (first : score a795 <= score b11) :
    score d682 < score c123 :=
  twoChoices preserves comparisons.1 comparisons.2 first

end Connections.SharedOrdering
