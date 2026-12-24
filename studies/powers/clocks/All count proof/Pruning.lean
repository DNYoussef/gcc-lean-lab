import Witness

open Tradeoffs Equalize
namespace Pruning
variable {A C : Type} [LE C] [LT C] [Std.IsLinearOrder C] [Std.LawfulOrderLT C]
variable {legal kept : A -> Prop} {r : A -> Scores C}

-- A raw dominator whose strict advantage cannot be erased by flooring.
def Resource (r : A -> Scores C) (w y : A) :=
  NoWorse (r w) (r y) /\ (r w 0 < r y 0 \/ r w 2 < r y 2)

theorem both [DecidableLE C] (sub : forall y, kept y -> legal y)
    (cert : forall y, legal y -> Not (kept y) -> exists w, kept w /\ Resource r w y)
    (cap : C) :
    SafePruning legal r kept /\ SafePruning legal (score cap cap r) kept := by
  constructor
  next =>
    refine { subset := sub, witness := ?_ }
    intro y hy out
    apply Exists.elim (cert y hy out)
    intro w hx
    have hw := hx.1
    have le := hx.2.1
    have lt := hx.2.2
    refine Exists.intro w (And.intro hw (And.intro le ?_))
    exact lt.elim (fun h => Exists.intro 0 h) (fun h => Exists.intro 2 h)
  next =>
    refine { subset := sub, witness := ?_ }
    intro y hy out
    apply Exists.elim (cert y hy out)
    intro w hx
    have hw := hx.1
    have le := hx.2.1
    have lt := hx.2.2
    refine Exists.intro w (And.intro hw (And.intro ?_ ?_))
    next =>
      intro i
      unfold score
      split
      next => exact monotoneCredit (Std.le_refl _) (le i)
      next => exact le i
    cases lt with
    | inl h => exact Exists.intro 0 (by simpa [score] using h)
    | inr h => exact Exists.intro 2 (by simpa [score] using h)

-- A registered decision has an eligibility predicate and a scalar charge.
def Best (pool ok : A -> Prop) (pay : A -> C) (x : A) :=
  pool x /\ ok x /\ forall y, pool y -> ok y -> pay x <= pay y

theorem registered {ok : A -> Prop} {pay : A -> C}
    (sub : forall y, kept y -> legal y)
    (cert : forall y, legal y -> ok y -> Not (kept y) ->
      exists w, kept w /\ ok w /\ pay w < pay y) (x : A) :
    Best kept ok pay x <-> Best legal ok pay x := by
  constructor
  next =>
    intro h
    refine And.intro (sub x h.1) (And.intro h.2.1 ?_)
    intro y hy ey
    by_cases k : kept y
    next => exact h.2.2 y k ey
    apply Exists.elim (cert y hy ey k)
    intro w hx
    have hw := hx.1
    have ew := hx.2.1
    have lt := hx.2.2
    exact Std.le_trans (h.2.2 w hw ew) (Std.le_of_lt lt)
  next =>
    intro h
    refine And.intro ?_ (And.intro h.2.1 (fun y k => h.2.2 y (sub y k)))
    apply Classical.byContradiction
    intro out
    apply Exists.elim (cert x h.1 h.2.1 out)
    intro w hx
    have hw := hx.1
    have ew := hx.2.1
    have lt := hx.2.2
    exact Std.not_lt_of_ge (h.2.2 w (sub w hw) ew) lt

def under (r : A -> Scores C) (e s : C) (x : A) :=
  r x 1 <= e /\ r x 2 <= s
def WorkCut (legal kept : A -> Prop) (r : A -> Scores C) :=
  forall y, legal y -> Not (kept y) ->
    exists w, kept w /\ under r (r y 1) (r y 2) w /\ r w 0 < r y 0

-- Check each excluded point at its own two ceilings.
theorem allCaps (sub : forall y, kept y -> legal y) (cert : WorkCut legal kept r)
    (e s : C) (x : A) :
    Best kept (under r e s) (fun y => r y 0) x <->
    Best legal (under r e s) (fun y => r y 0) x := by
  apply registered sub
  intro y hy ey out
  apply Exists.elim (cert y hy out)
  intro w hx
  have hw := hx.1
  have le := hx.2.1
  have lt := hx.2.2
  exact Exists.intro w (And.intro hw (And.intro
    (And.intro (Std.le_trans le.1 ey.1) (Std.le_trans le.2 ey.2)) lt))

-- Conversely, only attainment at each excluded point's own ceilings is needed.
theorem necessary (attain : forall y, legal y -> Not (kept y) ->
    exists w, Best legal (under r (r y 1) (r y 2)) (fun a => r a 0) w)
    (retain : forall e s x, Best legal (under r e s) (fun a => r a 0) x -> kept x) :
    WorkCut legal kept r := by
  intro y hy out
  apply Exists.elim (attain y hy out)
  intro w hx
  have win := hx
  refine Exists.intro w (And.intro (retain _ _ _ win) (And.intro win.2.1 ?_))
  apply Classical.byContradiction
  intro h
  apply out
  apply retain (r y 1) (r y 2)
  exact And.intro hy (And.intro (And.intro (Std.le_refl _) (Std.le_refl _))
    (fun z hz ez => Std.le_trans (Std.not_lt.mp h) (win.2.2 z hz ez)))

#print axioms Tradeoffs.criterion
#print axioms Witness.front
#print axioms Witness.strict
#print axioms both
#print axioms registered
#print axioms allCaps
#print axioms necessary
end Pruning
