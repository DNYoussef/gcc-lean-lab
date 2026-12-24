import Std

namespace Cut
variable {X : Type}

def Front (pool : X -> Prop) (better : X -> X -> Prop) (x : X) :=
  pool x /\ forall y, pool y -> Not (better y x)

def Safe (pool keep : X -> Prop) (better : X -> X -> Prop) :=
  forall x, pool x -> Not (keep x) -> exists y, pool y /\ keep y /\ better y x

theorem preserve {pool keep : X -> Prop} {better : X -> X -> Prop}
    (chain : forall a b c, better a b -> better b c -> better a c)
    (safe : Safe pool keep better) (x : X) :
    Front pool better x <-> Front (fun z => pool z /\ keep z) better x := by
  constructor
  . intro h
    refine And.intro (And.intro h.1 ?_) (fun y hy => h.2 y hy.1)
    apply Classical.byContradiction
    intro out
    cases safe x h.1 out with
    | intro y hy => exact h.2 y hy.1 hy.2.2
  . intro h
    refine And.intro h.1.1 ?_
    intro y hy beat
    by_cases k : keep y
    . exact h.2 y (And.intro hy k) beat
    . cases safe y hy k with
      | intro z hz => exact h.2 z (And.intro hz.1 hz.2.1) (chain z y x hz.2.2 beat)

-- Natural ranks suffice for exact comparisons on a finite menu.
def Dom (work size loss : X -> Nat) (y x : X) :=
  work y <= work x /\ size y <= size x /\ loss y <= loss x /\
  (work y < work x \/ size y < size x \/ loss y < loss x)

variable (pool keep : X -> Prop) (work size loss : X -> Nat)

theorem pareto (safe : Safe pool keep (Dom work size loss)) (x : X) :
    Front pool (Dom work size loss) x <->
    Front (fun z => pool z /\ keep z) (Dom work size loss) x := by
  apply preserve _ safe
  unfold Dom
  intros
  omega

-- For a common credit floor, an error gap must survive the floor.
theorem both (t : Nat) (gap : forall x, pool x -> Not (keep x) ->
      exists y, pool y /\ keep y /\ work y <= work x /\ size y <= size x /\
        max t (loss y) < loss x) :
    Safe pool keep (Dom work size loss) /\
    Safe pool keep (Dom work size (fun x => max t (loss x))) := by
  constructor <;> intro x hx gone <;>
    apply Exists.elim (gap x hx gone) <;> intro y h <;>
    refine Exists.intro y (And.intro h.1 (And.intro h.2.1 ?_)) <;>
    simp only [Dom] <;> omega

theorem prices (eligible : X -> Prop) (charge : X -> Nat)
    (cheaper : Safe eligible keep (fun y x => charge y < charge x)) (x : X) :
    Front eligible (fun y x => charge y < charge x) x <->
    Front (fun z => eligible z /\ keep z) (fun y x => charge y < charge x) x :=
  preserve (better := fun y x => charge y < charge x) (fun _ _ _ => Nat.lt_trans) cheaper x

-- Two distinct keys pass, with identical resources and different raw errors.
def one (b : Bool) : Nat := if b then 1 else 0

theorem lostTies :
    Dom (fun _ => 1) (fun _ => 1) one false true /\
    Not (Dom (fun _ => 1) (fun _ => 1) (fun b => max 1 (one b)) false true) /\
    Front (fun b => one b <= 1) (fun _ _ => (1 : Nat) < 1) true := by
  unfold Dom Front
  decide

#print axioms preserve
#print axioms pareto
#print axioms both
#print axioms prices
#print axioms lostTies
end Cut
