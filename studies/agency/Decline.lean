import Std
/- Models for reading Carse. Each result concerns its stated definitions only.
   Section numbers reference the supplied 1986 edition. Lean 4.28.0, ASCII. -/
set_option autoImplicit false
namespace Carse
variable {S P R A B : Type}

-- 1-10. Each eligible player submits at most one verdict.
def Verdict (eligible : P -> Prop) (ballot : P -> Option A) (a : A) : Prop :=
  (exists p, eligible p) /\ forall p, eligible p -> ballot p = some a

theorem verdictUnique {e : P -> Prop} {b : P -> Option A} {a c : A}
    (ha : Verdict e b a) (hc : Verdict e b c) : a = c := by
  cases ha.1 with
  | intro p hp => exact Option.some.inj ((ha.2 p hp).symm.trans (hc.2 p hp))
namespace Communication
variable {W R A : Type}
theorem commonAction (can : W -> R -> Prop) (allowed : W -> A -> Prop) :
    (exists act : R -> A, forall w r, can w r -> allowed w (act r)) <->
    forall r, exists a, forall w, can w r -> allowed w a := by
  constructor
  . rintro h r
    cases h with
    | intro act good => exact Exists.intro (act r) (fun w => good w r)
  intro h
  exact Exists.intro (fun r => Classical.choose (h r))
    (fun w r => Classical.choose_spec (h r) w)
end Communication
end Carse
namespace Decline
open Carse

theorem twoWinners :
    Verdict (fun _ : Bool => True) (fun _ => some [false,true]) [false,true] /\
    (forall v, Verdict (fun _ : Bool => True) (fun _ => some [false,true]) v ->
      v = [false,true]) /\
    Ne false true /\ Membership.mem [false,true] false /\ Membership.mem [false,true] true := by
  have h : Verdict (fun _ : Bool => True) (fun _ => some [false,true]) [false,true] :=
    And.intro (Exists.intro false trivial) (fun _ _ => rfl)
  exact And.intro h (And.intro (fun _ hv => verdictUnique hv h) (by decide))

-- True requests a decline. Only the vulnerable person's switch needs priority.
abbrev Votes := Bool -> Bool
def outside (w priority : Bool) (v : Votes) (i : Bool) : Bool :=
  if w = i then if priority = i then v i else false else v i

def works (w : Bool) (plan : Votes -> Bool) :=
  forall v i, outside w (plan v) v i = v i

-- Each priority setting can guarantee its own person, even with no sensor.
theorem individually (i w : Bool) (v : Votes) :
    outside w i v i = v i := by simp [outside]

theorem perState (w : Bool) : works w (fun _ => w) := by
  intro v i
  by_cases h : w = i <;> simp [outside,h]

-- Even a controller that reads both votes needs to distinguish the worlds.
def joint {R : Type} (see : Bool -> R) :=
  exists rule : R -> Votes -> Bool, forall w r, see w = r -> works w (rule r)

theorem sensorIff {R : Type} (see : Bool -> R) :
    joint see <-> Ne (see false) (see true) := by
  unfold joint
  rw [Communication.commonAction (fun w r => see w = r) works]
  constructor
  . intro all same
    apply Exists.elim (all (see true))
    intro plan ok
    let both : Votes := fun _ => true
    have a := ok false same both false
    have b := ok true rfl both true
    cases h : plan both <;> simp [outside,h] at a b <;> contradiction
  . intro diff r
    classical
    by_cases h : see false = r
    . refine Exists.intro (fun _ => false) ?_
      intro w hw
      cases w
      . exact perState false
      . exact False.elim (diff (h.trans hw.symm))
    . refine Exists.intro (fun _ => true) ?_
      intro w hw
      cases w
      . exact False.elim (h hw)
      . exact perState true

theorem hidden : Not (joint (fun _ => ())) := fun h => (sensorIff _).mp h rfl
theorem visible : joint id := (sensorIff _).mpr Bool.false_ne_true

-- Same receipt and alternating agenda credit. Compare one outside bit.
def audit (t : Nat) (v : Votes) := (v, t % 2)
theorem missed (t : Nat) :
    let allow : Votes := fun _ => false
    let refuse : Votes := fun i => i
    audit t refuse = (refuse,t % 2) /\
    audit t allow = (allow,t % 2) /\
    outside true false refuse true = outside true false allow true /\
    Ne (outside true true refuse true) (outside true true allow true) := by
  exact And.intro rfl (And.intro rfl (And.intro rfl (fun e => Bool.false_ne_true e.symm)))
end Decline

#print axioms Carse.Communication.commonAction
#print axioms Carse.verdictUnique
#print axioms Decline.twoWinners
#print axioms Decline.individually
#print axioms Decline.perState
#print axioms Decline.sensorIff
#print axioms Decline.hidden
#print axioms Decline.visible
#print axioms Decline.missed
