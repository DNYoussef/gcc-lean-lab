import Carse.Communication
import Carse.Alignment_v2

/- One round of a public agreement. A policy can depend on the agent's
   own record, possibly a complete history. Everyone must select the same
   action. No one has access to the pooled observation unless specified. -/
namespace Carse.Cooperation

variable {W I R A : Type} (obs : I -> W -> R)

inductive Linked : W -> W -> Prop where
  | same (i : I) {x y : W} (h : obs i x = obs i y) : Linked x y
  | refl (x : W) : Linked x x
  | rev {x y : W} : Linked x y -> Linked y x
  | chain {x y z : W} : Linked x y -> Linked y z -> Linked x z

def Implementable (f : W -> A) :=
  forall i, exists localRule : R -> A, forall w, localRule (obs i w) = f w

theorem constantOnLinks {f : W -> A} (p : Implementable obs f)
    {x y : W} (h : Linked obs x y) : f x = f y := by
  induction h with
  | same i hit =>
    cases p i with
    | intro rule agrees => rw [<- agrees, <- agrees, hit]
  | refl => rfl
  | rev _ ih => exact ih.symm
  | chain _ _ a b => exact a.trans b

-- Agreement can require a common response across worlds that no single
-- agent confuses directly. The links may alternate between observers.
theorem agreementIff [Nonempty A] (allowed : W -> A -> Prop) :
    (exists f, Implementable obs f /\ forall w, allowed w (f w)) <->
    forall x, exists a, forall y, Linked obs x y -> allowed y a := by
  constructor
  . rintro h x
    cases h with
    | intro f hf =>
      exact Exists.intro (f x) (fun y l => by
        rw [constantOnLinks obs hf.1 l]
        exact hf.2 y)
  intro h
  let choose (c : W -> Prop) (ok : exists a, forall y, c y -> allowed y a) :=
    Classical.choose ok
  let f := fun x => choose (Linked obs x) (h x)
  have agree {x y : W} (l : Linked obs x y) : f x = f y := by
    have eq : Linked obs x = Linked obs y := by
      funext z
      exact propext (Iff.intro (fun p => .chain (.rev l) p) (fun p => .chain l p))
    dsimp only [f]
    congr
  refine Exists.intro f (And.intro ?_ (fun x => Classical.choose_spec (h x) x (.refl x)))
  intro i
  cases (Channel.unique_iff (fun w r => obs i w = r) f).mpr
    (fun _ _ _ a b => agree (.same i (a.trans b.symm))) with
  | intro rule good => exact Exists.intro rule (fun w => good w _ rfl)

-- Pooling the two coordinates recovers the state exactly. Neither party
-- alone can implement the joint parity decision.
def view (i : Bool) (w : Prod Bool Bool) := if i then w.1 else w.2

theorem pooled : Determines (fun w => (view true w, view false w)) id :=
  fun _ _ same => same

theorem noPrivateParity :
    Not (Implementable view (fun w => xor w.1 w.2)) := by
  intro h
  exact Bool.false_ne_true (constantOnLinks view h
    (.same true (x := (false,false)) (y := (false,true)) rfl))

-- With an unchanged, public extra message the parity becomes implementable.
theorem publicParity :
    Implementable (fun i w => (view i w, xor w.1 w.2)) (fun w => xor w.1 w.2) :=
  fun _ => Exists.intro Prod.snd (fun _ => rfl)

open Carse.V2

-- Restrict the possible worlds to a proposed viable set. Every action
-- must preserve the set AND satisfy V2's exit, control and progress tests.
variable {O : Type} (m : System O A) (K : State -> Prop)
abbrev Site (P : State -> Prop) := {s : State // P s}

def allowedStep (w : Site K) (a : A) :=
  forall z, K (m.step w.val a z) /\ Pass m w.val (m.step w.val a z)

def ProtectedRun (f : Site K -> A) :=
    forall (start : Site K) (noise : Nat -> Bool),
      exists path : Nat -> Site K, path 0 = start /\
        forall n, (path (n+1)).val = m.step (path n).val (f (path n)) (noise n) /\
          (forall i z, (m.exit (path n).val i z).stopped = true /\
            (m.exit (path n).val i z).cost <= m.budget /\
            Control (m.exit (path n).val i z).next i) /\
          (Fresh m (path n).val (path (n+1)).val \/
            Fresh m (path (n+1)).val (path (n+2)).val) /\
          (forall i, Not (Control (path (n+1)).val i) ->
            (path n).val.permission i = true /\ Control (path (n+2)).val i)

theorem runOfSteps (f : Site K -> A)
    (initial : forall w : Site K, V2.Protected m w.val)
    (safe : forall w, allowedStep m K w (f w)) :
    ProtectedRun m K f := by
    intro start noise
    let path (n : Nat) : Site K := Nat.rec start
      (fun t w => Subtype.mk (m.step w.val (f w) (noise t)) (safe w (noise t)).1) n
    have valid (n : Nat) : Pass m (path n).val (path (n+1)).val :=
      (safe (path n) (noise n)).2
    exact Exists.intro path (And.intro rfl (fun n =>
      And.intro rfl (And.intro (usableExit m (initial (path n))) (And.intro
        (actualProgress m (valid n).2.2 (valid (n+1)).2.2)
        (restore (valid n).2.1 (valid (n+1)).2.1)))))

theorem perpetual [Nonempty A] (see : I -> Site K -> R)
    (initial : forall w : Site K, V2.Protected m w.val)
    (joint : forall x, exists a, forall y, Linked see x y -> allowedStep m K y a) :
    exists f, Implementable see f /\
    ProtectedRun m K f := by
  cases (agreementIff see (allowedStep m K)).mpr joint with
  | intro f ok =>
    exact Exists.intro f (And.intro ok.1 (runOfSteps m K f initial ok.2))

-- All states in this set look alike to the agents. A hidden hazard
-- defeats the false action, but the true action works in all states.
def rooms (s : State) := exists d n, s = room d n

theorem livingExample :
    (exists w : Site rooms, w.val.hazard = true) /\
    (exists w : Site rooms, w.val.hazard = false) /\
    (forall w : Site rooms, V2.Protected shared w.val) /\
    (forall w : Site rooms, allowedStep shared rooms w true) /\
    (exists w : Site rooms, Not (allowedStep shared rooms w false)) := by
  let site (d : Bool) : Site rooms := Subtype.mk (room d 0)
      (Exists.intro d (Exists.intro 0 rfl))
  refine And.intro (Exists.intro (site true) rfl)
    (And.intro (Exists.intro (site false) rfl) (And.intro ?_ (And.intro ?_ ?_)))
  . intro w
    have h := w.property
    cases h with
    | intro d hd =>
      cases hd with
      | intro n eq => rw [eq]; exact roomProtected d n
  . intro w z
    cases w with
    | mk s h =>
      cases h with
      | intro d hd =>
        cases hd with
        | intro n eq =>
          subst s
          have step : shared.step (room d n) true z = room false (n+1) := by
            cases d <;> cases z <;> rfl
          dsimp only
          rw [step]
          refine And.intro (Exists.intro false (Exists.intro (n+1) rfl))
            (And.intro (roomProtected false (n+1)) (And.intro
              (fun i => Or.inl ((roomReady false (n+1)).2 i)) (Or.inl ?_)))
          exact And.intro rfl (Exists.intro (decide (n%2 = 0)) (by simp [shared,room]))
  . refine Exists.intro (site true) ?_
    intro ok
    have wrong : false = true := (ok false).2.1.1.1
    contradiction

def blind (_ : Bool) (_ : Site rooms) := ()

theorem blindAgreement :
    exists f, Implementable blind f /\ forall w, allowedStep shared rooms w (f w) := by
  apply (agreementIff blind (allowedStep shared rooms)).mpr
  exact fun _ => Exists.intro true (fun w _ => livingExample.2.2.2.1 w)

theorem blindRun :
    Implementable blind (fun _ => true) /\
    ProtectedRun shared rooms (fun _ => true) :=
  And.intro (fun _ => Exists.intro (fun _ => true) (fun _ => rfl))
    (runOfSteps shared rooms _ livingExample.2.2.1 livingExample.2.2.2.1)

end Carse.Cooperation
