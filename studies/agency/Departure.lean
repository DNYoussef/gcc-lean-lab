import Carse.Cooperation

/- A route is a complete affordable chain of services, including reception
   and support at the destination. Dependencies are operators with a veto.
   An outage may be a coalition. No probabilistic independence assumption. -/
set_option autoImplicit false
namespace Sol.Departure
open Carse.Cooperation

variable {Route Owner : Type}

structure Menu (Route Owner : Type) where
  listed : Route -> Prop
  cost : Route -> Nat
  budget : Nat
  needs : Route -> Owner -> Prop

variable (m : Menu Route Owner)

def Fits (r : Route) := m.listed r /\ m.cost r <= m.budget

def Works (down : Owner -> Prop) (r : Route) :=
  Fits m r /\ forall o, down o -> Not (m.needs r o)

def Veto (down : Owner -> Prop) :=
  forall r, Fits m r -> exists o, down o /\ m.needs r o

theorem blockedIff (down : Owner -> Prop) :
    Veto m down <-> Not (exists r, Works m down r) := by
  constructor
  . intro h ready
    cases ready with
    | intro r hr =>
      cases h r hr.1 with
      | intro o ho => exact hr.2 o ho.1 ho.2
  . intro no r ok
    by_contra bad
    exact no (Exists.intro r (And.intro ok (fun o x y => bad (Exists.intro o (And.intro x y)))))

-- A menu of any positive size. Every carrier requires the same port.
def captive (n : Nat) : Menu (Fin (n+1)) Bool :=
  {listed := fun _ => True, cost := fun _ => 1, budget := 1,
   needs := fun _ o => o = true}

theorem advertisedButStranded (n : Nat) :
    (forall r, Works (captive n) (fun _ => False) r) /\
    Not (exists r, Works (captive n) (fun o => o = true) r) := by
  constructor
  . intro r
    exact And.intro (And.intro trivial le_rfl) (fun _ h => h.elim)
  . apply (blockedIff _ _).mp
    exact fun _ _ => Exists.intro true (And.intro rfl rfl)

-- Two routes with different owners. The choice must be made once.
def split : Menu Bool Bool :=
  {listed := fun _ => True, cost := fun _ => 1, budget := 1,
   needs := fun r o => r = o}

def live (down r : Bool) := Works split (fun o => o = down) r

theorem liveIff (down r : Bool) : live down r <-> Ne r down := by
  simp [live, Works, Fits, split]

theorem disjointFailsBlind :
    (forall d, exists r, live d r) /\
    Not (exists r, forall d, live d r) := by
  constructor
  . intro d
    exact Exists.intro (!d) ((liveIff _ _).mpr (by cases d <;> decide))
  . rintro h
    cases h with
    | intro r hr => exact (liveIff r r).mp (hr r) rfl

-- With one unknown outage, each required signer must distinguish
-- both states. Records need not share an encoding.
theorem departureIff {I R : Type} (obs : I -> Bool -> R) :
    (exists f, Implementable obs f /\ forall d, live d (f d)) <->
      forall i, Ne (obs i false) (obs i true) := by
  constructor
  . intro h i eq
    cases h with
    | intro f hf =>
      have same := constantOnLinks obs hf.1 (.same i eq)
      have l := (liveIff _ _).mp (hf.2 false)
      have r := (liveIff _ _).mp (hf.2 true)
      rw [<- same] at r
      cases e : f false
      . exact l e
      . exact r e
  . intro separates
    classical
    refine Exists.intro Bool.not (And.intro ?_ (fun d => (liveIff _ _).mpr ?_))
    . intro i
      refine Exists.intro (fun x => if obs i false = x then true else false) ?_
      intro d
      cases d <;> simp [separates i]
    . cases d <;> decide

end Sol.Departure
