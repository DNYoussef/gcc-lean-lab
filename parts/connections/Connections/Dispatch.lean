import Connections.OwnerOutage
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! Two travelers receive one shared instruction after one owner withdraws. -/
namespace Connections.OwnerOutage.Dispatch
open Finset

variable {Owner Report Plan : Type}

/-- The dispatcher sees only the report. Travelers follow their assigned
parts of the decoded plan without observations of their own. -/
def Can (safe : Owner -> Plan -> Prop) (seen : Owner -> Report) (m : Nat) :=
  exists send : Report -> Fin m, exists read : Fin m -> Plan,
    forall o, safe o (read (send (seen o)))

/-- If each outage has a plan but no plan handles two distinct outages,
the report must separate them and so must the transmitted instructions. -/
theorem separated [Nonempty Owner] [Fintype Owner] (safe : Owner -> Plan -> Prop)
    (plan : Owner -> Plan) (works : forall i, safe i (plan i))
    (apart : forall i j p, safe i p -> safe j p -> i = j)
    (seen : Owner -> Report) (m : Nat) :
    Can safe seen m <-> Function.Injective seen /\ Fintype.card Owner <= m := by
  constructor
  . intro h
    let send := h.choose
    let read := h.choose_spec.choose
    have ok : forall o, safe o (read (send (seen o))) := h.choose_spec.choose_spec
    have inj : Function.Injective (fun o => send (seen o)) := by
      intro i j eq
      change send (seen i) = send (seen j) at eq
      exact apart i j _ (ok i) (by rw [eq]; exact ok j)
    exact And.intro (fun _ _ eq => inj (congrArg send eq))
      (by simpa using Fintype.card_le_of_injective _ inj)
  . intro h
    have room : Fintype.card Owner <= Fintype.card (Fin m) := by simpa using h.2
    let encode := Classical.choice (Function.Embedding.nonempty_of_card_le room)
    refine Exists.intro (fun r => encode (Function.invFun seen r))
      (Exists.intro (fun t => plan (Function.invFun encode t)) ?_)
    intro i
    dsimp only
    rw [Function.leftInverse_invFun h.1 i, Function.leftInverse_invFun encode.injective i]
    exact works i

abbrev Seat (n : Nat) := Sum (Fin 3) (Fin n)

/-- Seat order fixes which traveler gets which seat. -/
abbrev safe [DecidableEq Owner] (owner : Fin 3 -> Owner) (n : Nat)
    (o : Owner) (p : Prod (Seat n) (Seat n)) :=
  Not (p.1 = p.2) /\
    Membership.mem (available (fun _ : Bool => univ) owner n o false) p.1 /\
    Membership.mem (available (fun _ : Bool => univ) owner n o true) p.2

def skip (i : Fin 3) : Prod (Seat 0) (Seat 0) :=
  if i = 0 then (Sum.inl 1, Sum.inl 2)
  else if i = 1 then (Sum.inl 0, Sum.inl 2)
  else (Sum.inl 0, Sum.inl 1)

def backup (i : Bool) : Prod (Seat 1) (Seat 1) :=
  if i then (Sum.inl 2, Sum.inr 0) else (Sum.inl 0, Sum.inl 1)

theorem three (seen : Fin 3 -> Report) (m : Nat) :
    Can (safe id 0) seen m <-> Function.Injective seen /\ 3 <= m := by
  rw [separated (safe id 0) skip (by decide) (by decide), Fintype.card_fin]

theorem two (seen : Bool -> Report) (m : Nat) :
    Can (safe shared 1) seen m <-> Function.Injective seen /\ 2 <= m := by
  rw [separated (safe shared 1) backup (by decide) (by decide), Fintype.card_bool]

end Connections.OwnerOutage.Dispatch
