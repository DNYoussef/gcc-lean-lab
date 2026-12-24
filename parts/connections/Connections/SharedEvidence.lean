import Std

/-! # Acting on a relation without reporting its value

The first observer sees a row and the second sees a column. All pairs
are possible. A fixed message travels from the first to the second.
The goal can be to produce the requested agreement or disagreement,
or to have the second observer announce which one was requested.
These tasks can require different message alphabets. -/

set_option autoImplicit false
namespace Connections.SharedEvidence

variable {X Y M : Type}

/-- The two output actions must differ exactly when the table says true.
Neither party sees the other's action before choosing. -/
def Coordinate (goal : X -> Y -> Bool) (send : X -> M) : Prop :=
  exists left : X -> Bool, exists right : M -> Y -> Bool,
    forall x y, xor (left x) (right (send x) y) = goal x y

/-- The second observer must name the required relation directly. -/
def Announce (goal : X -> Y -> Bool) (send : X -> M) : Prop :=
  exists readout : M -> Y -> Bool, forall x y, readout (send x) y = goal x y

/-- Compare a row to its own answer in a fixed reference column. -/
def pattern (goal : X -> Y -> Bool) (base : Y) (x : X) (y : Y) :=
  xor (goal x base) (goal x y)

theorem announceIff (goal : X -> Y -> Bool) (send : X -> M) :
    Announce goal send <-> forall x t, send x = send t -> goal x = goal t := by
  constructor
  . intro h
    cases h
    rename_i f ok
    intro x t same
    funext y
    rw [<- ok x y, <- ok t y, same]
  . intro h
    classical
    let row (m : M) := if hm : exists x, send x = m then
      goal (Classical.choose hm) else fun _ => false
    refine Exists.intro row ?_
    intro x y
    have found : exists t, send t = send x := Exists.intro x rfl
    unfold row
    rw [dif_pos found]
    exact congrFun (h _ _ (Classical.choose_spec found)) y

/-- Row complements become identical after comparing with the reference.
Thus a message must distinguish patterns, not necessarily whole rows. -/
theorem coordinateIff (goal : X -> Y -> Bool) (send : X -> M) (base : Y) :
    Coordinate goal send <-> Announce (pattern goal base) send := by
  have cancel : forall a b c : Bool,
      xor (xor a b) (xor a c) = xor b c := by decide
  constructor
  . intro h
    cases h
    rename_i left rest
    cases rest
    rename_i right ok
    refine Exists.intro (fun m y => xor (right m base) (right m y)) ?_
    intro x y
    unfold pattern
    rw [<- ok x base, <- ok x y, cancel]
  . intro h
    cases h
    rename_i f ok
    refine Exists.intro (fun x => goal x base) (Exists.intro f ?_)
    intro x y
    rw [ok]
    exact (show forall a b : Bool, xor a (xor a b) = b by decide) _ _

/-- Two rows assigned the same message must have identical horizontal
changes across every pair of columns. -/
theorem rectangle {goal : X -> Y -> Bool} {send : X -> M}
    (ok : Coordinate goal send) {x t : X} (same : send x = send t) (u v : Y) :
    xor (goal x u) (goal x v) = xor (goal t u) (goal t v) := by
  exact congrFun ((announceIff _ send).mp ((coordinateIff _ _ u).mp ok) x t same) v

/-- Each observer has a local orientation and a mode, in that order. -/
abbrev Report := Prod Bool Bool

/-- Follow the relative orientation, reversing the request in joint high mode. -/
def request (x y : Report) := xor (xor x.1 y.1) (x.2 && y.2)

/-- No individual report, even with its mode, determines the required relation. -/
theorem hidden (x : Report) :
    request x (false,false) = !request x (true,false) /\
    request (false,false) x = !request (true,false) x := by
  cases x with
  | mk a b => cases a <;> cases b <;> decide

/-- Sending only the mode works for action, and every working message
must distinguish the two modes. -/
theorem modes (send : Report -> M) :
    Coordinate request send <-> forall x t, send x = send t -> x.2 = t.2 := by
  have form (x y : Report) :
      pattern request (false,false) x y = xor y.1 (x.2 && y.2) := by
    cases x with
    | mk a b =>
      cases y with
      | mk c d => cases a <;> cases b <;> cases c <;> cases d <;> decide
  rw [coordinateIff request send (false,false), announceIff]
  constructor
  . intro h x t same
    have point := congrFun (h x t same) (false,true)
    simpa [form] using point
  . intro h x t same
    funext y
    rw [form, form, h x t same]

/-- Naming the relation instead requires four distinct message values. -/
theorem fullRows (send : Report -> M) :
    Announce request send <-> forall x t, send x = send t -> x = t := by
  rw [announceIff]
  constructor
  . intro h x t same
    have unique : forall i j : Report,
        request i (false,false) = request j (false,false) ->
        request i (false,true) = request j (false,true) -> i = j := by
      intro i j
      cases i with
      | mk a b =>
        cases j with
        | mk c d => cases a <;> cases b <;> cases c <;> cases d <;> decide
    exact unique _ _ (congrFun (h x t same) _) (congrFun (h x t same) _)
  . intro h x t same
    rw [h x t same]

theorem split :
    Coordinate request Prod.snd /\
    Not (Announce request Prod.snd) /\
    Not (Coordinate request (fun _ => ())) /\ Announce request id := by
  refine And.intro ((modes _).mpr (fun _ _ h => h)) ?_
  refine And.intro (fun h => ?_) (And.intro (fun h => ?_) ?_)
  . exact Bool.false_ne_true (congrArg Prod.fst
      ((fullRows _).mp h (false,false) (true,false) rfl))
  . exact Bool.false_ne_true ((modes _).mp h (false,false) (false,true) rfl)
  . exact (fullRows _).mpr (fun _ _ h => h)

end Connections.SharedEvidence
