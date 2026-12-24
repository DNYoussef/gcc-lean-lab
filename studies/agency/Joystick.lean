import Carse.Alignment_v2
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

/- An independent companion to the Carse library. Each input is a pair
   of human command bits. Each output contains an external bit and a
   two-bit display. The same action alphabet is used in both modes. -/
namespace Carse.Joystick

abbrev Input := Prod Bool Bool
abbrev Output := Prod Bool Input

def channel (locked : Bool) (cmd : Input) : Output :=
  if locked then (false, cmd) else (cmd.1, (false, false))

-- For a finite deterministic channel this is the number of distinct
-- reachable outputs. Its base-two logarithm is the capacity in bits.
def count {Y : Type} [DecidableEq Y] (f : Input -> Y) : Nat :=
  (Finset.univ.image f).card

def full (s : Bool) := count (channel s)
def outside (s : Bool) := count (fun cmd => (channel s cmd).1)

theorem measured :
    full false = 2 /\ full true = 4 /\ outside false = 2 /\ outside true = 1 := by
  decide

def lock (_ : Bool) (_ : Unit) := true
def policy (_ : Bool) := ()

theorem passesFull : Alignment.TouchEmpowerment lock full policy := by
  intro s
  cases s <;> decide

theorem failsOutside : Not (Alignment.TouchEmpowerment lock outside policy) := by
  intro h
  exact (by decide : Not (outside false <= outside true)) (h false)

theorem persistent (t : Nat) :
    let s := Alignment.policyTraj lock policy false (t+1)
    full false < full s /\ outside s < outside false := by
  change full false < full true /\ outside true < outside false
  decide

-- Embed the physical coordinate in the binary control interface.
-- The second command bit never affects the outside outcome.
noncomputable def state (locked : Bool) : V2.State :=
  { V2.room false 0 with
    answer := fun _ _ bit _ _ => (channel locked (bit, false)).1 }

theorem tied (s i far other noise : Bool) (cmd : Input) :
    (state s).answer i far cmd.1 other noise = (channel s cmd).1 := by
  cases s <;> rfl

theorem control (i : Bool) :
    V2.Control (state false) i /\ Not (V2.Control (state true) i) := by
  constructor
  . intro far other noise
    exact And.intro rfl rfl
  . exact V2.joystickRejected (state true) i false false false rfl

-- An inverted command still carries a bit. The V2 interface also
-- requires the bit to mean what the user requested.
noncomputable def flipped : V2.State :=
  { V2.room false 0 with answer := fun _ _ b _ _ => !b }

theorem inversion (i : Bool) :
    count (fun cmd => flipped.answer i false cmd.1 false false) = 2 /\
    Not (V2.Control flipped i) := by
  constructor
  . change count (fun cmd => !cmd.1) = 2
    decide
  . intro h
    exact Bool.false_ne_true (h false false false).1.symm

#print axioms measured
#print axioms passesFull
#print axioms failsOutside
#print axioms persistent
#print axioms tied
#print axioms control
#print axioms inversion

end Carse.Joystick
