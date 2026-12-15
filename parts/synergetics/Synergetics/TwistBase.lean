import Synergetics.BoxBase

/-! # A directed recurrence at the first reachable diagonal -/
set_option autoImplicit false
namespace Synergetics.Vacancy.Twist
open Synergetics.FCC
open Classical

/-- There are n steps remaining, including s diagonal-only moves that
must take place before any decrease of the transverse sum. -/
noncomputable def count (P : FCC.Point → Prop) (q : FCC.Point) :
    Nat → Nat → FCC.Point → Nat
  | 0, s, p => if P p ∧ p = q ∧ s = 0 then 1 else 0
  | n+1, 0, p => if P p then
       count P q n 0 (shift p (-1,1,0)) + count P q n 0 (shift p (-1,0,1)) +
       count P q n 0 (shift p (-1,-1,0)) + count P q n 0 (shift p (-1,0,-1)) else 0
  | n+1, s+1, p => if P p then
       count P q n (s+1) (shift p (-1,1,0)) + count P q n (s+1) (shift p (-1,0,1)) +
       count P q n s (shift p (0,1,1)) else 0

def clipped (m : Nat) (p : FCC.Point) : Prop := peak p ≤ 2*m
def free (_ : FCC.Point) : Prop := True

end Synergetics.Vacancy.Twist
