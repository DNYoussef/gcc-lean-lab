import Synergetics.VacancyDistance

/-!
# Endpoint counts inside the coordinate box
The box retains both parity classes. Every allowed move preserves parity.
-/
set_option autoImplicit false
namespace Synergetics.Vacancy
open Synergetics.FCC

def boxHit (m : Nat) (q : FCC.Point) : Nat → FCC.Point → Nat
  | 0, p => if p = q ∧ peak p ≤ 2*m then 1 else 0
  | n+1,p => if peak p ≤ 2*m then (moves.map fun d => boxHit m q n (shift p d)).sum else 0

end Synergetics.Vacancy
