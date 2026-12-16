import Observations.ContactOrder

/-!
# Santangelo brief: two contact orders

Source: Physics-Briefs.zip, Santangelo, Lean/Extension.lean (`two_orders`).

Plain meaning: the path index k and the order of the cubic differ by two. For
d >= 0, the cubic along the path `direction k 1 d` equals `d ^ (k+2)`, and the
next path (index k+1) gives `d ^ (k+3)`, which is the previous value times `d`.

This is a direct corollary of `Observations.Joint.prescribe` (used with c = 1,
twice). The brief's statement is correct as written; nothing is weakened.
-/

noncomputable section
namespace Connections.Briefs
open Observations.Joint

theorem two_orders (k : Nat) {d : Real} (hd : 0 <= d) :
    cubic (direction (k+1) 1 d * d) (2*d) d =
      cubic (direction k 1 d * d) (2*d) d * d := by
  rw [prescribe (k+1) zero_le_one hd, prescribe k zero_le_one hd]
  simp only [one_mul]
  rw [pow_succ]

end Connections.Briefs
