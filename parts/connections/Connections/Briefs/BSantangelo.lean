import Observations.ContactOrder

/-!
# Santangelo brief: two contact orders

Source: Physics-Briefs.zip, Santangelo, Lean/Extension.lean (`two_orders`).

Plain meaning: along the prescribed approach direction `direction k 1 d`, the
rigidity cubic equals `d ^ (k+2)`; the order-(k+1) approach therefore gives the
order-k value times `d`.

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
