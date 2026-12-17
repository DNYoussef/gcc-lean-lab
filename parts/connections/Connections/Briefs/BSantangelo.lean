import Observations.ContactOrder

/-!
# Santangelo brief: two contact orders

Source: a proposed lemma in the private Santangelo brief (not published).

Plain meaning: along the path `(direction k 1 d * d, 2*d, d)` the cubic equals `d^(k+2)`, so it
vanishes to order k+2 as d tends to 0 from above. For
d >= 0, the cubic along the path `direction k 1 d` equals `d ^ (k+2)`, and the
next path (index k+1) gives `d ^ (k+3)`, which is the previous value times `d`.

This is a direct corollary of `Observations.Joint.prescribe` (used with c = 1,
twice).

Idea: for c >= 0 and d >= 0, put A = `direction k c d`. On the path (A*d, 2*d, d) the cubic is
`d^2 ((34 + 45*d) A^2 - 90 - 45*d)`. The denominator 34 + 45*d is positive and the radicand
defining A is nonnegative, so squaring A recovers the radicand and the bracket equals `c*d^k`
(this is `Observations.Joint.prescribe`). With c = 1, raising k by one multiplies the value by d.
No outside source is cited.
-/

noncomputable section
namespace Connections.Briefs
open Observations.Joint

/-- For d >= 0, the cubic along path k+1 (value `d^(k+3)`) is the cubic along path k (value
`d^(k+2)`) times `d`. -/
theorem two_orders (k : Nat) {d : Real} (hd : 0 <= d) :
    cubic (direction (k+1) 1 d * d) (2*d) d =
      cubic (direction k 1 d * d) (2*d) d * d := by
  -- Replace both cubics by their prescribed values 1 * d^(k+1+2) and 1 * d^(k+2); both need d >= 0.
  rw [prescribe (k+1) zero_le_one hd, prescribe k zero_le_one hd]
  -- Drop the factors 1, leaving d^(k+1+2) = d^(k+2) * d, which is the law of exponents `pow_succ`.
  simp only [one_mul]
  rw [pow_succ]

end Connections.Briefs
