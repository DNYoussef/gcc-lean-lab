import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
Equal reported values can hide different real approximations.
The rational windows below are explicit hypotheses for an application.
-/

namespace Connections.RoundingTie

/-- Two residual transforms give different Newton ratios away from a zero. -/
theorem ratioGap {t : Real} (ht : Ne t 0) :
    Real.tanh t < Real.exp t - 1 := by
  have hp := Real.exp_pos t
  have hn : Ne (Real.exp t - 1) 0 :=
    sub_ne_zero.mpr (fun h => ht (Real.exp_injective (h.trans Real.exp_zero.symm)))
  rw [Real.tanh_eq]
  have pos := add_pos hp (Real.exp_pos (-t))
  field_simp
  apply lt_of_mul_lt_mul_left _ hp.le
  have hi := Real.exp_add t (-t)
  rw [add_neg_cancel, Real.exp_zero] at hi
  nlinarith only [mul_pos hp (sq_pos_of_ne_zero hn), hi, congrArg (fun x : Real => x * Real.exp t) hi]

/-- The nearest grid index is unique in the interior of its cell. -/
theorem nearest {x : Real} {n : Int}
    (h : |x - (n : Real)| < 1/2) (j : Int) (ne : Ne j n) :
    |x - (n : Real)| < |x - (j : Real)| := by
  have ha := abs_lt.mp h
  rcases lt_or_gt_of_ne ne with hj | hj
  next =>
    have gap : (j : Real) + 1 <= n := by exact_mod_cast Int.add_one_le_of_lt hj
    exact lt_of_lt_of_le (by linarith : |x - (n : Real)| < x - (j : Real)) (le_abs_self _)
  next =>
    have gap : (n : Real) + 1 <= j := by exact_mod_cast Int.add_one_le_of_lt hj
    exact lt_of_lt_of_le (by linarith : |x - (n : Real)| < -(x - (j : Real))) (neg_le_abs _)

/-- The grid spacing here is 2^(-53). -/
def cell (x : Real) : Prop :=
  |9007199254740992 * x - 5471605179361408| < 1/2

/-- Strictly closer in grid units to the stated index than to any other. -/
theorem uniqueIndex {x : Real} (hx : cell x) (j : Int) (hj : Ne j 5471605179361408) :
    |9007199254740992 * x - 5471605179361408| < |9007199254740992 * x - (j : Real)| := by
  have h := nearest (x := 9007199254740992 * x) (n := 5471605179361408)
  norm_num at h
  exact h hx j hj

/-- Closed decimal interval one unit wide in the 26th place. -/
def window (n : Nat) (x : Real) : Prop :=
  (n : Real) <= 10^26 * x /\ 10^26 * x <= (n : Real) + 1

/-- Three external enclosures suffice to order the answers, compare errors
and put both answers and the target in the same open rounding cell. -/
theorem windows {a r b : Real}
    (ha : window 60747020517852949505259638 a)
    (hr : window 60747020517852949506597729 r)
    (hb : window 60747020517852949506627133 b) :
    a < r /\ r < b /\ b - r < r - a /\ cell a /\ cell r /\ cell b := by
  unfold window at *
  unfold cell
  simp only [abs_lt]
  norm_num at *
  repeat' apply And.intro
  all_goals linarith

/-- The three windows are jointly inhabited, even by rational points. -/
theorem witness :
    let a : Real := 60747020517852949505259638 / 10^26
    let r : Real := 60747020517852949506597729 / 10^26
    let b : Real := 60747020517852949506627133 / 10^26
    a < r /\ r < b /\ b - r < r - a /\ cell a /\ cell r /\ cell b := by
  dsimp only
  apply windows <;> norm_num [window]

end Connections.RoundingTie
