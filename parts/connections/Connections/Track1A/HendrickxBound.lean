import Mathlib

/-!
# Two-round exact averaging: the 31-input counting bound (I17)

Source: `Downloads/math/Hendrickx.pdf`, page 3 ("03 / LOWER BOUND AND OPEN CASE"):

  "If a row reads at most a values in round one and b in round two, any final value can
   depend on at most ab original coordinates. Exact averaging requires all 240 coefficients
   to be nonzero. For a + b <= 30 the product is at most 225.
   ab >= 240 implies a + b >= 31."

and later on the same page: "At 31 inputs only 15 and 16 can achieve a product of 240 or
more." Page 1 states that the directed 16 + 15 schedule attains 31; that schedule's existence
rests on the source's construction certificate and is not proved here.

Only the arithmetic is formalized here. The dependency count (a final value depends on at
most `a * b` inputs) and the matrix factorizations stay outside Lean, as the source says.

References (checked 2026-12-16 at the arXiv abstract page).

* Background on exact average consensus in a minimum number of linear
  rounds, with lower bounds for linear consensus protocols:
  J. M. Hendrickx, R. M. Jungers, A. Olshevsky, G. Vankeerberghen, "Graph
  diameter, eigenvalues, and minimum-time consensus", arXiv:1211.6324.
  That paper concerns a fixed undirected graph; it is background, not the
  source of the counting bound below.
-/

namespace Connections.Track1A

/-- Source, p3: "For a + b <= 30 the product is at most 225." -/
theorem hendrickx_mul_le_225 {a b : Nat} (h : a + b <= 30) : a * b <= 225 := by
  have h' : (a : Int) + b <= 30 := by exact_mod_cast h
  have : (a : Int) * b <= 225 := by
    nlinarith [sq_nonneg ((a : Int) - b), sq_nonneg ((a : Int) + b - 30),
      Int.natCast_nonneg a, Int.natCast_nonneg b]
  exact_mod_cast this

/-- Source, p3: "ab >= 240 implies a + b >= 31." -/
theorem hendrickx_two_round_budget {a b : Nat} (h : 240 <= a * b) : 31 <= a + b := by
  by_contra hlt
  have := hendrickx_mul_le_225 (a := a) (b := b) (by omega)
  omega

/-- The arithmetic bound is attained by budgets 15 and 16: 15 + 16 = 31 with product exactly
240. This checks the numbers only; the existence of the 240-node schedule with these budgets
(source p1: "16 incoming values per node, followed by 15") is the source's construction. -/
theorem hendrickx_budget_attained : 15 * 16 = 240 /\ 15 + 16 = 31 := by
  decide

/-- Source, p3: "At 31 inputs only 15 and 16 can achieve a product of 240 or more." -/
theorem hendrickx_budget_31_cases {a b : Nat} (hs : a + b = 31) (hp : 240 <= a * b) :
    (a = 15 /\ b = 16) \/ (a = 16 /\ b = 15) := by
  have ha : a <= 31 := by omega
  interval_cases a <;> omega

end Connections.Track1A
