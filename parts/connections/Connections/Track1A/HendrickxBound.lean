import Mathlib

/-!
# Two-round exact averaging: the 31-input counting bound (I17)

Source: the project's private notes on two-round exact averaging (not published). They
argue that if a row reads at most a values in round one and b in round two, any final value
depends on at most a * b original coordinates, and that exact averaging needs all 240
coefficients nonzero. A combined budget of at most 30 caps the product at 225, so
a * b >= 240 forces a + b >= 31. At 31 inputs only the budgets 15 and 16 reach a product of 240 or more. The
notes also say a directed 16 + 15 schedule attains 31; that schedule's existence rests on the
notes' construction certificate and is not proved here.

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

/-- If a + b <= 30 then the product a * b is at most 225 (the notes' product bound). -/
theorem hendrickx_mul_le_225 {a b : Nat} (h : a + b <= 30) : a * b <= 225 := by
  have h' : (a : Int) + b <= 30 := by exact_mod_cast h
  have : (a : Int) * b <= 225 := by
    nlinarith [sq_nonneg ((a : Int) - b), sq_nonneg ((a : Int) + b - 30),
      Int.natCast_nonneg a, Int.natCast_nonneg b]
  exact_mod_cast this

/-- If a * b >= 240 then a + b >= 31 (the notes' budget bound). -/
theorem hendrickx_two_round_budget {a b : Nat} (h : 240 <= a * b) : 31 <= a + b := by
  by_contra hlt
  have := hendrickx_mul_le_225 (a := a) (b := b) (by omega)
  omega

/-- The arithmetic bound is attained by budgets 15 and 16: 15 + 16 = 31 with product exactly
240. This checks the numbers only; the existence of the 240-node schedule with these budgets
(16 incoming values per node in one round, then 15 in the other) is the notes' construction. -/
theorem hendrickx_budget_attained : 15 * 16 = 240 /\ 15 + 16 = 31 := by
  decide

/-- At 31 inputs only the budgets 15 and 16 can reach a product of 240 or more (the notes' claim). -/
theorem hendrickx_budget_31_cases {a b : Nat} (hs : a + b = 31) (hp : 240 <= a * b) :
    (a = 15 /\ b = 16) \/ (a = 16 /\ b = 15) := by
  have ha : a <= 31 := by omega
  interval_cases a <;> omega

end Connections.Track1A
