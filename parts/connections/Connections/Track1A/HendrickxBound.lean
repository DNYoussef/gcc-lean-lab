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

Idea of the argument. View the natural numbers `a` and `b` as integers so subtraction is signed.
Expanding `(a - b)^2 >= 0` gives `4ab <= (a+b)^2`, the squared form of the two-variable
arithmetic-geometric mean inequality for these nonnegative inputs. The budget gives `(a+b)^2 <= 900`, hence
`ab <= 225`. Thus `ab >= 240` forces `a+b >= 31`. The pair (15, 16) attains both thresholds. For
uniqueness at sum 31, Lean checks the 32 possible values of `a`. On paper,
`a(31-a) = 240 - (a-15)(a-16)`, which is below 240 at every other integer (14 and 17 give 238).

Known or not, and the route. The two-variable inequality is textbook material [WikiAMGM2026]; the
route used here (expand the square of the difference) is the proof given in that article's lead.
We did not find the 31-input counting bound itself stated in the sources consulted; the
Hendrickx et al. paper below was opened in part [HJOV2014] and, in the sections read, contains no
per-round budget or product-of-budgets argument, so no route comparison is made for the counting
claim. The dependency count that would turn the arithmetic into a statement about schedules is
not in Lean.

References.

* [HJOV2014] Julien M. Hendrickx, Raphael M. Jungers, Alexander Olshevsky, Guillaume
  Vankeerberghen, "Graph diameter, eigenvalues, and minimum-time consensus", arXiv:1211.6324,
  2012 (sections 1 to 4 read). Background on exact average consensus in a minimum number of
  linear rounds, with lower bounds for linear consensus protocols. That paper concerns a fixed
  undirected graph; it is not the source of the counting bound below.
* [WikiAMGM2026] Wikipedia contributors, "Inequality of arithmetic and geometric means",
  Wikipedia, 2026, en.wikipedia.org/wiki/Inequality_of_arithmetic_and_geometric_means
  (the two-variable case in the lead).
-/

namespace Connections.Track1A

/-- If a + b <= 30 then the product a * b is at most 225 (the notes' product bound). -/
theorem hendrickx_mul_le_225 {a b : Nat} (h : a + b <= 30) : a * b <= 225 := by
  -- Cast a and b to the integers so that a - b is ordinary signed subtraction.
  have h' : (a : Int) + b <= 30 := by exact_mod_cast h
  -- With s = a+b: 4ab <= s^2 is `0 <= (a-b)^2`. Since 0 <= s <= 30 we have s^2 <= 30 s <= 900.
  -- The inequalities supplied to nlinarith suffice for ab <= 225.
  have : (a : Int) * b <= 225 := by
    nlinarith [sq_nonneg ((a : Int) - b), sq_nonneg ((a : Int) + b - 30),
      Int.natCast_nonneg a, Int.natCast_nonneg b]
  exact_mod_cast this

/-- If a * b >= 240 then a + b >= 31 (the notes' budget bound). -/
theorem hendrickx_two_round_budget {a b : Nat} (h : 240 <= a * b) : 31 <= a + b := by
  -- If the budget were at most 30, the previous theorem would give a * b <= 225, contradicting
  -- a * b >= 240.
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
  -- Only 32 values of a are possible (a <= 31, b = 31 - a); for each literal a the product
  -- a * b is linear in b, and omega checks that it reaches 240 only for a = 15 and a = 16.
  have ha : a <= 31 := by omega
  interval_cases a <;> omega

end Connections.Track1A
