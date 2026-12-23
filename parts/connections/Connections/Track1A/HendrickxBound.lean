import Mathlib

/-!
# Two-round exact averaging: the 31-input counting bound (I17)

The project's private notes on exact averaging consider two rounds. In the
first, each row reads at most `a` original coordinates. In the second, each
row uses at most `b` first-round values. A final support lies in the union
of at most `b` sets of size at most `a`. Exact averaging needs all 240 original
coordinates, so `a * b >= 240`. A budget of at most 30 gives `a * b <= 225`.
Thus `a + b >= 31`. At 31 only the budgets 15 and 16, in either order,
reach a product of 240. The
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

The arithmetic bound follows directly by expanding the nonnegative
square of the difference, as in the two-variable arithmetic-geometric
mean inequality.
[HJOV2014, Proposition 2] gives a graph of diameter two on which two
rounds of graph-constrained linear updates cannot average exactly.
Theorem 3 gives sufficient spectral conditions for a product of updates
in diameter time. Neither result supplies the row budgets here. The Lean
theorems start with the arithmetic constraints.

References.

* [HJOV2014] Julien M. Hendrickx, Raphael M. Jungers, Alexander Olshevsky, Guillaume
  Vankeerberghen, "Graph diameter, eigenvalues, and minimum-time consensus",
  Automatica, 2014. doi:10.1016/j.automatica.2013.11.034. See arXiv:1211.6324v3
  (2013), Proposition 2 and Theorem 3, pp. 4-5. https://arxiv.org/pdf/1211.6324v3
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
