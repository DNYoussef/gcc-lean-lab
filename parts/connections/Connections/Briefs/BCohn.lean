import Mathlib

/-!
# Cohn brief: the cardinal cubic on unit representatives

Source: Computing-Briefs.zip, Cohn, Lean/Extension.lean (`cardinal`, `on_axis`);
context in the brief's private write-up (not published).

In the brief, for a unit representative `a` of an E8 line, `B(x) = t(4t^2-1)/3`
with `t = a . x` is called a cardinal cubic: unit representatives of distinct
E8 lines have inner products in {-1/2, 0, 1/2} (where B = 0; antipodal
representatives of the same line are excluded) and `a . a = 1` (where B = 1).

HONEST SCOPE: the two theorems below only evaluate the polynomial in `t` at
four scalars (-1/2, 0, 1/2 and 1). They say nothing about E8, inner products,
the 120 lines, or the basis claim; those were not formalized in the brief and
are not here. Neither theorem is a corollary of an existing repo theorem.

References (checked 2026-12-16 at the pages named).

* The 240 E8 roots are listed as an example of a sharp configuration in
  H. Cohn and A. Kumar, "Universally optimal distribution of points on
  spheres", J. Amer. Math. Soc. 20 (2007) 99-148, arXiv:math/0607446
  (abstract page).
* The 240-point kissing arrangement in R^8 and the tight 7-design in
  dimension 8 are unique: E. Bannai and N. J. A. Sloane, "Uniqueness of
  Certain Spherical Codes", Canadian Journal of Mathematics 33(2) (1981)
  437-449, doi:10.4153/CJM-1981-038-7 (publisher page, abstract read).
  Context only; nothing here uses either result.
-/

namespace Connections.Briefs

/-- The scalar cardinal cubic `t (4 t^2 - 1) / 3`. -/
noncomputable def cardinalCubic (t : Real) : Real := t * (4 * t^2 - 1) / 3

theorem cardinal (x : Real) (h : x = -(1/2) \/ x = 0 \/ x = 1/2) :
    cardinalCubic x = 0 := by
  unfold cardinalCubic
  rcases h with rfl | rfl | rfl <;> norm_num

theorem on_axis : cardinalCubic 1 = 1 := by
  unfold cardinalCubic; norm_num

end Connections.Briefs
