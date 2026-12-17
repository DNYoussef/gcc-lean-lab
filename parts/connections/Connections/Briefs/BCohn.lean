import Mathlib

/-!
# Cohn brief: the cardinal cubic on unit representatives

Source: two proposed lemmas in the private Cohn brief (not published).

An E8 root line is the line spanned by two opposite roots. In the brief, for a unit
representative `a` of an E8 line, `B(x) = t(4t^2-1)/3`
with `t = a . x` is called a cardinal cubic (value 1 at `a` itself and value 0 at the
brief's off-line inner products): unit representatives of distinct
E8 lines have inner products in {-1/2, 0, 1/2} (where B = 0; antipodal
representatives of the same line are excluded) and `a . a = 1` (where B = 1).

HONEST SCOPE: the two theorems below only evaluate the polynomial in `t` at
four scalars (-1/2, 0, 1/2 and 1). They say nothing about E8, inner products,
the 120 lines, or the basis claim; those are background to the evaluations and are not
proved here. Both proofs evaluate the polynomial directly.

References (checked 2026-12-16 at the pages named).

* [CohnKumar2007] H. Cohn and A. Kumar, "Universally optimal distribution of points on
  spheres", J. Amer. Math. Soc. 20 (2007) 99-148, arXiv:math/0607446 (abstract only). The
  abstract names the minimal vectors of E8 (the 240 roots) among its examples of sharp
  configurations.
* [BannaiSloane1981] E. Bannai and N. J. A. Sloane, "Uniqueness of Certain Spherical Codes",
  Canadian Journal of Mathematics 33(2) (1981)
  437-449, doi:10.4153/CJM-1981-038-7 (publisher page, abstract only). The publisher abstract is
  cited for the uniqueness of the 240-sphere kissing arrangement in dimension eight.
  Context only; nothing here uses either result.
-/

namespace Connections.Briefs

/-- The scalar cardinal cubic `t (4 t^2 - 1) / 3`. -/
noncomputable def cardinalCubic (t : Real) : Real := t * (4 * t^2 - 1) / 3

/-- The cardinal cubic vanishes at `-1/2`, `0` and `1/2`: the three values the brief
assigns to inner products of distinct line representatives (not proved here). Direct evaluation:
`t (4 t^2 - 1) / 3` is zero at `t = 0` and at `4 t^2 = 1`. -/
theorem cardinal (x : Real) (h : x = -(1/2) \/ x = 0 \/ x = 1/2) :
    cardinalCubic x = 0 := by
  unfold cardinalCubic
  -- Three cases for `x`; in each, `norm_num` evaluates `t * (4 * t^2 - 1) / 3` to zero.
  rcases h with rfl | rfl | rfl <;> norm_num

/-- The cardinal cubic equals one at `t = 1`, the inner product of a unit vector with itself:
`1 * (4 - 1) / 3 = 1`. -/
theorem on_axis : cardinalCubic 1 = 1 := by
  unfold cardinalCubic; norm_num

end Connections.Briefs
