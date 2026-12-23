import Synergetics.Space
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp

/-!
# Tetravolume is a ratio of actual volumes

Claim ids (ledger/status.tsv): syn1_18-C12 and syn1_01-C3. In raw Cartesian coordinates a
nearest-neighbor edge has squared length 2. The reference tetrahedron has
determinant of absolute value 2. The standard simplex's measure cancels.

[Fuller1975], Figure 415.22, takes the regular tetrahedron as the
unit of volume. The coordinates in this file give
each reference edge raw squared length two. Dividing by two makes
the squared edge unit one. The volume divisor also happens to be
two, for a separate reason. It is the absolute determinant of the
three reference edges.

In `hull_measure` the image formula for a linear map in [Mathlib2026]
applies to a copy of the coordinate simplex. Its measure cancels in
`tv_eq_volume_ratio`. Only the reference needs positive volume. A flat
or repeated input gives zero on both sides.

References
[Fuller1975] R. Buckminster Fuller with E. J. Applewhite.
Synergetics: Explorations in the Geometry of Thinking.
Macmillan, 1975. isbn:0-02-541870-X

[Mathlib2026] The mathlib community.
Mathlib.
Version 4.28.0, revision 8f9d9cff6bd7, 2026.
-/
namespace Synergetics
open MeasureTheory
open scoped Pointwise
noncomputable section

/-- Squared Euclidean distance in units of the nearest-neighbor spacing. -/
def edgeSq (a b : Point) : ℝ :=
  ((b 0 - a 0)^2 + (b 1 - a 1)^2 + (b 2 - a 2)^2) / 2

/-- All six edges of the chosen reference have normalized squared length one. -/
theorem reference_regular :
    edgeSq v w = 1 ∧ edgeSq v z = 1 ∧ edgeSq v apex = 1 ∧
    edgeSq w z = 1 ∧ edgeSq w apex = 1 ∧ edgeSq z apex = 1 := by
  norm_num [edgeSq, v, w, z, apex, Matrix.cons_val_two]

/-- Polynomial form, also used over the integers for lattice arithmetic. -/
def triple {R : Type*} [CommRing R] (a b c : Fin 3 → R) : R :=
  a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 +
    a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0

/-- The signed determinant of the three edge vectors based at the first vertex. -/
def orient {R : Type*} [CommRing R] (a b c d : Fin 3 → R) : R :=
  triple (b-a) (c-a) (d-a)

/-- Unsigned volume relative to the reference regular tetrahedron. -/
def tv (a b c d : Point) : ℝ := |orient a b c d| / 2

/-- The absolute value gives a nonnegative volume for each ordered input. The adjacent
swaps below describe what happens when the order changes. -/
theorem tv_nonneg (a b c d : Point) : 0 ≤ tv a b c d :=
  div_nonneg (abs_nonneg _) (by norm_num)

/-- The three raw reference edges have signed determinant two in the given order. -/
theorem reference_det : orient v w z apex = 2 := by
  norm_num [orient, triple, v, w, z, apex, Matrix.cons_val_two]

/-- Dividing the absolute reference determinant by two sets the volume unit. -/
theorem reference_tv : tv v w z apex = 1 := by
  norm_num [tv, reference_det]

/-- A common translation leaves each edge difference unchanged. -/
theorem translate_tv (a b c d t : Point) :
    tv (t+a) (t+b) (t+c) (t+d) = tv a b c d := by
  simp [tv, orient]

/-- Scaling by a real number multiplies tetravolume by the cube of its absolute value. -/
theorem scale_tv (a b c d : Point) (r : ℝ) :
    tv (r • a) (r • b) (r • c) (r • d) = |r| ^ 3 * tv a b c d := by
  -- Scaling contributes one factor to each of the three edge columns.
  have h : orient (r • a) (r • b) (r • c) (r • d) = r ^ 3 * orient a b c d := by
    simp only [orient, triple, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [tv, h, abs_mul, abs_pow, tv]
  ring

/-- A natural subdivision frequency gives ordinary cubic scaling, including frequency zero. -/
theorem frequency_tv (a b c d : Point) (n : ℕ) :
    tv ((n : ℝ) • a) ((n : ℝ) • b) ((n : ℝ) • c) ((n : ℝ) • d) =
      (n : ℝ)^3 * tv a b c d := by
  rw [scale_tv, abs_of_nonneg (Nat.cast_nonneg n)]

/-- Swapping consecutive labels reverses orientation, preserving tetravolume. -/
theorem swap_first (a b c d : Point) : orient b a c d = -orient a b c d := by
  simp only [orient, triple, Pi.sub_apply]
  ring

/-- Exchanging the second and third vertices changes the sign of the determinant. -/
theorem swap_middle (a b c d : Point) : orient a c b d = -orient a b c d := by
  simp only [orient, triple]
  ring

/-- Exchanging the final two vertices changes the sign of the determinant. -/
theorem swap_last (a b c d : Point) : orient a b d c = -orient a b c d := by
  simp only [orient, triple]
  ring

/-- Columns are the three outgoing edge vectors. -/
def edgeMatrix (a b c d : Point) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Matrix.of ![b-a, c-a, d-a]).transpose

/-- The determinant of the edge columns expands to the orientation polynomial. -/
theorem edgeMatrix_det (a b c d : Point) :
    (edgeMatrix a b c d).det = orient a b c d := by
  rw [edgeMatrix, Matrix.det_transpose, Matrix.det_fin_three]
  rfl

/-- The convex hull of zero and the three coordinate unit points. -/
def coordinateSimplex : Set Point :=
  hull 0 (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)

/-- Map the three coordinate directions to the edges and then translate to the base vertex. -/
theorem affine_image_hull (a b c d : Point) :
    hull a b c d = a +ᵥ ((edgeMatrix a b c d).toLin' '' coordinateSimplex) := by
  -- Check the three nonzero vertices of the coordinate simplex against the matrix columns.
  have h0 : (edgeMatrix a b c d).toLin' (Pi.single 0 1) = b-a :=
    by rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]; rfl
  have h1 : (edgeMatrix a b c d).toLin' (Pi.single 1 1) = c-a :=
    by rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]; rfl
  have h2 : (edgeMatrix a b c d).toLin' (Pi.single 2 1) = d-a :=
    by rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]; rfl
  -- Linear image and translation commute with taking the convex hull.
  rw [coordinateSimplex, hull, hull, LinearMap.image_convexHull, ← convexHull_vadd]
  simp only [Set.image_insert_eq, Set.image_singleton, map_zero, h0, h1, h2]
  change _ = convexHull ℝ ((fun p => a + p) '' ({0, b-a, c-a, d-a} : Set Point))
  simp only [Set.image_insert_eq, Set.image_singleton, add_zero, add_sub_cancel]

/-- The absolute edge determinant scales the common coordinate simplex measure. -/
theorem hull_measure (a b c d : Point) :
    volume (hull a b c d) =
      ENNReal.ofReal |orient a b c d| * volume coordinateSimplex := by
  -- Discard the translation and apply the measure formula to the linear image.
  rw [affine_image_hull, measure_vadd, Measure.addHaar_image_linearMap,
    LinearMap.det_toLin', edgeMatrix_det]

/-- The hull of four points is compact, so its Lebesgue measure is finite. -/
theorem hull_compact (a b c d : Point) : IsCompact (hull a b c d) :=
  (Set.Finite.insert a (Set.Finite.insert b (Set.Finite.insert c
    (Set.finite_singleton d)))).isCompact_convexHull

/-- The reference hull has interior and finite measure, giving positive real volume. -/
theorem unit_measure_pos : 0 < volume.real (hull v w z apex) :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume reference_interior).ne'
    (hull_compact v w z apex).measure_ne_top

/-- This bridge applies even to coplanar or coincident inputs. -/
theorem tv_eq_volume_ratio (a b c d : Point) :
    tv a b c d = volume.real (hull a b c d) / volume.real (hull v w z apex) := by
  -- Clear the positive reference denominator and substitute both determinant formulas.
  rw [eq_div_iff unit_measure_pos.ne', measureReal_def, measureReal_def,
    hull_measure, hull_measure, reference_det, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (abs_nonneg _), tv]
  norm_num
  ring

end
end Synergetics
