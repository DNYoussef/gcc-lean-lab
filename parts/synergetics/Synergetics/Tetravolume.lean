import Synergetics.Space
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp

/-!
# Tetravolume is a ratio of actual volumes

Claim ids (ledger/status.tsv): syn1_18-C12 and syn1_01-C3. In raw Cartesian coordinates a
nearest-neighbor edge has squared length 2. The reference tetrahedron has
determinant of absolute value 2. The standard simplex's measure cancels.
-/
namespace Synergetics
open MeasureTheory
open scoped Pointwise
noncomputable section

/-- Squared Euclidean distance in units of the nearest-neighbor spacing. -/
def edgeSq (a b : Point) : ℝ :=
  ((b 0 - a 0)^2 + (b 1 - a 1)^2 + (b 2 - a 2)^2) / 2

theorem reference_regular :
    edgeSq v w = 1 ∧ edgeSq v z = 1 ∧ edgeSq v apex = 1 ∧
    edgeSq w z = 1 ∧ edgeSq w apex = 1 ∧ edgeSq z apex = 1 := by
  norm_num [edgeSq, v, w, z, apex, Matrix.cons_val_two]

/-- Polynomial form, also used over the integers for lattice arithmetic. -/
def triple {R : Type*} [CommRing R] (a b c : Fin 3 → R) : R :=
  a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 +
    a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0

def orient {R : Type*} [CommRing R] (a b c d : Fin 3 → R) : R :=
  triple (b-a) (c-a) (d-a)

/-- Unsigned volume relative to the reference regular tetrahedron. -/
def tv (a b c d : Point) : ℝ := |orient a b c d| / 2

theorem tv_nonneg (a b c d : Point) : 0 ≤ tv a b c d :=
  div_nonneg (abs_nonneg _) (by norm_num)

theorem reference_det : orient v w z apex = 2 := by
  norm_num [orient, triple, v, w, z, apex, Matrix.cons_val_two]

theorem reference_tv : tv v w z apex = 1 := by
  norm_num [tv, reference_det]

theorem translate_tv (a b c d t : Point) :
    tv (t+a) (t+b) (t+c) (t+d) = tv a b c d := by
  simp [tv, orient]

theorem scale_tv (a b c d : Point) (r : ℝ) :
    tv (r • a) (r • b) (r • c) (r • d) = |r| ^ 3 * tv a b c d := by
  have h : orient (r • a) (r • b) (r • c) (r • d) = r ^ 3 * orient a b c d := by
    simp only [orient, triple, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [tv, h, abs_mul, abs_pow, tv]
  ring

theorem frequency_tv (a b c d : Point) (n : ℕ) :
    tv ((n : ℝ) • a) ((n : ℝ) • b) ((n : ℝ) • c) ((n : ℝ) • d) =
      (n : ℝ)^3 * tv a b c d := by
  rw [scale_tv, abs_of_nonneg (Nat.cast_nonneg n)]

/-- Swapping consecutive labels reverses orientation, preserving tetravolume. -/
theorem swap_first (a b c d : Point) : orient b a c d = -orient a b c d := by
  simp only [orient, triple, Pi.sub_apply]
  ring

theorem swap_middle (a b c d : Point) : orient a c b d = -orient a b c d := by
  simp only [orient, triple]
  ring

theorem swap_last (a b c d : Point) : orient a b d c = -orient a b c d := by
  simp only [orient, triple]
  ring

/-- Columns are the three outgoing edge vectors. -/
def edgeMatrix (a b c d : Point) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Matrix.of ![b-a, c-a, d-a]).transpose

theorem edgeMatrix_det (a b c d : Point) :
    (edgeMatrix a b c d).det = orient a b c d := by
  rw [edgeMatrix, Matrix.det_transpose, Matrix.det_fin_three]
  rfl

def coordinateSimplex : Set Point :=
  hull 0 (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)

theorem affine_image_hull (a b c d : Point) :
    hull a b c d = a +ᵥ ((edgeMatrix a b c d).toLin' '' coordinateSimplex) := by
  have h0 : (edgeMatrix a b c d).toLin' (Pi.single 0 1) = b-a :=
    by rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]; rfl
  have h1 : (edgeMatrix a b c d).toLin' (Pi.single 1 1) = c-a :=
    by rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]; rfl
  have h2 : (edgeMatrix a b c d).toLin' (Pi.single 2 1) = d-a :=
    by rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]; rfl
  rw [coordinateSimplex, hull, hull, LinearMap.image_convexHull, ← convexHull_vadd]
  simp only [Set.image_insert_eq, Set.image_singleton, map_zero, h0, h1, h2]
  change _ = convexHull ℝ ((fun p => a + p) '' ({0, b-a, c-a, d-a} : Set Point))
  simp only [Set.image_insert_eq, Set.image_singleton, add_zero, add_sub_cancel]

theorem hull_measure (a b c d : Point) :
    volume (hull a b c d) =
      ENNReal.ofReal |orient a b c d| * volume coordinateSimplex := by
  rw [affine_image_hull, measure_vadd, Measure.addHaar_image_linearMap,
    LinearMap.det_toLin', edgeMatrix_det]

theorem hull_compact (a b c d : Point) : IsCompact (hull a b c d) :=
  (Set.Finite.insert a (Set.Finite.insert b (Set.Finite.insert c
    (Set.finite_singleton d)))).isCompact_convexHull

theorem unit_measure_pos : 0 < volume.real (hull v w z apex) :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume reference_interior).ne'
    (hull_compact v w z apex).measure_ne_top

/-- This bridge applies even to coplanar or coincident inputs. -/
theorem tv_eq_volume_ratio (a b c d : Point) :
    tv a b c d = volume.real (hull a b c d) / volume.real (hull v w z apex) := by
  rw [eq_div_iff unit_measure_pos.ne', measureReal_def, measureReal_def,
    hull_measure, hull_measure, reference_det, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (abs_nonneg _), tv]
  norm_num
  ring

end
end Synergetics
