import Synergetics.RationalTrig

/-!
# Rational geometry of directions and tetrahedra

Projective quadrance is the spread between two directions. On a unit sphere
it is the squared sine of the central angle. At a vertex of a spherical
triangle, use the spread between the two great-circle tangents. These
numbers do not distinguish supplementary angles. All identities use field
operations on arbitrary nonzero representatives.

The six-edge formula below uses the project's FCC units. Its inputs are
the three quadrances from a vertex followed by the corresponding three
opposite quadrances. The output is the squared ratio of actual volumes.
-/
set_option autoImplicit false
namespace Synergetics.RationalTrig

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

theorem gram_comm (a b : ι → K) : gram a b = gram b a := by
  unfold gram
  rw [dotProduct_comm, mul_comm (q a)]

/-- On the unit sphere this is the projection of `b` into the tangent
plane at `a`. The scaling also permits arbitrary homogeneous coordinates. -/
def tangent (a b : ι → K) : ι → K := q a • b - (a ⬝ᵥ b) • a

theorem tangent_perp (a b : ι → K) : a ⬝ᵥ tangent a b = 0 := by
  simp only [tangent, dotProduct_sub, dotProduct_smul, smul_eq_mul, q]
  ring

theorem tangent_dot (a b c : ι → K) :
    tangent a b ⬝ᵥ tangent a c = q a * (q a * (b ⬝ᵥ c) - (a ⬝ᵥ b)*(a ⬝ᵥ c)) := by
  simp only [tangent, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm b a, q]
  ring

theorem tangent_q (a b : ι → K) : q (tangent a b) = q a * gram a b :=
  residual a b

theorem tangent_gram (a b c : ι → K) :
    gram (tangent a b) (tangent a c) = q a ^ 3 * gram3 a b c := by
  rw [gram, tangent_dot, tangent_q, tangent_q, gram3, gram, gram, dotProduct_comm c a]
  ring

/-- The angle is at the first argument. -/
def sphericalSpread (a b c : ι → K) : K := spread (tangent a b) (tangent a c)

theorem tangent_smul (x y : K) (a b : ι → K) :
    tangent (x • a) (y • b) = (x^2*y) • tangent a b := by
  funext i
  simp only [tangent, q_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Pi.sub_apply, Pi.smul_apply]
  ring

/-- Changing any representative, even by a negative scalar, is harmless. -/
theorem sphericalSpread_smul {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (a b c : ι → K) :
    sphericalSpread (x • a) (y • b) (z • c) = sphericalSpread a b c := by
  rw [sphericalSpread, sphericalSpread, tangent_smul, tangent_smul,
    spread_smul (mul_ne_zero (pow_ne_zero 2 hx) hy) (mul_ne_zero (pow_ne_zero 2 hx) hz)]

theorem spherical_numerator {a b c : ι → K} (ha : q a ≠ 0) (hab : gram a b ≠ 0)
    (hac : gram a c ≠ 0) :
    sphericalSpread a b c = q a * gram3 a b c / (gram a b * gram a c) := by
  rw [sphericalSpread, spread, tangent_gram, tangent_q, tangent_q]
  field_simp <;> ring

theorem spherical_volume {a b c : ι → K} (ha : q a ≠ 0) (hb : q b ≠ 0) (hc : q c ≠ 0)
    (hab : gram a b ≠ 0) (hac : gram a c ≠ 0) :
    sphericalSpread a b c * spread a b * spread a c =
      gram3 a b c / (q a * q b * q c) := by
  rw [spherical_numerator ha hab hac, spread, spread]
  field_simp <;> ring

/-- Projective spread law. Cyclic permutation gives the third ratio. -/
theorem spherical_spread_law {a b c : ι → K} (ha : q a ≠ 0) (hb : q b ≠ 0) (hc : q c ≠ 0)
    (hab : gram a b ≠ 0) (hbc : gram b c ≠ 0) (hca : gram c a ≠ 0) :
    sphericalSpread a b c / spread b c = sphericalSpread b c a / spread c a := by
  have hac : gram a c ≠ 0 := by rwa [gram_comm]
  have hba : gram b a ≠ 0 := by rwa [gram_comm]
  have h₁ : spread b c ≠ 0 := div_ne_zero hbc (mul_ne_zero hb hc)
  have h₂ : spread c a ≠ 0 := div_ne_zero hca (mul_ne_zero hc ha)
  rw [div_eq_div_iff h₁ h₂, spherical_numerator ha hab hac, spherical_numerator hb hbc hba,
    ← gram3_cycle a b c, spread, spread, gram_comm b a, gram_comm a c]
  field_simp <;> ring

/-- Projective cross law. Opposite points have the same projective coordinates. -/
theorem spherical_cross_law {a b c : ι → K} (ha : q a ≠ 0) (hb : q b ≠ 0) (hc : q c ≠ 0)
    (hab : gram a b ≠ 0) (hac : gram a c ≠ 0) :
    (sphericalSpread a b c * spread a b * spread a c -
        spread a b - spread b c - spread c a + 2)^2 =
      4 * (1-spread a b)*(1-spread b c)*(1-spread c a) := by
  rw [spherical_volume ha hb hc hab hac, normalized_gram3 ha hb hc]
  linear_combination 4 * cosine_product ha hb hc

/-- Perpendicular tangents give the usual spherical right-triangle cosine
identity when the three vectors are unit representatives. -/
theorem spherical_right_iff {a b c : ι → K} (ha : q a ≠ 0) :
    tangent a b ⬝ᵥ tangent a c = 0 ↔ q a * (b ⬝ᵥ c) = (a ⬝ᵥ b)*(a ⬝ᵥ c) := by
  rw [tangent_dot, mul_eq_zero, or_iff_right ha, sub_eq_zero]

/-- Spherical Pythagoras in projective quadrances. -/
theorem spherical_pythagoras {a b c : ι → K} (ha : q a ≠ 0) (hb : q b ≠ 0) (hc : q c ≠ 0)
    (h : tangent a b ⬝ᵥ tangent a c = 0) :
    spread b c = spread a b + spread a c - spread a b * spread a c := by
  have he := (spherical_right_iff ha).mp h
  rw [mul_comm (q a), ← eq_div_iff ha] at he
  unfold spread gram
  rw [he]
  field_simp <;> ring

/-- Squared sine rule for a right triangle, correcting syn1_14-C40.
Here the right angle is at `a`, so `bc` is the hypotenuse. -/
theorem napier {a b c : ι → K} (ha : q a ≠ 0) (hb : q b ≠ 0) (hc : q c ≠ 0)
    (hab : gram a b ≠ 0) (hbc : gram b c ≠ 0) (hca : gram c a ≠ 0)
    (h : tangent a b ⬝ᵥ tangent a c = 0) :
    spread c a = spread b c * sphericalSpread b c a := by
  have hs : sphericalSpread a b c = 1 := by
    have hac : gram a c ≠ 0 := by rwa [gram_comm]
    have hn : q (tangent a b) * q (tangent a c) ≠ 0 := by
      rw [tangent_q, tangent_q]
      exact mul_ne_zero (mul_ne_zero ha hab) (mul_ne_zero ha hac)
    rw [sphericalSpread, spread, gram, h, zero_pow (by decide : 2 ≠ 0),
        sub_zero, div_self hn]
  have h' := spherical_spread_law ha hb hc hab hbc hca
  have h₁ : spread b c ≠ 0 := div_ne_zero hbc (mul_ne_zero hb hc)
  have h₂ : spread c a ≠ 0 := div_ne_zero hca (mul_ne_zero hc ha)
  rwa [hs, div_eq_div_iff h₁ h₂, one_mul, mul_comm (sphericalSpread b c a)] at h'

/-- The determinant of the Gram matrix of three edge vectors is the
square of the scalar triple product. -/
theorem gram3_triple (u v w : Fin 3 → K) : gram3 u v w = triple u v w ^ 2 := by
  let M : Matrix (Fin 3) (Fin 3) K := Matrix.of ![u, v, w]
  have hM : M.det = triple u v w := by rw [Matrix.det_fin_three]; rfl
  calc
    gram3 u v w = (M * M.transpose).det := by
      rw [Matrix.det_fin_three]
      change gram3 u v w =
        q u * q v * q w - q u * (v ⬝ᵥ w) * (w ⬝ᵥ v) -
        (u ⬝ᵥ v) * (v ⬝ᵥ u) * q w + (u ⬝ᵥ v) * (v ⬝ᵥ w) * (w ⬝ᵥ u) +
        (u ⬝ᵥ w) * (v ⬝ᵥ u) * (w ⬝ᵥ v) - (u ⬝ᵥ w) * q v * (w ⬝ᵥ u)
      rw [gram3, dotProduct_comm w v, dotProduct_comm v u, dotProduct_comm u w]
      ring
    _ = _ := by rw [Matrix.det_mul, Matrix.det_transpose, hM, sq]

/-- In the project's units, denominators in this polynomial have all
been cleared. The arguments are AB, AC, AD, CD, DB, BC squared. -/
def tetraDelta (x y z x' y' z' : K) : K :=
  8*x*y*z + 2*(x+y-z')*(y+z-x')*(z+x-y') -
  2*x*(y+z-x')^2 - 2*y*(z+x-y')^2 - 2*z*(x+y-z')^2

theorem quadrance_edge (a b : Point) : quadrance a b = 2 * edgeSq a b := by
  simp only [quadrance, q, dotProduct, Fin.sum_univ_three, Pi.sub_apply, edgeSq]
  ring

theorem edge_dot (a b c : Point) : (b-a) ⬝ᵥ (c-a) = edgeSq a b + edgeSq a c - edgeSq b c := by
  have h := polarization a b c
  simp only [quadrance_edge] at h
  linarith

/-- Recover the squared normalized volume from the six squared edge
lengths, including the coplanar and coincident cases. -/
theorem six_edges (a b c d : Point) :
    tetraDelta (edgeSq a b) (edgeSq a c) (edgeSq a d)
      (edgeSq c d) (edgeSq d b) (edgeSq b c) = 4 * tv a b c d ^ 2 := by
  have h := gram3_triple (b-a) (c-a) (d-a)
  rw [gram3, edge_dot, edge_dot, edge_dot, ← quadrance, ← quadrance, ← quadrance,
    quadrance_edge, quadrance_edge, quadrance_edge] at h
  rw [tv, orient, div_pow, sq_abs, ← h, tetraDelta]
  ring

/-- Connect the purely arithmetic formula to the actual measure ratio. -/
theorem six_edges_measure (a b c d : Point) :
    tetraDelta (edgeSq a b) (edgeSq a c) (edgeSq a d)
      (edgeSq c d) (edgeSq d b) (edgeSq b c) =
      4 * (MeasureTheory.volume.real (hull a b c d) /
          MeasureTheory.volume.real (hull v w z apex))^2 := by
  rw [six_edges, tv_eq_volume_ratio]

/-- A negative value certifies an unrealizable specification. -/
theorem tetraDelta_nonneg (a b c d : Point) :
    0 ≤ tetraDelta (edgeSq a b) (edgeSq a c) (edgeSq a d)
      (edgeSq c d) (edgeSq d b) (edgeSq b c) := by
  rw [six_edges]
  positivity

/-- The two reference face angles meet at a dihedral whose squared
sine is 8/9. No angles, radicals or inverse trigonometric functions
are needed to derive either spread. -/
theorem reference_spreads :
    spreadAt v w z = 3/4 ∧ sphericalSpread (w-v) (z-v) (apex-v) = 8/9 := by
  norm_num [spreadAt, sphericalSpread, tangent, spread, gram, q, dotProduct,
    Fin.sum_univ_three, v, w, z, apex, Matrix.cons_val_two]

end Synergetics.RationalTrig

