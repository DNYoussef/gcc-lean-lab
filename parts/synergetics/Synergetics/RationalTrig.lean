import Synergetics.Tetravolume
import Mathlib.Tactic.LinearCombination

/-!
# Rational trigonometry in finite Cartesian coordinates

Quadrance and spread use only scalar arithmetic. The identities apply over
ordered fields including ℚ and ℝ, with no trigonometric functions or roots.
The Gram determinant of two side vectors provides a common numerator for
all three spreads. The conventions at zero denominators are Lean's. Every
theorem interpreting a ratio as a geometric angle requires nonzero arms.

For three distinct points over an ordered field, divide the spread
at each vertex by the opposite quadrance. The common value in
`spread_law` may be zero for collinear points. In `triple_spread` the cleared
ratio equation is multiplied by the square of the common ratio, since `quadrea`
is homogeneous of degree two. Nothing here cancels that ratio. Compare
[Wildberger2017], pp. 49-50, Theorems 1-5, and [Wildberger2010], pp. 9-10.

For `triple_spread_lines` the inputs instead are three directions
in two coordinates. Each must have nonzero quadrance. As in
[GohWildberger2009], Theorem 3, the determinant of their Gram
matrix vanishes. This proof works over a field without an order.

References
[Wildberger2017] N. J. Wildberger.
Rational Trigonometry in Higher Dimensions and a Diagonal Rule for 2-planes in Four-dimensional
space.
KoG 21, 47-54, 2017. doi:10.31896/k.21.2

[Wildberger2010] Norman J. Wildberger.
Greek Geometry, Rational Trigonometry, and the Snellius - Pothenot Surveying Problem.
Chamchuri Journal of Mathematics 2 (2), 1-14, 2010.

[GohWildberger2009] Shuxiang Goh and N. J. Wildberger.
Spread polynomials, rotations and the butterfly effect.
Preprint, 2009. arxiv:0911.1025
-/

set_option autoImplicit false
namespace Synergetics.RationalTrig

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- Squared Euclidean length in the supplied coordinate units. -/
def q (u : ι → K) : K := u ⬝ᵥ u

/-- The squared length of the displacement between two points. -/
def quadrance (a b : ι → K) : K := q (b-a)

/-- Determinant of the Gram matrix of the two directions. -/
def gram (u v : ι → K) : K := q u * q v - (u ⬝ᵥ v)^2

/-- Divide the Gram determinant by the product of the quadrances. In Euclidean space
with nonzero directions this is the squared sine of their angle. -/
def spread (u v : ι → K) : K := gram u v / (q u * q v)

/-- The first argument is the vertex. -/
def spreadAt (a b c : ι → K) : K := spread (b-a) (c-a)

/-- Symmetric Heron polynomial in the three quadrances. -/
def quadrea (x y z : K) : K := (x+y+z)^2 - 2*(x^2 + y^2 + z^2)

/-- Expand squared length of a difference using the dot product. -/
theorem q_sub (u v : ι → K) :
    q (u-v) = q u + q v - 2*(u ⬝ᵥ v) := by
  simp only [q, sub_dotProduct, dotProduct_sub, dotProduct_comm v u]
  ring

/-- A scalar factor contributes its square to quadrance. -/
theorem q_smul (t : K) (u : ι → K) :
    q (t • u) = t^2 * q u := by
  simp only [q, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Exchanging endpoints preserves quadrance. -/
theorem quadrance_comm (a b : ι → K) : quadrance a b = quadrance b a := by
  rw [quadrance, quadrance, q_sub, q_sub, dotProduct_comm a b, add_comm (q a)]

/-- Relate the opposite quadrance to the two side quadrances and their dot product. -/
theorem polarization (a b c : ι → K) :
    quadrance b c = quadrance a b + quadrance a c - 2*((b-a) ⬝ᵥ (c-a)) := by
  change q (c-b) = q (b-a) + q (c-a) - 2*((b-a) ⬝ᵥ (c-a))
  rw [← sub_sub_sub_cancel_right c b a, q_sub, dotProduct_comm (c-a), add_comm]

/-- Cycling the three inputs preserves the Heron polynomial. -/
theorem quadrea_cycle (x y z : K) : quadrea x y z = quadrea y z x := by
  unfold quadrea
  ring

/-- The Heron polynomial in the side quadrances is four times the two-vector Gram determinant. -/
theorem gram_identity (a b c : ι → K) :
    quadrea (quadrance b c) (quadrance c a) (quadrance a b) =
      4 * gram (b-a) (c-a) := by
  -- Use polarization to remove the side opposite the chosen vertex.
  rw [polarization a b c, quadrance_comm c a]
  unfold quadrance gram quadrea
  ring

/-- Exchanging the two directions preserves spread. -/
theorem spread_comm (u v : ι → K) : spread u v = spread v u := by
  unfold spread gram
  rw [dotProduct_comm u v, mul_comm (q u)]

/-- Rescaling either direction by a nonzero factor preserves spread. -/
theorem spread_smul {r t : K} (hr : r ≠ 0) (ht : t ≠ 0) (u v : ι → K) :
    spread (r • u) (t • v) = spread u v := by
  simp only [spread, gram, q_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  -- Both numerator and denominator acquire the same nonzero squared factor.
  rw [show r^2*q u*(t^2*q v) - (t*(r*(u ⬝ᵥ v)))^2 =
       (r*t)^2 * (q u*q v - (u ⬝ᵥ v)^2) by ring,
      show r^2*q u*(t^2*q v) = (r*t)^2*(q u*q v) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (mul_ne_zero hr ht))

/-- Homogeneous spread identity used in `cross_law` and `normalized_gram3`. -/
theorem spread_numerator {u v : ι → K} (hu : q u ≠ 0) (hv : q v ≠ 0) :
    spread u v * (q u * q v) = gram u v :=
  div_mul_cancel₀ _ (mul_ne_zero hu hv)

section Ordered
variable [LinearOrder K] [IsStrictOrderedRing K]

/-- A sum of coordinate squares is nonnegative in an ordered field. -/
theorem q_nonneg (u : ι → K) : 0 ≤ q u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

/-- Squared length vanishes exactly on the zero vector. -/
theorem q_zero (u : ι → K) : q u = 0 ↔ u = 0 := by
  constructor
  · intro h
    -- Nonnegativity forces each coordinate square to vanish separately.
    have e := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (u i))).mp h
    exact funext fun i => mul_self_eq_zero.mp (e i (Finset.mem_univ i))
  · rintro rfl
    exact zero_dotProduct _

/-- A nonzero direction has nonzero squared length over the ordered field. -/
theorem q_ne_zero {u : ι → K} (h : u ≠ 0) : q u ≠ 0 := mt (q_zero u).mp h

/-- Two points coincide exactly when their quadrance vanishes. -/
theorem quadrance_zero (a b : ι → K) : quadrance a b = 0 ↔ a = b := by
  rw [quadrance, q_zero, sub_eq_zero, eq_comm]

/-- Distinct points have positive quadrance. -/
theorem quadrance_pos {a b : ι → K} (h : a ≠ b) : 0 < quadrance a b :=
  lt_of_le_of_ne (q_nonneg (b-a)) (Ne.symm (mt (quadrance_zero a b).mp h))

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Eliminate the component along `u` without dividing by its quadrance. -/
theorem residual (u v : ι → K) :
    q (q u • v - (u ⬝ᵥ v) • u) = q u * gram u v := by
  rw [q_sub, q_smul, q_smul, smul_dotProduct, dotProduct_smul,
      dotProduct_comm v u, smul_eq_mul, smul_eq_mul, gram]
  ring

/-- The two-vector Gram determinant is nonnegative. -/
theorem gram_nonneg (u v : ι → K) : 0 ≤ gram u v := by
  by_cases h : u = 0
  · simp [h, gram, q]
  -- When the first vector is nonzero its positive squared length can be cancelled.
  have hp := lt_of_le_of_ne (q_nonneg u) (q_ne_zero h).symm
  apply nonneg_of_mul_nonneg_right _ hp
  rw [← residual]
  exact q_nonneg _

/-- Two nonzero directions have spread between zero and one inclusive. -/
theorem spread_bounds {u v : ι → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    0 ≤ spread u v ∧ spread u v ≤ 1 := by
  have h := mul_pos (lt_of_le_of_ne (q_nonneg u) (q_ne_zero hu).symm)
    (lt_of_le_of_ne (q_nonneg v) (q_ne_zero hv).symm)
  exact ⟨div_nonneg (gram_nonneg _ _) h.le,
    (div_le_one h).mpr (sub_le_self _ (sq_nonneg _))⟩

/-- For nonzero directions, spread one is equivalent to orthogonality. -/
theorem spread_one_iff {u v : ι → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    spread u v = 1 ↔ u ⬝ᵥ v = 0 := by
  rw [spread, div_eq_iff (mul_ne_zero (q_ne_zero hu) (q_ne_zero hv)),
    one_mul, gram, sub_eq_self, sq_eq_zero_iff]

/-- Three points are collinear exactly when the Gram determinant of the two displacements vanishes. -/
theorem gram_zero_iff (a b c : ι → K) :
    gram (b-a) (c-a) = 0 ↔ Collinear K ({a,b,c} : Set (ι → K)) := by
  rw [collinear_iff_of_mem (Set.mem_insert a {b,c})]
  constructor
  · intro h
    -- Coinciding points need no division. The remaining displacement supplies a line.
    by_cases he : b = a
    · subst b
      refine ⟨c-a, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, vadd_eq_add]
      rintro _ (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    have hn := q_ne_zero (sub_ne_zero.mpr he)
    -- The scaled residual vanishes, so the second displacement is a multiple of the first.
    have e := (q_zero _).mp ((residual _ _).trans (by rw [h, mul_zero]))
    have scaled := congrArg (fun x => (q (b-a))⁻¹ • x) (sub_eq_zero.mp e)
    simp only [inv_smul_smul₀ hn, smul_smul] at scaled
    refine ⟨b-a, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, vadd_eq_add]
    rintro _ (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨_, sub_eq_iff_eq_add.mp scaled⟩
  · rintro ⟨u, h⟩
    -- Conversely, write both displacements as multiples of one direction.
    obtain ⟨s, es⟩ := h b (by simp)
    obtain ⟨t, et⟩ := h c (by simp)
    rw [es, et, vadd_eq_add, vadd_eq_add, add_sub_cancel_right, add_sub_cancel_right]
    simp only [gram, q_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, q]
    ring

/-- Triple quad formula, including coincident points. -/
theorem triple_quad (a b c : ι → K) :
    (quadrance b c + quadrance c a + quadrance a b)^2 =
       2*((quadrance b c)^2 + (quadrance c a)^2 + (quadrance a b)^2) ↔
       Collinear K ({a,b,c} : Set (ι → K)) := by
  rw [← sub_eq_zero, ← gram_zero_iff]
  change quadrea _ _ _ = 0 ↔ _
  rw [gram_identity, mul_eq_zero, or_iff_right (by norm_num : (4:K) ≠ 0)]

/-- Pythagoras and its converse at the first vertex. -/
theorem pythagoras (a b c : ι → K) :
    quadrance b c = quadrance a b + quadrance a c ↔ (b-a) ⬝ᵥ (c-a) = 0 := by
  rw [polarization a b c, sub_eq_self, mul_eq_zero, or_iff_right (by norm_num : (2:K) ≠ 0)]

/-- Cross law, the squared form of the law of cosines. -/
theorem cross_law {a b c : ι → K} (hab : a ≠ b) (hac : a ≠ c) :
    (quadrance a b + quadrance a c - quadrance b c)^2 =
      4 * quadrance a b * quadrance a c * (1 - spreadAt a b c) := by
  have h := spread_numerator (q_ne_zero (sub_ne_zero.mpr hab.symm))
    (q_ne_zero (sub_ne_zero.mpr hac.symm))
  -- Substitute the dot product expression before clearing the spread denominator.
  rw [polarization a b c, sub_sub_cancel, quadrance, quadrance, spreadAt]
  unfold gram at h
  linear_combination 4 * h

/-- Common value of the three ratios in the spread law. -/
def spreadRatio (x y z : K) : K := quadrea x y z / (4*x*y*z)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The symmetric expression for the ratio is invariant under cyclic permutation. -/
theorem spreadRatio_cycle (x y z : K) : spreadRatio x y z = spreadRatio y z x := by
  rw [spreadRatio, spreadRatio, quadrea_cycle, show 4*x*y*z = 4*y*z*x by ring]

/-- For distinct vertices, write the spread divided by the opposite quadrance in symmetric form. -/
theorem spread_ratio {a b c : ι → K} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    spreadAt a b c / quadrance b c =
      spreadRatio (quadrance b c) (quadrance c a) (quadrance a b) := by
  have hx := (quadrance_pos hbc).ne'
  have hy := (quadrance_pos hca.symm).ne'
  have hz := (quadrance_pos hab).ne'
  -- Replace the symmetric numerator by the Gram determinant at this vertex.
  rw [spreadRatio, gram_identity, quadrance_comm c a]
  change gram (b-a) (c-a) / (quadrance a b * quadrance a c) / quadrance b c = _
  field_simp <;> ring

/-- Spread law, with no choice of orientation or square roots. -/
theorem spread_law {a b c : ι → K} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    spreadAt a b c / quadrance b c = spreadAt b c a / quadrance c a ∧
    spreadAt b c a / quadrance c a = spreadAt c a b / quadrance a b := by
  rw [spread_ratio hab hbc hca, spread_ratio hbc hca hab, spread_ratio hca hab hbc]
  exact ⟨spreadRatio_cycle _ _ _, spreadRatio_cycle _ _ _⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A common multiplier satisfying the cleared ratio equation gives the cubic spread term. -/
private theorem ratio_identity (x y z : K) (r : K)
    (h : r * (4*x*y*z) = quadrea x y z) :
    quadrea (r*x) (r*y) (r*z) = 4*(r*x)*(r*y)*(r*z) := by
  calc
    _ = r^2 * quadrea x y z := by unfold quadrea; ring
    _ = _ := by rw [← h]; ring

/-- Triple spread formula at the three vertices of a triangle. -/
theorem triple_spread {a b c : ι → K} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (spreadAt a b c + spreadAt b c a + spreadAt c a b)^2 =
      2 * (spreadAt a b c ^ 2 + spreadAt b c a ^ 2 + spreadAt c a b ^ 2) +
      4 * spreadAt a b c * spreadAt b c a * spreadAt c a b := by
  have hx := (quadrance_pos hbc).ne'
  have hy := (quadrance_pos hca).ne'
  have hz := (quadrance_pos hab).ne'
  -- Identify all three ratios before rewriting the spreads.
  obtain ⟨h₁, h₂⟩ := spread_law hab hbc hca
  have ha := spread_ratio hab hbc hca
  have hb := h₁.symm.trans ha
  have hc := h₂.symm.trans hb
  -- Only the side quadrances need to be nonzero here.
  rw [← sub_eq_iff_eq_add', (div_eq_iff hx).mp ha, (div_eq_iff hy).mp hb, (div_eq_iff hz).mp hc]
  exact ratio_identity _ _ _ _ (div_mul_cancel₀ _ (by positivity))

end Ordered

/-- The 3-by-3 Gram determinant, with the six off-diagonal terms paired. -/
def gram3 (u v w : ι → K) : K :=
  q u * q v * q w + 2 * (u ⬝ᵥ v) * (v ⬝ᵥ w) * (w ⬝ᵥ u) -
    q u * (v ⬝ᵥ w)^2 - q v * (w ⬝ᵥ u)^2 - q w * (u ⬝ᵥ v)^2

/-- Cycling the three directions leaves the determinant unchanged. -/
theorem gram3_cycle (u v w : ι → K) : gram3 u v w = gram3 v w u := by
  unfold gram3
  ring

/-- Any three vectors in two coordinates have zero Gram determinant. -/
theorem gram3_plane (u v w : Fin 2 → K) : gram3 u v w = 0 := by
  simp only [gram3, q, dotProduct, Fin.sum_univ_two]
  ring

/-- In Euclidean terms the scaled Gram determinant is one minus the sum of the three
squared cosines plus twice the signed product of the three cosines. -/
theorem normalized_gram3 {u v w : ι → K} (hu : q u ≠ 0) (hv : q v ≠ 0) (hw : q w ≠ 0) :
    gram3 u v w / (q u*q v*q w) =
      spread u v + spread v w + spread w u - 2 +
      2 * ((u ⬝ᵥ v) * (v ⬝ᵥ w) * (w ⬝ᵥ u) / (q u*q v*q w)) := by
  have hn := mul_ne_zero (mul_ne_zero hu hv) hw
  have h₁ := spread_numerator hu hv
  have h₂ := spread_numerator hv hw
  have h₃ := spread_numerator hw hu
  -- Clear the three quadrance factors together.
  rw [div_eq_iff hn, add_mul, mul_assoc 2, div_mul_cancel₀ _ hn]
  unfold gram at h₁ h₂ h₃
  unfold gram3
  linear_combination -q w * h₁ - q u * h₂ - q v * h₃

/-- The square of the normalized triple product equals the product of the three spread complements. -/
theorem cosine_product {u v w : ι → K} (hu : q u ≠ 0) (hv : q v ≠ 0) (hw : q w ≠ 0) :
    ((u ⬝ᵥ v) * (v ⬝ᵥ w) * (w ⬝ᵥ u) / (q u*q v*q w))^2 =
      (1-spread u v)*(1-spread v w)*(1-spread w u) := by
  unfold spread gram
  field_simp <;> ring

/-- The three planar directions may be chosen independently with nonzero quadrance.
They need not be sides of a nondegenerate triangle. -/
theorem triple_spread_lines {u v w : Fin 2 → K} (hu : q u ≠ 0) (hv : q v ≠ 0)
    (hw : q w ≠ 0) :
    (spread u v + spread v w + spread w u)^2 =
      2 * (spread u v ^ 2 + spread v w ^ 2 + spread w u ^ 2) +
      4 * spread u v * spread v w * spread w u := by
  have h := normalized_gram3 hu hv hw
  have hc := cosine_product hu hv hw
  -- Use the planar determinant to isolate the normalized product.
  rw [gram3_plane, zero_div, eq_comm, add_eq_zero_iff_eq_neg] at h
  have eq := congrArg (· ^ 2) h
  dsimp only at eq
  -- Squaring replaces the product by its three spread complements.
  rw [neg_sq, mul_pow, hc] at eq
  linear_combination -eq

/-- A rational 3-4-5 triangle. Its spreads, opposite the sides of lengths
3, 4 and 5 respectively, are 9/25, 16/25 and 1. -/
theorem rational_345 :
    let a : Fin 2 → ℚ := ![0,0]
    let b : Fin 2 → ℚ := ![3,0]
    let c : Fin 2 → ℚ := ![0,4]
    spreadAt c a b = 9/25 ∧ spreadAt b c a = 16/25 ∧ spreadAt a b c = 1 := by
  norm_num [spreadAt, spread, gram, q, dotProduct, Fin.sum_univ_two]

end Synergetics.RationalTrig

