import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mobius addition on the open unit ball and its ambient isometries

The compensated rotation is defined on the ambient vector space
before being restricted to the open unit ball. Its formula fixes
the orthogonal complement of the span of the two parameters.
There is no assumption of finite dimension or completeness.

At radius one `rawAdd` is Definition 1 in [Ungar2012] (author copy,
pp. 5-6). The denominator exceeds the squared norm of the ordinary
sum by the product of two positive margins. This proves that division
is safe and, after computing the squared norm, that the result stays
in the open ball.

For `turn` compare [ShimizuEtAl2021], Appendix B.2, equation (14),
p. 13, at parameter one. Their ambient space is finite dimensional.
Here `turn_inner` expands both inner products directly. Swapping the
parameters gives the adjoint and hence the inverse. Together with
linearity this explains why `gyr_add` holds. The file constructs the operations and
isometries. The identity and inverse laws for `add`, gyroassociativity and the loop
property are outside these results.

References
[Ungar2012] Abraham Albert Ungar.
Mobius Transformation and Einstein Velocity Addition in the Hyperbolic Geometry of Bolyai and
Lobachevsky.
Nonlinear Analysis, Springer, pp. 721-770, 2012. doi:10.1007/978-1-4614-3498-6_41

[ShimizuEtAl2021] Ryohei Shimizu, Yusuke Mukuta and Tatsuya Harada.
Hyperbolic Neural Networks++.
ICLR, 2021. arxiv:2006.08210
-/

set_option autoImplicit false
namespace Synergetics.GyroHigher
open scoped RealInnerProductSpace
noncomputable section

/-- Require the squared norm to be strictly below one in the given real inner product space. -/
abbrev Ball (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  {x : E // ⟪x,x⟫ < (1:ℝ)}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The zero vector satisfies the strict bound. -/
def origin : Ball E := ⟨0, by simp⟩

/-- Central inversion preserves the squared norm, so it acts on the ball. -/
def opposite (x : Ball E) : Ball E := ⟨-x.1, by rw [inner_neg_left,inner_neg_right,neg_neg]; exact x.2⟩

/-- Nonnegativity of the norm turns the squared bound into a strict radius bound. -/
theorem ball_norm (x : Ball E) : ‖x.1‖ < 1 := by
  have h := x.2
  rw [real_inner_self_eq_norm_sq] at h
  exact (sq_lt_one_iff₀ (norm_nonneg _)).mp h

/-- The scalar denominator is shared by the ball sum and its correcting map. -/
def den (x y : Ball E) : ℝ := 1+2*⟪x.1,y.1⟫+⟪x.1,x.1⟫*⟪y.1,y.1⟫

/-- The denominator is symmetric because the real inner product is symmetric. -/
theorem den_comm (x y : Ball E) : den x y = den y x := by
  rw [den,den,real_inner_comm x.1 y.1,mul_comm ⟪x.1,x.1⟫]

/-- Subtracting the squared norm of the ordinary sum cancels the mixed products. -/
theorem norm_gap (x y : Ball E) :
    den x y - ⟪x.1+y.1,x.1+y.1⟫ = (1-⟪x.1,x.1⟫)*(1-⟪y.1,y.1⟫) := by
  rw [den,inner_add_left,inner_add_right,inner_add_right,real_inner_comm x.1 y.1]
  ring

/-- Add the positive product of margins to a nonnegative squared norm. -/
theorem den_pos (x y : Ball E) : 0 < den x y := by
  have h := mul_pos (sub_pos.mpr x.2) (sub_pos.mpr y.2)
  rw [← norm_gap] at h
  exact lt_of_le_of_lt real_inner_self_nonneg (sub_pos.mp h)

/-- Form the weighted sum in the ambient space before proving ball membership. -/
def rawAdd (x y : Ball E) : E :=
  (den x y)⁻¹ • ((1+2*⟪x.1,y.1⟫+⟪y.1,y.1⟫) • x.1 + (1-⟪x.1,x.1⟫) • y.1)

/-- The squared norm simplifies to the ordinary squared sum divided by one copy of the denominator. -/
theorem raw_sq (x y : Ball E) :
    ⟪rawAdd x y,rawAdd x y⟫ = (⟪x.1,x.1⟫+2*⟪x.1,y.1⟫+⟪y.1,y.1⟫) / den x y := by
  -- Bilinearity reduces the calculation to the three inner products between the two inputs.
  simp only [rawAdd,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
    real_inner_comm x.1 y.1]
  -- Clear the positive denominator. The squared numerator has one factor of that denominator.
  field_simp [(den_pos x y).ne']
  unfold den
  ring

/-- The product of the two positive margins makes the squared norm strictly less than one. -/
theorem mobius_closed (x y : Ball E) : ⟪rawAdd x y,rawAdd x y⟫ < (1:ℝ) := by
  have h := mul_pos (sub_pos.mpr x.2) (sub_pos.mpr y.2)
  rw [raw_sq,div_lt_one (den_pos _ _),den]
  linarith

/-- Package the ambient sum and its strict bound as a point of the ball. -/
def add (x y : Ball E) : Ball E := ⟨rawAdd x y,mobius_closed x y⟩

/-- Expose the vector formula for the ball sum when computing in the ambient space. -/
theorem add_val (x y : Ball E) :
    (add x y).1 = (den x y)⁻¹ •
      ((1+2*⟪x.1,y.1⟫+⟪y.1,y.1⟫) • x.1 + (1-⟪x.1,x.1⟫) • y.1) := rfl

/-- Forget the membership proof to use the squared-norm calculation on the sum. -/
theorem add_sq (x y : Ball E) :
    ⟪(add x y).1,(add x y).1⟫ =
      (⟪x.1,x.1⟫+2*⟪x.1,y.1⟫+⟪y.1,y.1⟫) / den x y :=
  raw_sq x y

/-- A fixed vector tests the sum by the same linear combination of its two inner products. -/
theorem add_inner (x y : Ball E) (w : E) :
    ⟪w,(add x y).1⟫ =
      ((1+2*⟪x.1,y.1⟫+⟪y.1,y.1⟫) * ⟪w,x.1⟫ + (1-⟪x.1,x.1⟫) * ⟪w,y.1⟫) / den x y := by
  rw [add_val,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,div_eq_inv_mul]

/-- The linear map on the ambient space inducing a gyration. -/
def turn (x y : Ball E) (z : E) : E :=
  z + (2 / den x y) •
    (((1+2*⟪x.1,y.1⟫)*⟪y.1,z⟫-⟪y.1,y.1⟫*⟪x.1,z⟫) • x.1 -
      (⟪x.1,z⟫+⟪x.1,x.1⟫*⟪y.1,z⟫) • y.1)

/-- For fixed parameters the correction is additive in the vector being turned. -/
theorem turn_add (x y : Ball E) (u v : E) :
    turn x y (u+v) = turn x y u + turn x y v := by
  -- Both correction coefficients are linear in the last vector, so each splits across the sum.
  simp only [turn,inner_add_right,mul_add,add_sub_add_comm,add_smul,
    add_add_add_comm ⟪x.1,u⟫ ⟪x.1,v⟫,smul_add]
  abel

/-- Scaling the last argument scales the correction and the original vector together. -/
theorem turn_smul (x y : Ball E) (r : ℝ) (z : E) :
    turn x y (r • z) = r • turn x y z := by
  -- Pull the scalar through each inner product and then out of both correction terms.
  rw [turn,turn,real_inner_smul_right,real_inner_smul_right,
    mul_left_comm _ r, mul_left_comm ⟪y.1,y.1⟫ r,
    mul_left_comm ⟪x.1,x.1⟫ r,← mul_sub,← mul_add,
    mul_smul,mul_smul,← smul_sub,smul_comm _ r,smul_add]

/-- Reversing the two parameters moves the turn to the other side of the inner product. -/
theorem turn_adj (x y : Ball E) (z w : E) : ⟪turn y x z,w⟫ = ⟪z,turn x y w⟫ := by
  -- Use symmetry of the common denominator and of the real inner product to match coefficients.
  simp only [turn,den_comm x y,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm x.1 y.1,
    real_inner_comm x.1 z,real_inner_comm y.1 z]
  ring

set_option maxHeartbeats 1500000 in
/-- Applying the same turn on both sides preserves the ambient inner product. -/
theorem turn_inner (x y : Ball E) (z w : E) :
    ⟪turn x y z,turn x y w⟫ = ⟪z,w⟫ := by
  -- Expand both correction vectors into their two parameter directions.
  simp only [turn,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm x.1 y.1,
    real_inner_comm x.1 z,real_inner_comm y.1 z]
  -- After clearing the positive denominator, the mixed terms cancel the product of the corrections.
  field_simp [(den_pos x y).ne']
  unfold den
  ring

/-- The reversed turn undoes the turn, as testing against any vector shows. -/
theorem turn_inverse (x y : Ball E) (z : E) : turn y x (turn x y z) = z := by
  apply ext_inner_right ℝ
  intro w
  rw [turn_adj,turn_inner]

/-- Gyration is an orthogonal operator even on ambient vectors
lying outside the ball. -/
def rotation (x y : Ball E) : E ≃ₗᵢ[ℝ] E where
  toFun := turn x y
  invFun := turn y x
  left_inv := turn_inverse x y
  right_inv := turn_inverse y x
  map_add' := turn_add x y
  map_smul' := turn_smul x y
  norm_map' := by
    intro z
    -- Equal squared norms imply equal norms because both norms are nonnegative.
    have h := turn_inner x y z z
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h
    exact h

/-- Restrict the ambient turn to the ball using preservation of the inner product. -/
def gyr (x y z : Ball E) : Ball E := ⟨turn x y z.1,by rw [turn_inner]; exact z.2⟩

/-- Forgetting the ball bound recovers the ambient turn. -/
theorem gyr_val (x y z : Ball E) : (gyr x y z).1 = turn x y z.1 := rfl

/-- The inner-product identity on the whole space also holds for ball points. -/
theorem gyr_inner (x y u v : Ball E) :
    ⟪(gyr x y u).1,(gyr x y v).1⟫ = ⟪u.1,v.1⟫ := turn_inner x y u.1 v.1

/-- Since the ambient operator is a linear isometry, the turn preserves radius. -/
theorem gyr_norm (x y z : Ball E) : ‖(gyr x y z).1‖ = ‖z.1‖ :=
  (rotation x y).norm_map z.1

/-- Apply norm preservation to the difference and use linearity to separate the two images. -/
theorem gyr_isometry (x y u v : Ball E) : ‖(gyr x y u).1 - (gyr x y v).1‖ = ‖u.1-v.1‖ := by
  have h := (rotation x y).norm_map (u.1-v.1)
  rw [map_sub] at h
  exact h

/-- Interchanging the two ball parameters gives the inverse, just as in the ambient space. -/
theorem gyr_inverse (x y z : Ball E) : gyr y x (gyr x y z) = z :=
  Subtype.ext (turn_inverse x y z.1)

/-- Record both inverse identities to obtain a bijection of the ball. -/
def gyrEquiv (x y : Ball E) : Ball E ≃ Ball E where
  toFun := gyr x y
  invFun := gyr y x
  left_inv := gyr_inverse x y
  right_inv := gyr_inverse y x

/-- A common turn preserves the scalar coefficients of the sum and acts linearly on its two terms. -/
theorem gyr_add (x y u v : Ball E) :
    gyr x y (add u v) = add (gyr x y u) (gyr x y v) := by
  apply Subtype.ext
  -- The weights and denominator use only inner products. Turning both inputs leaves these unchanged.
  rw [gyr_val,add_val,add_val]
  simp only [den,gyr_val,turn_inner,turn_add,turn_smul]

/-- A ball vector perpendicular to both parameters makes both correction coefficients zero. -/
theorem gyr_perpendicular (x y z : Ball E) (h : ⟪x.1,z.1⟫ = 0) (k : ⟪y.1,z.1⟫ = 0) :
    gyr x y z = z := by
  apply Subtype.ext
  simp [gyr_val,turn,h,k]

end
end Synergetics.GyroHigher
