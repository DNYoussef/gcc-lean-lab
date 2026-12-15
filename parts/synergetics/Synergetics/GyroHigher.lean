import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Möbius gyrogroup on every real inner product space

The compensated rotation is defined on the ambient vector space
before being restricted to the open unit ball. Its formula fixes
the orthogonal complement of the span of the two parameters.
There is no assumption of finite dimension or completeness.
-/

set_option autoImplicit false
namespace Synergetics.GyroHigher
open scoped RealInnerProductSpace
noncomputable section

abbrev Ball (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  {x : E // ⟪x,x⟫ < (1:ℝ)}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def origin : Ball E := ⟨0, by simp⟩

def opposite (x : Ball E) : Ball E := ⟨-x.1, by rw [inner_neg_left,inner_neg_right,neg_neg]; exact x.2⟩

theorem ball_norm (x : Ball E) : ‖x.1‖ < 1 := by
  have h := x.2
  rw [real_inner_self_eq_norm_sq] at h
  exact (sq_lt_one_iff₀ (norm_nonneg _)).mp h

def den (x y : Ball E) : ℝ := 1+2*⟪x.1,y.1⟫+⟪x.1,x.1⟫*⟪y.1,y.1⟫

theorem den_comm (x y : Ball E) : den x y = den y x := by
  rw [den,den,real_inner_comm x.1 y.1,mul_comm ⟪x.1,x.1⟫]

theorem norm_gap (x y : Ball E) :
    den x y - ⟪x.1+y.1,x.1+y.1⟫ = (1-⟪x.1,x.1⟫)*(1-⟪y.1,y.1⟫) := by
  rw [den,inner_add_left,inner_add_right,inner_add_right,real_inner_comm x.1 y.1]
  ring

theorem den_pos (x y : Ball E) : 0 < den x y := by
  have h := mul_pos (sub_pos.mpr x.2) (sub_pos.mpr y.2)
  rw [← norm_gap] at h
  exact lt_of_le_of_lt real_inner_self_nonneg (sub_pos.mp h)

def rawAdd (x y : Ball E) : E :=
  (den x y)⁻¹ • ((1+2*⟪x.1,y.1⟫+⟪y.1,y.1⟫) • x.1 + (1-⟪x.1,x.1⟫) • y.1)

theorem raw_sq (x y : Ball E) :
    ⟪rawAdd x y,rawAdd x y⟫ = (⟪x.1,x.1⟫+2*⟪x.1,y.1⟫+⟪y.1,y.1⟫) / den x y := by
  simp only [rawAdd,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
    real_inner_comm x.1 y.1]
  field_simp [(den_pos x y).ne']
  unfold den
  ring

theorem mobius_closed (x y : Ball E) : ⟪rawAdd x y,rawAdd x y⟫ < (1:ℝ) := by
  have h := mul_pos (sub_pos.mpr x.2) (sub_pos.mpr y.2)
  rw [raw_sq,div_lt_one (den_pos _ _),den]
  linarith

def add (x y : Ball E) : Ball E := ⟨rawAdd x y,mobius_closed x y⟩

theorem add_val (x y : Ball E) :
    (add x y).1 = (den x y)⁻¹ •
      ((1+2*⟪x.1,y.1⟫+⟪y.1,y.1⟫) • x.1 + (1-⟪x.1,x.1⟫) • y.1) := rfl

theorem add_sq (x y : Ball E) :
    ⟪(add x y).1,(add x y).1⟫ =
      (⟪x.1,x.1⟫+2*⟪x.1,y.1⟫+⟪y.1,y.1⟫) / den x y :=
  raw_sq x y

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

theorem turn_add (x y : Ball E) (u v : E) :
    turn x y (u+v) = turn x y u + turn x y v := by
  simp only [turn,inner_add_right,mul_add,add_sub_add_comm,add_smul,
    add_add_add_comm ⟪x.1,u⟫ ⟪x.1,v⟫,smul_add]
  abel

theorem turn_smul (x y : Ball E) (r : ℝ) (z : E) :
    turn x y (r • z) = r • turn x y z := by
  rw [turn,turn,real_inner_smul_right,real_inner_smul_right,
    mul_left_comm _ r, mul_left_comm ⟪y.1,y.1⟫ r,
    mul_left_comm ⟪x.1,x.1⟫ r,← mul_sub,← mul_add,
    mul_smul,mul_smul,← smul_sub,smul_comm _ r,smul_add]

theorem turn_adj (x y : Ball E) (z w : E) : ⟪turn y x z,w⟫ = ⟪z,turn x y w⟫ := by
  simp only [turn,den_comm x y,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm x.1 y.1,
    real_inner_comm x.1 z,real_inner_comm y.1 z]
  ring

set_option maxHeartbeats 1500000 in
theorem turn_inner (x y : Ball E) (z w : E) :
    ⟪turn x y z,turn x y w⟫ = ⟪z,w⟫ := by
  simp only [turn,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm x.1 y.1,
    real_inner_comm x.1 z,real_inner_comm y.1 z]
  field_simp [(den_pos x y).ne']
  unfold den
  ring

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
    have h := turn_inner x y z z
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h
    exact h

def gyr (x y z : Ball E) : Ball E := ⟨turn x y z.1,by rw [turn_inner]; exact z.2⟩

theorem gyr_val (x y z : Ball E) : (gyr x y z).1 = turn x y z.1 := rfl

theorem gyr_inner (x y u v : Ball E) :
    ⟪(gyr x y u).1,(gyr x y v).1⟫ = ⟪u.1,v.1⟫ := turn_inner x y u.1 v.1

theorem gyr_norm (x y z : Ball E) : ‖(gyr x y z).1‖ = ‖z.1‖ :=
  (rotation x y).norm_map z.1

theorem gyr_isometry (x y u v : Ball E) : ‖(gyr x y u).1 - (gyr x y v).1‖ = ‖u.1-v.1‖ := by
  have h := (rotation x y).norm_map (u.1-v.1)
  rw [map_sub] at h
  exact h

theorem gyr_inverse (x y z : Ball E) : gyr y x (gyr x y z) = z :=
  Subtype.ext (turn_inverse x y z.1)

def gyrEquiv (x y : Ball E) : Ball E ≃ Ball E where
  toFun := gyr x y
  invFun := gyr y x
  left_inv := gyr_inverse x y
  right_inv := gyr_inverse y x

theorem gyr_add (x y u v : Ball E) :
    gyr x y (add u v) = add (gyr x y u) (gyr x y v) := by
  apply Subtype.ext
  rw [gyr_val,add_val,add_val]
  simp only [den,gyr_val,turn_inner,turn_add,turn_smul]

theorem gyr_perpendicular (x y z : Ball E) (h : ⟪x.1,z.1⟫ = 0) (k : ⟪y.1,z.1⟫ = 0) :
    gyr x y z = z := by
  apply Subtype.ext
  simp [gyr_val,turn,h,k]

end
end Synergetics.GyroHigher
