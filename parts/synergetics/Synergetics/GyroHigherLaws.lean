import Synergetics.GyroHigher

/-!
# Gyrogroup laws on the real unit ball

The product of the two translation denominators is independent of the
parenthesization once the third input has been rotated. This lets us
compare the two sides after taking arbitrary scalar projections.
-/

set_option autoImplicit false
namespace Synergetics.GyroHigher
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem origin_add (x : Ball E) : add origin x = x := by
  apply Subtype.ext
  simp [add_val,den,origin]

theorem add_origin (x : Ball E) : add x origin = x := by
  apply Subtype.ext
  simp [add_val,den,origin]

theorem opposite_add (x : Ball E) : add (opposite x) x = origin := by
  apply Subtype.ext
  rw [add_val]
  change _ • ((_ : ℝ) • (-x.1) + _) = (0:E)
  simp only [opposite,inner_neg_left,inner_neg_right,neg_neg,smul_neg]
  rw [show 1+2*(-⟪x.1,x.1⟫)+⟪x.1,x.1⟫ = 1-⟪x.1,x.1⟫ by ring,neg_add_cancel,smul_zero]

theorem add_opposite (x : Ball E) : add x (opposite x) = origin := by
  apply Subtype.ext
  simp only [add_val,opposite,inner_neg_left,inner_neg_right,neg_neg,smul_neg,origin]
  rw [show 1+2*(-⟪x.1,x.1⟫)+⟪x.1,x.1⟫ = 1-⟪x.1,x.1⟫ by ring,add_neg_cancel,smul_zero]

theorem opposite_opposite (x : Ball E) : opposite (opposite x) = x := by
  apply Subtype.ext
  exact neg_neg x.1

theorem opposite_sum (x y : Ball E) :
    opposite (add x y) = add (opposite x) (opposite y) := by
  apply Subtype.ext
  simp only [opposite,add_val,den,inner_neg_left,inner_neg_right,neg_neg,smul_neg,← neg_add]

theorem gyr_proj (x y z : Ball E) (w : E) :
    ⟪w,(gyr x y z).1⟫ = ⟪w,z.1⟫ + (2 / den x y) *
      (((1+2*⟪x.1,y.1⟫)*⟪y.1,z.1⟫ - ⟪y.1,y.1⟫*⟪x.1,z.1⟫) * ⟪w,x.1⟫ -
       (⟪x.1,z.1⟫+⟪x.1,x.1⟫*⟪y.1,z.1⟫) * ⟪w,y.1⟫) := by
  simp only [gyr_val,turn,inner_add_right,inner_sub_right,real_inner_smul_right]

set_option maxHeartbeats 700000 in
theorem gyrocommutative (x y : Ball E) : add x y = gyr x y (add y x) := by
  apply Subtype.ext
  apply ext_inner_left ℝ
  intro w
  simp only [gyr_proj,add_inner,den_comm x y,real_inner_comm x.1 y.1]
  field_simp [(den_pos y x).ne']
  rw [den,real_inner_comm x.1 y.1]
  ring

theorem gyr_dot (x y z : Ball E) :
    ⟪(add x y).1,(gyr x y z).1⟫ = ⟪z.1,(add y x).1⟫ := by
  rw [gyrocommutative x y,gyr_inner,real_inner_comm]

private theorem den_val (x y : Ball E) : den x y =
    1 + 2*⟪x.1,y.1⟫ + ⟪x.1,x.1⟫*⟪y.1,y.1⟫ := rfl

private theorem den_factor (x y z : Ball E) :
    den x (add y z) * den y z = den (add x y) (gyr x y z) * den x y := by
  rw [den_val x (add y z),den_val (add x y) (gyr x y z),gyr_dot,gyr_inner,add_sq,add_sq,
    add_inner,add_inner,den_comm y x,real_inner_comm x.1 y.1,
    real_inner_comm x.1 z.1,real_inner_comm y.1 z.1]
  field_simp [(den_pos x y).ne',(den_pos y z).ne']
  unfold den
  ring

private theorem scaled_proj (x y : Ball E) (w : E) :
    ⟪w,(add x y).1⟫ * den x y =
      (1+2*⟪x.1,y.1⟫+⟪y.1,y.1⟫) * ⟪w,x.1⟫ + (1-⟪x.1,x.1⟫) * ⟪w,y.1⟫ := by
  rw [add_inner,div_mul_cancel₀ _ (den_pos _ _).ne']

set_option maxHeartbeats 2200000 in
theorem gyroassociative (x y z : Ball E) :
    add x (add y z) = add (add x y) (gyr x y z) := by
  apply Subtype.ext
  apply ext_inner_left ℝ
  intro w
  apply mul_right_cancel₀ (mul_ne_zero (den_pos x (add y z)).ne' (den_pos y z).ne')
  rw [← mul_assoc,den_factor,← mul_assoc,scaled_proj,scaled_proj,gyr_dot,gyr_inner,add_sq,add_sq]
  simp only [add_inner,gyr_proj,den_comm y x,real_inner_comm x.1 y.1,
    real_inner_comm x.1 z.1,real_inner_comm y.1 z.1]
  field_simp [(den_pos x y).ne',(den_pos y z).ne']
  unfold den
  ring

set_option maxHeartbeats 2200000 in
theorem gyr_loop (x y : Ball E) : gyr (add x y) y = gyr x y := by
  funext z
  apply Subtype.ext
  apply ext_inner_left ℝ
  intro w
  rw [gyr_proj,gyr_proj]
  congr 1
  field_simp [(den_pos (add x y) y).ne',(den_pos x y).ne']
  rw [den_val (add x y) y,real_inner_comm y.1 (add x y).1,real_inner_comm z.1 (add x y).1,add_sq]
  simp only [add_inner,real_inner_comm x.1 y.1,real_inner_comm x.1 z.1,real_inner_comm y.1 z.1]
  field_simp [(den_pos x y).ne']
  unfold den
  ring

theorem gyr_opposite (x z : Ball E) : gyr (opposite x) x z = z := by
  rw [← gyr_loop,opposite_add]
  apply Subtype.ext
  simp [gyr_val,turn,origin]

theorem left_cancel_add (x y : Ball E) : add (opposite x) (add x y) = y := by
  rw [gyroassociative,opposite_add,gyr_opposite,origin_add]

theorem add_left_cancel (x y : Ball E) : add x (add (opposite x) y) = y := by
  have h := left_cancel_add (opposite x) y
  rw [opposite_opposite] at h
  exact h

def translation (x : Ball E) : Ball E ≃ Ball E where
  toFun := add x
  invFun := add (opposite x)
  left_inv := left_cancel_add x
  right_inv := add_left_cancel x

theorem add_injective (x : Ball E) : Function.Injective (add x) :=
  (translation x).injective

theorem right_gyroassociative (x y z : Ball E) :
    add (add x y) z = add x (add y (gyr y x z)) := by
  rw [gyroassociative,gyr_inverse]

def coadd (x y : Ball E) : Ball E := add x (gyr x (opposite y) y)

theorem coadd_cancel (x y : Ball E) : coadd (add x y) (opposite y) = x := by
  rw [coadd,opposite_opposite,gyr_loop,← gyroassociative,add_opposite,add_origin]

theorem add_right_injective (y : Ball E) : Function.Injective (fun x => add x y) := by
  intro x z h
  have e := congrArg (fun a => coadd a (opposite y)) h
  change coadd (add x y) (opposite y) = coadd (add z y) (opposite y) at e
  rw [coadd_cancel,coadd_cancel] at e
  exact e

theorem translate_difference (a x y : Ball E) :
    add (opposite (add a x)) (add a y) = gyr a x (add (opposite x) y) := by
  have h := gyroassociative a x (add (opposite x) y)
  rw [add_left_cancel] at h
  rw [h,left_cancel_add]

end
end Synergetics.GyroHigher
