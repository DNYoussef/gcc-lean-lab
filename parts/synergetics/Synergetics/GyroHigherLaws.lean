import Synergetics.GyroHigher

/-!
# Gyrogroup laws on the real unit ball

The product of the two translation denominators is independent of the
parenthesization once the third input has been rotated. This lets us
compare the two sides after taking arbitrary scalar projections.

In `gyrocommutative` the gyration acts on the entire reversed sum. In `gyroassociative`
it acts on the third summand. Reversing the change of parentheses swaps its first two
parameters. Compare these identities and `gyr_loop` with [Ungar2012]. Page numbers refer
to the author copy [Ungar2013], p. 5 and Definitions 2-3 on pp. 11-12.
No dimension bound is needed here.

Left translation has inverse translation by the opposite point.
For a fixed right summand, `coadd_cancel` instead undoes the sum by
coaddition with its opposite. This is the step in (46) and the law
in (48) on p. 13 of the same copy.

References
[Ungar2012] Abraham Albert Ungar.
Mobius Transformation and Einstein Velocity Addition in the Hyperbolic Geometry of Bolyai and
Lobachevsky.
Nonlinear Analysis, Springer, pp. 721-770, 2012. doi:10.1007/978-1-4614-3498-6_41
[Ungar2013] Abraham A. Ungar. Mobius Transformation and Einsten Velocity Addition in the
Hyperbolic Geometry of Bolyai and Lobachevsky, arxiv:1303.4785.
The title of this version follows the spelling in the arXiv record.
-/

set_option autoImplicit false
namespace Synergetics.GyroHigher
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Adding the origin on the left fixes the point. -/
theorem origin_add (x : Ball E) : add origin x = x := by
  apply Subtype.ext
  simp [add_val,den,origin]

/-- Adding the origin on the right fixes the point. -/
theorem add_origin (x : Ball E) : add x origin = x := by
  apply Subtype.ext
  simp [add_val,den,origin]

/-- The opposite of a point cancels it on the left. -/
theorem opposite_add (x : Ball E) : add (opposite x) x = origin := by
  apply Subtype.ext
  rw [add_val]
  change _ • ((_ : ℝ) • (-x.1) + _) = (0:E)
  -- The two vector coefficients coincide and their vectors are opposites.
  simp only [opposite,inner_neg_left,inner_neg_right,neg_neg,smul_neg]
  rw [show 1+2*(-⟪x.1,x.1⟫)+⟪x.1,x.1⟫ = 1-⟪x.1,x.1⟫ by ring,neg_add_cancel,smul_zero]

/-- A point and its opposite in this order also sum to the origin. -/
theorem add_opposite (x : Ball E) : add x (opposite x) = origin := by
  apply Subtype.ext
  simp only [add_val,opposite,inner_neg_left,inner_neg_right,neg_neg,smul_neg,origin]
  rw [show 1+2*(-⟪x.1,x.1⟫)+⟪x.1,x.1⟫ = 1-⟪x.1,x.1⟫ by ring,add_neg_cancel,smul_zero]

/-- Taking the opposite twice restores the point. -/
theorem opposite_opposite (x : Ball E) : opposite (opposite x) = x := by
  apply Subtype.ext
  exact neg_neg x.1

/-- Negate each input in place to negate a sum. -/
theorem opposite_sum (x y : Ball E) :
    opposite (add x y) = add (opposite x) (opposite y) := by
  apply Subtype.ext
  simp only [opposite,add_val,den,inner_neg_left,inner_neg_right,neg_neg,smul_neg,← neg_add]

/-- The inner product against a test vector sees the two correction terms of a gyration. -/
theorem gyr_proj (x y z : Ball E) (w : E) :
    ⟪w,(gyr x y z).1⟫ = ⟪w,z.1⟫ + (2 / den x y) *
      (((1+2*⟪x.1,y.1⟫)*⟪y.1,z.1⟫ - ⟪y.1,y.1⟫*⟪x.1,z.1⟫) * ⟪w,x.1⟫ -
       (⟪x.1,z.1⟫+⟪x.1,x.1⟫*⟪y.1,z.1⟫) * ⟪w,y.1⟫) := by
  simp only [gyr_val,turn,inner_add_right,inner_sub_right,real_inner_smul_right]

set_option maxHeartbeats 700000 in
/-- A gyration sends the reversed sum back to the original sum. -/
theorem gyrocommutative (x y : Ball E) : add x y = gyr x y (add y x) := by
  apply Subtype.ext
  apply ext_inner_left ℝ
  intro w
  -- Expand both projections with a common positive denominator.
  simp only [gyr_proj,add_inner,den_comm x y,real_inner_comm x.1 y.1]
  field_simp [(den_pos y x).ne']
  rw [den,real_inner_comm x.1 y.1]
  ring

/-- Moving the gyration across the inner product reverses the order of the sum. -/
theorem gyr_dot (x y z : Ball E) :
    ⟪(add x y).1,(gyr x y z).1⟫ = ⟪z.1,(add y x).1⟫ := by
  rw [gyrocommutative x y,gyr_inner,real_inner_comm]

/-- Expand the denominator in terms of three inner products. -/
private theorem den_val (x y : Ball E) : den x y =
    1 + 2*⟪x.1,y.1⟫ + ⟪x.1,x.1⟫*⟪y.1,y.1⟫ := rfl

/-- Reassociation with the matching gyration preserves the product of the two denominators. -/
private theorem den_factor (x y z : Ball E) :
    den x (add y z) * den y z = den (add x y) (gyr x y z) * den x y := by
  -- Replace the mixed term by the reversed sum and use norm preservation.
  rw [den_val x (add y z),den_val (add x y) (gyr x y z),gyr_dot,gyr_inner,add_sq,add_sq,
    add_inner,add_inner,den_comm y x,real_inner_comm x.1 y.1,
    real_inner_comm x.1 z.1,real_inner_comm y.1 z.1]
  field_simp [(den_pos x y).ne',(den_pos y z).ne']
  unfold den
  ring

/-- Multiplying a projected sum by its denominator leaves a linear combination of two projections. -/
private theorem scaled_proj (x y : Ball E) (w : E) :
    ⟪w,(add x y).1⟫ * den x y =
      (1+2*⟪x.1,y.1⟫+⟪y.1,y.1⟫) * ⟪w,x.1⟫ + (1-⟪x.1,x.1⟫) * ⟪w,y.1⟫ := by
  rw [add_inner,div_mul_cancel₀ _ (den_pos _ _).ne']

set_option maxHeartbeats 2200000 in
/-- Moving the parentheses to the left rotates the third point. -/
theorem gyroassociative (x y z : Ball E) :
    add x (add y z) = add (add x y) (gyr x y z) := by
  apply Subtype.ext
  apply ext_inner_left ℝ
  intro w
  -- Multiply by the two positive denominators and align them using their product identity.
  apply mul_right_cancel₀ (mul_ne_zero (den_pos x (add y z)).ne' (den_pos y z).ne')
  rw [← mul_assoc,den_factor,← mul_assoc,scaled_proj,scaled_proj,gyr_dot,gyr_inner,add_sq,add_sq]
  -- Express every remaining term in inner products of the four original vectors.
  simp only [add_inner,gyr_proj,den_comm y x,real_inner_comm x.1 y.1,
    real_inner_comm x.1 z.1,real_inner_comm y.1 z.1]
  field_simp [(den_pos x y).ne',(den_pos y z).ne']
  unfold den
  ring

set_option maxHeartbeats 2200000 in
/-- Replacing the first input by the sum leaves its gyration with the second unchanged. -/
theorem gyr_loop (x y : Ball E) : gyr (add x y) y = gyr x y := by
  funext z
  apply Subtype.ext
  apply ext_inner_left ℝ
  intro w
  -- Expand the two projections and cancel the unchanged vector term.
  rw [gyr_proj,gyr_proj]
  congr 1
  field_simp [(den_pos (add x y) y).ne',(den_pos x y).ne']
  -- Replace the inner products involving the sum before clearing the remaining fractions.
  rw [den_val (add x y) y,real_inner_comm y.1 (add x y).1,real_inner_comm z.1 (add x y).1,add_sq]
  simp only [add_inner,real_inner_comm x.1 y.1,real_inner_comm x.1 z.1,real_inner_comm y.1 z.1]
  field_simp [(den_pos x y).ne']
  unfold den
  ring

/-- Opposite inputs produce the identity gyration. -/
theorem gyr_opposite (x z : Ball E) : gyr (opposite x) x z = z := by
  rw [← gyr_loop,opposite_add]
  apply Subtype.ext
  simp [gyr_val,turn,origin]

/-- Adding the opposite on the left undoes left translation. -/
theorem left_cancel_add (x y : Ball E) : add (opposite x) (add x y) = y := by
  rw [gyroassociative,opposite_add,gyr_opposite,origin_add]

/-- Left translation undoes translation by the opposite point. -/
theorem add_left_cancel (x y : Ball E) : add x (add (opposite x) y) = y := by
  have h := left_cancel_add (opposite x) y
  rw [opposite_opposite] at h
  exact h

/-- Left addition as a bijection with an explicit inverse. -/
def translation (x : Ball E) : Ball E ≃ Ball E where
  toFun := add x
  invFun := add (opposite x)
  left_inv := left_cancel_add x
  right_inv := add_left_cancel x

/-- Equal sums with the same left input have equal right inputs. -/
theorem add_injective (x : Ball E) : Function.Injective (add x) :=
  (translation x).injective

/-- Moving parentheses to the right uses the gyration with inputs reversed. -/
theorem right_gyroassociative (x y z : Ball E) :
    add (add x y) z = add x (add y (gyr y x z)) := by
  rw [gyroassociative,gyr_inverse]

/-- Use the gyration of the first input with the opposite of the second to rotate the second summand. -/
def coadd (x y : Ball E) : Ball E := add x (gyr x (opposite y) y)

/-- Coadding the opposite right summand to a sum recovers the left summand. -/
theorem coadd_cancel (x y : Ball E) : coadd (add x y) (opposite y) = x := by
  rw [coadd,opposite_opposite,gyr_loop,← gyroassociative,add_opposite,add_origin]

/-- Equal sums with the same right input have equal left inputs. -/
theorem add_right_injective (y : Ball E) : Function.Injective (fun x => add x y) := by
  intro x z h
  -- Coadd the same opposite point on both sides to recover the left inputs.
  have e := congrArg (fun a => coadd a (opposite y)) h
  change coadd (add x y) (opposite y) = coadd (add z y) (opposite y) at e
  rw [coadd_cancel,coadd_cancel] at e
  exact e

/-- A common left translation rotates the difference by the gyration of the translator and the first
point. -/
theorem translate_difference (a x y : Ball E) :
    add (opposite (add a x)) (add a y) = gyr a x (add (opposite x) y) := by
  have h := gyroassociative a x (add (opposite x) y)
  rw [add_left_cancel] at h
  rw [h,left_cancel_add]

end
end Synergetics.GyroHigher
