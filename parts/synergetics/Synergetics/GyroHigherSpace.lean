import Synergetics.GyroHigherLaws
import Synergetics.GyroSpace

/-!
# Scalar multiplication and geodesics in the open real ball

All the scalar identities of the disk construction hold in any real
inner product space. The zero vector is treated separately, so the
definitions also work when the ambient space has dimension zero.

There need be no unit vector at all in the ambient space. That
is why `heading` takes a nonzero point and `scale` treats zero
separately. Equation (18) of [Ungar2008], p. 347, gives the same
scaling formula. No completeness or finite dimension is needed.

On a diameter, `scale_line` multiplies signed rapidity. The laws
for two scalars and `gyr_scale` agree with [Demirel2020], pp. 110-111,
(6), (P2)-(P4) and (P7), at radius one. The proof of `scale_distributes_on_line`
gives distribution over addition for two points on a common diameter.

References
[Ungar2008] Abraham A. Ungar.
Mobius gyrovector spaces in quantum information and computation.
Commentationes Mathematicae Universitatis Carolinae 49 (2), pp. 341-356, 2008.

[Demirel2020] Oguzhan Demirel.
A characteristic of gyroisometries in Mobius gyrovector spaces.
North-Western European Journal of Mathematics, online 1 March, 2020.
-/

set_option autoImplicit false
namespace Synergetics.GyroHigher
open scoped RealInnerProductSpace
open Synergetics.Gyro (rapid tanh_bounds tanh_positive tanh_sum tanh_rapid rapid_tanh)
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A unit vector specifying the positive direction along a diameter. -/
abbrev Heading (E : Type*) [NormedAddCommGroup E] := {u : E // ‖u‖ = 1}

/-- Choose the opposite orientation on the same diameter. -/
def invertHeading (u : Heading E) : Heading E := ⟨-u.1, by rw [norm_neg,u.2]⟩

/-- Multiply the heading by the hyperbolic tangent of signed rapidity to obtain a ball point. -/
def line (u : Heading E) (t : ℝ) : Ball E :=
  ⟨Real.tanh t • u.1,by
    rw [real_inner_self_eq_norm_sq,norm_smul,u.2,mul_one,Real.norm_eq_abs,sq_abs]
    exact (sq_lt_one_iff_abs_lt_one _).mpr (tanh_bounds t)⟩

/-- The radius is the absolute value of the hyperbolic tangent of the parameter. -/
theorem line_norm (u : Heading E) (t : ℝ) : ‖(line u t).1‖ = |Real.tanh t| := by
  rw [line,norm_smul,u.2,mul_one,Real.norm_eq_abs]

/-- Every such diameter passes through the origin at parameter zero. -/
theorem line_zero (u : Heading E) : line u 0 = origin := by
  apply Subtype.ext
  simp [line,origin]

/-- Changing the sign of the parameter gives the opposite point. -/
theorem line_neg (u : Heading E) (t : ℝ) : line u (-t) = opposite (line u t) := by
  apply Subtype.ext
  simp only [line,opposite,Real.tanh_neg,neg_smul]

/-- Reversing the orientation has the same effect as negating the parameter. -/
theorem line_reverse (u : Heading E) (t : ℝ) : line (invertHeading u) t = line u (-t) := by
  rw [line_neg]
  apply Subtype.ext
  simp only [line,invertHeading,opposite,smul_neg]

/-- Addition on an oriented diameter adds the signed rapidities. -/
theorem line_add (u : Heading E) (s t : ℝ) :
    line u (s+t) = add (line u s) (line u t) := by
  -- The product of the two signed radii has absolute value less than one.
  have h : 0 < 1+Real.tanh s*Real.tanh t := by
    have hn : |Real.tanh s * Real.tanh t| < 1 := by
      rw [abs_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) (tanh_bounds s) (tanh_bounds t).le
    linarith [abs_lt.mp hn]
  -- The vector addition denominator becomes a square on a common diameter.
  have hd : den (line u s) (line u t) = (1+Real.tanh s*Real.tanh t)^2 := by
    simp only [den,line,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq u.1,u.2]
    ring
  -- Collect the coefficients of the unit vector and use the hyperbolic tangent sum formula.
  apply Subtype.ext
  rw [add_val,hd]
  simp only [line,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq u.1,u.2,
    smul_smul,← add_smul,tanh_sum]
  congr 1
  field_simp [h.ne'] <;> ring

/-- The signed rapidity of a point on a fixed oriented diameter is unique. -/
theorem line_injective (u : Heading E) : Function.Injective (line u) := by
  intro s t eq
  have hn : u.1 ≠ 0 := norm_pos_iff.mp (by rw [u.2]; exact zero_lt_one)
  -- Cancel the nonzero unit vector before applying inverse hyperbolic tangent.
  have he : Real.tanh s = Real.tanh t :=
    smul_left_injective ℝ hn (congrArg Subtype.val eq)
  exact (rapid_tanh s).symm.trans ((congrArg rapid he).trans (rapid_tanh t))

/-- Normalize a nonzero ball point to get its radial unit vector. -/
def heading (x : Ball E) (h : x ≠ origin) : Heading E :=
  ⟨‖x.1‖⁻¹ • x.1, by
    have hx : x.1 ≠ 0 := fun eq => h (Subtype.ext eq)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

/-- The inverse hyperbolic tangent of the radius. -/
def length (x : Ball E) : ℝ := rapid ‖x.1‖

/-- Taking the hyperbolic tangent of radial rapidity recovers the radius. -/
theorem tanh_length (x : Ball E) : Real.tanh (length x) = ‖x.1‖ := by
  apply tanh_rapid
  rw [abs_of_nonneg (norm_nonneg _)]
  exact ball_norm x

/-- A nonzero point can be reconstructed from its heading and radial rapidity. -/
theorem line_length (x : Ball E) (h : x ≠ origin) : line (heading x h) (length x) = x := by
  apply Subtype.ext
  have hx : x.1 ≠ 0 := fun eq => h (Subtype.ext eq)
  simp only [line,tanh_length,heading,smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]

/-- Multiply signed rapidity along the given diameter. -/
def scale (r : ℝ) (x : Ball E) : Ball E := by
  classical
  exact if h : x = origin then origin else line (heading x h) (r * length x)

/-- Scaling always fixes the origin. -/
theorem scale_origin (r : ℝ) : scale r (origin : Ball E) = origin := by
  simp [scale]

/-- Scaling is radial with the stated coefficient, also valid at zero under Lean's division convention.
-/
theorem scale_val (r : ℝ) (x : Ball E) :
    (scale r x).1 = (Real.tanh (r*length x) / ‖x.1‖) • x.1 := by
  by_cases h : x = origin
  · subst x; rw [scale_origin]; simp [origin]
  simp only [scale,dif_neg h,line,heading,smul_smul,div_eq_mul_inv]

/-- For positive parameter the norm gives the signed radius directly. -/
private theorem scale_line_pos (r : ℝ) (u : Heading E) {t : ℝ} (ht : 0 < t) :
    scale r (line u t) = line u (r*t) := by
  have hn : ‖(line u t).1‖ = Real.tanh t := by
    rw [line_norm,abs_of_pos (tanh_positive ht)]
  apply Subtype.ext
  -- Recover the positive parameter before cancelling its nonzero radius.
  rw [scale_val,length,hn,rapid_tanh]
  simp only [line,smul_smul,div_mul_cancel₀ _ (tanh_positive ht).ne']

/-- Scaling an oriented diameter multiplies its signed parameter at every real argument. -/
theorem scale_line (r : ℝ) (u : Heading E) (t : ℝ) :
    scale r (line u t) = line u (r*t) := by
  rcases lt_trichotomy t 0 with h|rfl|h
  -- Turn a negative parameter positive by reversing the heading.
  · have e := scale_line_pos r (invertHeading u) (neg_pos.mpr h)
    rw [line_reverse,neg_neg,line_reverse,mul_neg,neg_neg] at e
    exact e
  · rw [mul_zero,line_zero,scale_origin]
  · exact scale_line_pos _ _ h

/-- A factor of one preserves every point. -/
theorem scale_one (x : Ball E) : scale 1 x = x := by
  by_cases h : x = origin
  · rw [h,scale_origin]
  rw [← line_length x h,scale_line,one_mul]

/-- A factor of zero gives the origin. -/
theorem scale_zero (x : Ball E) : scale 0 x = origin := by
  by_cases h : x = origin
  · rw [h,scale_origin]
  rw [← line_length x h,scale_line,zero_mul,line_zero]

/-- A factor of minus one gives the opposite point. -/
theorem scale_neg_one (x : Ball E) : scale (-1) x = opposite x := by
  by_cases h : x = origin
  · rw [h,scale_origin]
    apply Subtype.ext
    exact (neg_zero).symm
  -- Away from zero the sign change acts on the parameter of the point's own diameter.
  rw [← line_length x h,scale_line,neg_one_mul,line_neg]

/-- Multiples of a fixed point add by adding their scalar factors. -/
theorem scale_add (r s : ℝ) (x : Ball E) :
    scale (r+s) x = add (scale r x) (scale s x) := by
  by_cases h : x = origin
  · rw [h,scale_origin,scale_origin,scale_origin,origin_add]
  rw [← line_length x h,scale_line,scale_line,scale_line,add_mul,line_add]

/-- Scaling twice has the same effect as scaling by the product. -/
theorem scale_mul (r s : ℝ) (x : Ball E) : scale (r*s) x = scale r (scale s x) := by
  by_cases h : x = origin
  · rw [h,scale_origin,scale_origin,scale_origin]
  rw [← line_length x h,scale_line,scale_line,scale_line,mul_assoc]

/-- Scaling a sum of points on the same diameter scales both summands. -/
theorem scale_distributes_on_line (r s t : ℝ) (u : Heading E) :
    scale r (add (line u s) (line u t)) = add (scale r (line u s)) (scale r (line u t)) := by
  rw [← line_add,scale_line,mul_add,line_add,scale_line,scale_line]

/-- Every gyration commutes with real scaling. -/
theorem gyr_scale (a b : Ball E) (r : ℝ) (x : Ball E) :
    gyr a b (scale r x) = scale r (gyr a b x) := by
  apply Subtype.ext
  rw [scale_val,length,gyr_norm,gyr_val,scale_val,length,turn_smul,gyr_val]

/-- Two multiples of the same point generate the identity gyration. -/
theorem gyr_collinear (r s : ℝ) (x y : Ball E) : gyr (scale r x) (scale s x) y = y := by
  apply Subtype.ext
  -- Substitute the two radial coefficients into the explicit rotation.
  rw [gyr_val,turn,scale_val,scale_val]
  simp only [real_inner_smul_left,real_inner_smul_right,smul_smul]
  -- The two correction terms lie along the same vector and their coefficients sum to zero.
  rw [← sub_smul,show ∀ a b p q : ℝ,
      ((1+2*(b*(a*p)))*(b*q) - b*(b*p)*(a*q))*a -
      (a*q + a*(a*p)*(b*q))*b = 0 from fun a b p q => by ring,zero_smul,smul_zero,add_zero]

end
end Synergetics.GyroHigher
