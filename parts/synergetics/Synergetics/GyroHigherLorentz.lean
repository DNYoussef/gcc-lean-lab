import Synergetics.GyroHigherEinstein

/-!
# Relativistic composition and the hyperboloid model

The Lorentz factor of a composed velocity gives the hyperbolic distance
between the corresponding points. The explicit boost acts on a time
coordinate and an arbitrary real inner product space.
-/

set_option autoImplicit false
namespace Synergetics.GyroHigher
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inverseGamma_sq (x : Ball E) : (inverseGamma x)^2 = 1 - ⟪x.1,x.1⟫ :=
  Real.sq_sqrt (sub_nonneg.mpr x.2.le)

theorem gamma_opposite (x : Ball E) : gamma (opposite x) = gamma x := by
  simp only [gamma,inverseGamma,opposite,inner_neg_left,inner_neg_right,neg_neg]

theorem gamma_double_add (x y : Ball E) :
    gamma (scale 2 (add x y)) =
      ((1+⟪x.1,x.1⟫)*(1+⟪y.1,y.1⟫) + 4*⟪x.1,y.1⟫) /
      ((1-⟪x.1,x.1⟫)*(1-⟪y.1,y.1⟫)) := by
  rw [gamma_double,div_eq_div_iff (sub_pos.mpr (add x y).2).ne'
    (mul_pos (sub_pos.mpr x.2) (sub_pos.mpr y.2)).ne',add_sq]
  field_simp [(den_pos x y).ne']
  unfold den
  ring

private theorem gamma_einstein_double (x y : Ball E) :
    gamma (einstein (scale 2 x) (scale 2 y)) =
      gamma (scale 2 x) * gamma (scale 2 y) * (1+dot (scale 2 x) (scale 2 y)) := by
  have hx : 0 < 1 + ⟪x.1,x.1⟫ := add_pos_of_pos_of_nonneg zero_lt_one real_inner_self_nonneg
  have hy : 0 < 1 + ⟪y.1,y.1⟫ := add_pos_of_pos_of_nonneg zero_lt_one real_inner_self_nonneg
  rw [einstein_double,gamma_double_add,gamma_double,gamma_double,dot,
    double_val,double_val,real_inner_smul_left,real_inner_smul_right,
    div_mul_div_comm,div_mul_eq_mul_div]
  congr 1
  field_simp [hx.ne',hy.ne'] <;> ring

theorem gamma_einstein (x y : Ball E) :
    gamma (einstein x y) = gamma x * gamma y * (1+dot x y) := by
  have h := gamma_einstein_double (scale (1/2) x) (scale (1/2) y)
  rw [double_half,double_half] at h
  exact h

theorem cosh_length (x : Ball E) : Real.cosh (2 * length x) = gamma (scale 2 x) := by
  rw [Real.cosh_two_mul,gamma_double,eq_div_iff (sub_pos.mpr x.2).ne',
    real_inner_self_eq_norm_sq,← tanh_length x,Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos (length x)).ne']
  exact Real.cosh_sq_sub_sinh_sq _

/-- Poincaré distance in the original coordinates, without a translated argument. -/
theorem cosh_distance (x y : Ball E) :
    Real.cosh (distance x y) = 1 +
      2*‖x.1-y.1‖^2 / ((1-⟪x.1,x.1⟫)*(1-⟪y.1,y.1⟫)) := by
  rw [distance,cosh_length,gamma_double_add,← real_inner_self_eq_norm_sq,
    inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm x.1 y.1]
  simp only [opposite,inner_neg_left,inner_neg_right,neg_neg]
  have hfs0 := (sub_pos.mpr x.2).ne'
  have hfs1 := (sub_pos.mpr y.2).ne'
  field_simp <;> ring

/-- Time-positive, unit timelike vector associated to a velocity. -/
def fourVelocity (x : Ball E) : ℝ × E := (gamma x,gamma x • x.1)

def lorentz (p q : ℝ × E) : ℝ := p.1*q.1 - ⟪p.2,q.2⟫

theorem fourVelocity_time (x : Ball E) : 0 < (fourVelocity x).1 := gamma_pos x

theorem lorentz_velocity (x y : Ball E) :
    lorentz (fourVelocity x) (fourVelocity y) = gamma (einstein (opposite x) y) := by
  rw [gamma_einstein,gamma_opposite]
  simp only [lorentz,fourVelocity,real_inner_smul_left,real_inner_smul_right,dot,
    opposite,inner_neg_left]
  ring

theorem lorentz_self (x : Ball E) : lorentz (fourVelocity x) (fourVelocity x) = 1 := by
  rw [lorentz_velocity,opposite_einstein]
  simp [gamma,inverseGamma,origin]

theorem lorentz_distance (x y : Ball E) :
    lorentz (fourVelocity (scale 2 x)) (fourVelocity (scale 2 y)) = Real.cosh (distance x y) := by
  rw [lorentz_velocity,distance,cosh_length]
  have he : opposite (scale 2 x) = scale 2 (opposite x) := by
    rw [opposite_scale,← scale_neg_one,← scale_mul,mul_neg_one]
  rw [he,einstein_double]

abbrev Hyperboloid (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  {p : ℝ × E // 0 < p.1 ∧ lorentz p p = 1}

private theorem spatial_ratio (p : Hyperboloid E) :
    ⟪p.1.1⁻¹ • p.1.2,p.1.1⁻¹ • p.1.2⟫ = 1 - (p.1.1⁻¹)^2 := by
  have h : ⟪p.1.2,p.1.2⟫ = p.1.1^2 - 1 := by
    have d := p.2.2
    unfold lorentz at d
    linarith
  rw [real_inner_smul_left,real_inner_smul_right,h,← mul_assoc,← sq,mul_sub,
    ← mul_pow,inv_mul_cancel₀ p.2.1.ne',one_pow,mul_one]

def velocity (p : Hyperboloid E) : Ball E :=
  ⟨p.1.1⁻¹ • p.1.2,by
    rw [spatial_ratio]
    exact sub_lt_self _ (sq_pos_of_ne_zero (inv_ne_zero p.2.1.ne'))⟩

theorem gamma_velocity (p : Hyperboloid E) : gamma (velocity p) = p.1.1 := by
  rw [gamma,inverseGamma,velocity,spatial_ratio,sub_sub_cancel,
    Real.sqrt_sq (inv_pos.mpr p.2.1).le,one_div,inv_inv]

/-- The Einstein velocity ball is identified with the entire future
unit hyperboloid. -/
def hyperboloidEquiv : Ball E ≃ Hyperboloid E where
  toFun x := ⟨fourVelocity x,fourVelocity_time x,lorentz_self x⟩
  invFun := velocity
  left_inv x := by
    apply Subtype.ext
    exact inv_smul_smul₀ (gamma_pos x).ne' x.1
  right_inv p := by
    apply Subtype.ext
    change (gamma (velocity p),gamma (velocity p) • (velocity p).1) = p.1
    rw [gamma_velocity]
    exact Prod.ext rfl (smul_inv_smul₀ p.2.1.ne' p.1.2)

end
end Synergetics.GyroHigher
