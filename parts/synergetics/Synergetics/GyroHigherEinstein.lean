import Synergetics.GyroHigherMetric
import Mathlib.Data.Real.Sqrt

/-!
# The Einstein velocity model of the real unit ball

The speed limit is normalized to one. Doubling Möbius rapidity
intertwines the two additions. Projection onto an arbitrary vector
yields the explicit Einstein formula for every real inner product space.
-/

set_option autoImplicit false
namespace Synergetics.GyroHigher
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def dot (x y : Ball E) : ℝ := ⟪x.1,y.1⟫

theorem dot_bound (x y : Ball E) : |dot x y| < 1 := by
  apply lt_of_le_of_lt (abs_real_inner_le_norm x.1 y.1)
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (ball_norm x) (ball_norm y).le

theorem dot_den_pos (x y : Ball E) : 0 < 1 + dot x y := by
  linarith [(abs_lt.mp (dot_bound x y)).1]

def inverseGamma (x : Ball E) : ℝ := Real.sqrt (1-⟪x.1,x.1⟫)

def gamma (x : Ball E) : ℝ := 1 / inverseGamma x

theorem inverseGamma_pos (x : Ball E) : 0 < inverseGamma x :=
  Real.sqrt_pos.mpr (sub_pos.mpr x.2)

theorem gamma_pos (x : Ball E) : 0 < gamma x :=
  div_pos zero_lt_one (inverseGamma_pos x)

theorem double_half (x : Ball E) : scale 2 (scale (1/2) x) = x := by
  rw [← scale_mul,show (2:ℝ)*(1/2)=1 by norm_num,scale_one]

theorem half_double (x : Ball E) : scale (1/2) (scale 2 x) = x := by
  rw [← scale_mul,show (1/2:ℝ)*2=1 by norm_num,scale_one]

def doubling : Ball E ≃ Ball E where
  toFun := scale 2
  invFun := scale (1/2)
  left_inv := half_double
  right_inv := double_half

private theorem plus_norm_pos (x : Ball E) : 0 < 1 + ⟪x.1,x.1⟫ :=
  add_pos_of_pos_of_nonneg zero_lt_one real_inner_self_nonneg

theorem double_val (x : Ball E) :
    (scale 2 x).1 = (2/(1+⟪x.1,x.1⟫)) • x.1 := by
  rw [show (2:ℝ) = 1+1 by norm_num,scale_add,scale_one,add_val,← add_smul,smul_smul]
  congr 1
  have hfs0 := (den_pos x x).ne'
  have hfs1 := (plus_norm_pos x).ne'
  field_simp
  unfold den
  ring

theorem inverseGamma_double (x : Ball E) :
    inverseGamma (scale 2 x) = (1-⟪x.1,x.1⟫)/(1+⟪x.1,x.1⟫) := by
  apply (Real.sqrt_eq_iff_eq_sq (sub_nonneg.mpr (scale 2 x).2.le)
    (div_nonneg (sub_nonneg.mpr x.2.le) (plus_norm_pos x).le)).mpr
  rw [double_val,real_inner_smul_left,real_inner_smul_right]
  have hfs0 := (plus_norm_pos x).ne'
  field_simp <;> ring

theorem gamma_double (x : Ball E) :
    gamma (scale 2 x) = (1+⟪x.1,x.1⟫)/(1-⟪x.1,x.1⟫) := by
  rw [gamma,inverseGamma_double,one_div,inv_div]

theorem gamma_fraction (x : Ball E) :
    gamma x / (1+gamma x) = 1 / (1+inverseGamma x) := by
  unfold gamma
  have hfs0 := (inverseGamma_pos x).ne'
  field_simp
  rw [add_comm (inverseGamma x)]

/-- The velocity law transported from the Möbius model. -/
def einstein (x y : Ball E) : Ball E :=
  scale 2 (add (scale (1/2) x) (scale (1/2) y))

theorem einstein_double (x y : Ball E) :
    einstein (scale 2 x) (scale 2 y) = scale 2 (add x y) := by
  rw [einstein,half_double,half_double]

theorem half_einstein (x y : Ball E) :
    scale (1/2) (einstein x y) = add (scale (1/2) x) (scale (1/2) y) :=
  half_double _

private theorem double_dot (x y : Ball E) :
    dot (scale 2 x) (scale 2 y) =
      4 * ⟪x.1,y.1⟫ / ((1+⟪x.1,x.1⟫)*(1+⟪y.1,y.1⟫)) := by
  rw [dot,double_val,double_val,real_inner_smul_left,real_inner_smul_right]
  have hfs0 := (plus_norm_pos x).ne'
  have hfs1 := (plus_norm_pos y).ne'
  field_simp <;> ring

private theorem double_coef (x y : Ball E) :
    dot (scale 2 x) (scale 2 y) / (1+inverseGamma (scale 2 x)) =
      2*⟪x.1,y.1⟫ / (1+⟪y.1,y.1⟫) := by
  have hh : 1+inverseGamma (scale 2 x) = 2/(1+⟪x.1,x.1⟫) := by
    rw [inverseGamma_double]
    have hfs0 := (plus_norm_pos x).ne'
    field_simp <;> ring
  rw [hh,double_dot]
  have hfs0 := (plus_norm_pos x).ne'
  have hfs1 := (plus_norm_pos y).ne'
  field_simp <;> ring

private theorem projection (X Y T u v : ℝ) (hb : 1+Y ≠ 0) :
    2 / (1+X) * u + (1-X) / (1+X) * (2 / (1+Y) * v) +
      2*T / (1+Y) * (2 / (1+X) * u) =
    2 * ((1+2*T+Y)*u + (1-X)*v) / ((1+X)*(1+Y)) := by
  rw [div_mul_eq_mul_div 2 (1+X) u,div_mul_eq_mul_div 2 (1+Y) v,div_mul_div_comm,
    div_mul_div_comm,mul_comm (1+Y) (1+X),← mul_div_mul_right (2*u) (1+X) hb,
    div_add_div_same,div_add_div_same]
  congr 1
  ring

private theorem double_formula (x y : Ball E) :
    (scale 2 (add x y)).1 =
      (1+dot (scale 2 x) (scale 2 y))⁻¹ •
        ((scale 2 x).1 + inverseGamma (scale 2 x) • (scale 2 y).1 +
        (dot (scale 2 x) (scale 2 y)/(1+inverseGamma (scale 2 x))) • (scale 2 x).1) := by
  apply ext_inner_left ℝ
  intro w
  rw [double_val (add x y),real_inner_smul_right,real_inner_smul_right,
    inner_add_right, inner_add_right,real_inner_smul_right,real_inner_smul_right,
    ← div_eq_inv_mul,div_mul_eq_mul_div,div_eq_div_iff (plus_norm_pos _).ne' (dot_den_pos _ _).ne',
    double_coef,inverseGamma_double,double_dot,add_inner,add_sq,double_val,double_val,
    real_inner_smul_right,real_inner_smul_right]
  rw [projection _ _ _ _ _ (plus_norm_pos y).ne']
  have hfs0 := (plus_norm_pos x).ne'
  have hfs1 := (plus_norm_pos y).ne'
  have hfs2 := (den_pos x y).ne'
  field_simp
  unfold den
  ring

/-- The Einstein addition law in velocity coordinates. -/
theorem einstein_val (x y : Ball E) :
    (einstein x y).1 =
      (1+dot x y)⁻¹ • (x.1 + inverseGamma x • y.1 +
        (dot x y/(1+inverseGamma x)) • x.1) := by
  have h := double_formula (scale (1/2) x) (scale (1/2) y)
  rw [double_half,double_half] at h
  exact h

def einsteinGyr (x y : Ball E) : Ball E → Ball E :=
  gyr (scale (1/2) x) (scale (1/2) y)

theorem einstein_gyrocommutative (x y : Ball E) :
    einstein x y = einsteinGyr x y (einstein y x) := by
  rw [einstein,gyrocommutative,einsteinGyr,einstein,gyr_scale]

theorem einstein_gyroassociative (x y z : Ball E) :
    einstein x (einstein y z) = einstein (einstein x y) (einsteinGyr x y z) := by
  apply doubling.symm.injective
  change scale (1/2) _ = scale (1/2) _
  rw [half_einstein,half_einstein,half_einstein,half_einstein,gyroassociative,
    einsteinGyr,gyr_scale]

theorem einstein_line (u : Heading E) (s t : ℝ) :
    einstein (line u s) (line u t) = line u (s+t) := by
  rw [einstein,scale_line,scale_line,← line_add,scale_line]
  congr 1
  ring


theorem einstein_loop (x y : Ball E) :
    einsteinGyr (einstein x y) y = einsteinGyr x y := by
  rw [einsteinGyr,half_einstein,gyr_loop]
  rfl

theorem einstein_add (x y u v : Ball E) :
    einsteinGyr x y (einstein u v) = einstein (einsteinGyr x y u) (einsteinGyr x y v) := by
  rw [einstein,einstein,einsteinGyr,gyr_scale,gyr_add,gyr_scale,gyr_scale]

theorem einstein_origin (x : Ball E) : einstein x origin = x := by
  rw [einstein,scale_origin,add_origin,double_half]

theorem origin_einstein (x : Ball E) : einstein origin x = x := by
  rw [einstein,scale_origin,origin_add,double_half]

theorem einstein_opposite (x : Ball E) : einstein x (opposite x) = origin := by
  rw [einstein,← scale_neg_one,← scale_mul,mul_neg_one,← opposite_scale,
    add_opposite,scale_origin]

theorem opposite_einstein (x : Ball E) : einstein (opposite x) x = origin := by
  rw [einstein,← scale_neg_one,← scale_mul,mul_neg_one,← opposite_scale,
    opposite_add,scale_origin]

theorem einstein_scale_add (r s : ℝ) (x : Ball E) :
    scale (r+s) x = einstein (scale r x) (scale s x) := by
  rw [einstein,← scale_mul,← scale_mul,← scale_add,← mul_add,scale_mul (1/2),double_half]

end
end Synergetics.GyroHigher
