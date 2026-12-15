import Synergetics.GyroSpace
import Mathlib.Data.Real.Sqrt

/-!
# Einstein addition on the velocity disk

The speed limit is one. Doubling signed rapidity converts a Möbius
point into its Einstein velocity. We derive the ordinary vector
formula with the reciprocal Lorentz factor.
-/
set_option autoImplicit false
namespace Synergetics.Gyro
open ComplexConjugate
noncomputable section

/-- Euclidean scalar product of the two real coordinate pairs. -/
def dot (x y : Disk) : ℝ := (conj x.1 * y.1).re

theorem dot_coord (x y : Disk) : dot x y = x.1.re*y.1.re + x.1.im*y.1.im := by
  simp only [dot, Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]

theorem dot_cast (x y : Disk) :
    (dot x y : ℂ) = (conj x.1 * y.1 + x.1 * conj y.1) / 2 := by
  rw [eq_div_iff (by norm_num : (2:ℂ) ≠ 0)]
  apply Complex.ext <;> simp [dot_coord] <;> ring

theorem dot_bound (x y : Disk) : |dot x y| < 1 := by
  apply lt_of_le_of_lt (Complex.abs_re_le_norm _)
  rw [norm_mul,Complex.norm_conj]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (disk_norm x) (disk_norm y).le

theorem dot_den_pos (x y : Disk) : 0 < 1 + dot x y := by
  linarith [(abs_lt.mp (dot_bound x y)).1]

def inverseGamma (x : Disk) : ℝ := Real.sqrt (1-Complex.normSq x.1)

def gamma (x : Disk) : ℝ := 1 / inverseGamma x

theorem inverseGamma_pos (x : Disk) : 0 < inverseGamma x :=
  Real.sqrt_pos.mpr (sub_pos.mpr x.2)

theorem gamma_pos (x : Disk) : 0 < gamma x :=
  div_pos zero_lt_one (inverseGamma_pos x)

theorem double_half (x : Disk) : scale 2 (scale (1/2) x) = x := by
  rw [← scale_mul,show (2:ℝ)*(1/2)=1 by norm_num,scale_one]

theorem half_double (x : Disk) : scale (1/2) (scale 2 x) = x := by
  rw [← scale_mul,show (1/2:ℝ)*2=1 by norm_num,scale_one]

def doubling : Disk ≃ Disk where
  toFun := scale 2
  invFun := scale (1/2)
  left_inv := half_double
  right_inv := double_half

theorem double_val (x : Disk) :
    (scale 2 x).1 = (2*x.1)/((1+Complex.normSq x.1 : ℝ) : ℂ) := by
  rw [show (2:ℝ) = 1+1 by norm_num,scale_add,scale_one,add_val,
    Complex.ofReal_add,Complex.ofReal_one,← Complex.mul_conj,den,mul_comm x.1 (conj x.1),two_mul]

private theorem plus_norm_pos (x : Disk) : 0 < 1 + Complex.normSq x.1 :=
  add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg _)

theorem inverseGamma_double (x : Disk) :
    inverseGamma (scale 2 x) = (1-Complex.normSq x.1)/(1+Complex.normSq x.1) := by
  apply (Real.sqrt_eq_iff_eq_sq (sub_nonneg.mpr (scale 2 x).2.le)
    (div_nonneg (sub_nonneg.mpr x.2.le) (plus_norm_pos x).le)).mpr
  rw [double_val, Complex.normSq_div,Complex.normSq_mul,Complex.normSq_ofReal,
    Complex.normSq_ofNat]
  field_simp [(plus_norm_pos x).ne'] <;> ring

theorem gamma_double (x : Disk) :
    gamma (scale 2 x) = (1+Complex.normSq x.1)/(1-Complex.normSq x.1) := by
  rw [gamma,inverseGamma_double,one_div,inv_div]

theorem gamma_fraction (x : Disk) :
    gamma x / (1+gamma x) = 1 / (1+inverseGamma x) := by
  unfold gamma
  field_simp [(inverseGamma_pos x).ne']
  rw [add_comm (inverseGamma x)]

/-- The velocity law transported from the Möbius model. -/
def einstein (x y : Disk) : Disk :=
  scale 2 (add (scale (1/2) x) (scale (1/2) y))

theorem einstein_double (x y : Disk) :
    einstein (scale 2 x) (scale 2 y) = scale 2 (add x y) := by
  rw [einstein,half_double,half_double]

theorem half_einstein (x y : Disk) :
    scale (1/2) (einstein x y) = add (scale (1/2) x) (scale (1/2) y) :=
  half_double _

private theorem as_den (x : Disk) :
    ((1 + Complex.normSq x.1 : ℝ) : ℂ) = den x x := by
  rw [Complex.ofReal_add,Complex.ofReal_one,← Complex.mul_conj,den,mul_comm x.1 (conj x.1)]

private theorem double_dot (x y : Disk) :
    (dot (scale 2 x) (scale 2 y) : ℂ) =
      (2 * (conj x.1 * y.1 + x.1 * conj y.1)) /
      (((1+Complex.normSq x.1 : ℝ) : ℂ) * ((1+Complex.normSq y.1 : ℝ) : ℂ)) := by
  rw [dot_cast, double_val, double_val]
  simp only [map_div₀,map_mul,Complex.conj_ofReal,map_ofNat]
  rw [as_den x,as_den y]
  field_simp [den_ne x x,den_ne y y] <;> ring

private theorem double_coef (x y : Disk) :
    (((dot (scale 2 x) (scale 2 y)) / (1+inverseGamma (scale 2 x)) : ℝ) : ℂ) =
      (conj x.1 * y.1 + x.1 * conj y.1) / ((1+Complex.normSq y.1 : ℝ) : ℂ) := by
  have hh : 1+inverseGamma (scale 2 x) = 2/(1+Complex.normSq x.1) := by
    rw [inverseGamma_double]
    field_simp [(plus_norm_pos x).ne'] <;> ring
  rw [hh,Complex.ofReal_div,double_dot,Complex.ofReal_div,Complex.ofReal_ofNat]
  rw [as_den x,as_den y]
  field_simp [den_ne x x,den_ne y y] <;> ring

private theorem algebra (A B P Q x y X Y : ℂ) (ha : A ≠ 0) (hb : B ≠ 0)
    (hp : P ≠ 0) (hq : Q ≠ 0)
    (ea : A = 1+X*x) (eb : B = 1+Y*y) (ep : P = 1+X*y) (eq : Q = 1+Y*x) :
    (2*((x+y)/P)) * (1+2*(X*y+x*Y)/(A*B)) =
      (2*x/A + (1-x*X)/A * (2*y/B) + (X*y+x*Y)/B * (2*x/A)) *
        (1+(x+y)/P * ((X+Y)/Q)) := by
  have first : 2*((x+y)/P) = (2*(x+y)*Q)/(P*Q) := by
    rw [mul_div_mul_right _ _ hq,mul_div_assoc]
  have second : 1+2*(X*y+x*Y)/(A*B) = (A*B+2*(X*y+x*Y))/(A*B) := by
    rw [add_div,div_self (mul_ne_zero ha hb)]
  have third : 2*x/A + (1-x*X)/A * (2*y/B) + (X*y+x*Y)/B * (2*x/A) =
      (2*(x+y)*Q)/(A*B) := by
    rw [div_mul_div_comm,div_mul_div_comm,mul_comm B A,
      ← mul_div_mul_right (2*x) A hb,div_add_div_same,div_add_div_same]
    apply congrArg (fun v : ℂ => v/(A*B))
    rw [eb,eq]
    ring
  have fourth : 1+(x+y)/P * ((X+Y)/Q) = (A*B+2*(X*y+x*Y))/(P*Q) := by
    have h : A*B+2*(X*y+x*Y) = P*Q+(x+y)*(X+Y) := by
      rw [ea,eb,ep,eq]
      ring
    rw [h,div_mul_div_comm,add_div,div_self (mul_ne_zero hp hq)]
  rw [first,second,third,fourth,div_mul_div_comm,div_mul_div_comm,mul_comm (P*Q) (A*B)]

set_option maxHeartbeats 1200000 in
private theorem double_formula (x y : Disk) :
    (scale 2 (add x y)).1 =
    ((scale 2 x).1 + (inverseGamma (scale 2 x) : ℂ) * (scale 2 y).1 +
      (((dot (scale 2 x) (scale 2 y))/(1+inverseGamma (scale 2 x)) : ℝ) : ℂ) *
        (scale 2 x).1) / ((1+dot (scale 2 x) (scale 2 y) : ℝ) : ℂ) := by
  rw [double_val (add x y),
    div_eq_div_iff (Complex.ofReal_ne_zero.mpr (plus_norm_pos _).ne')
      (Complex.ofReal_ne_zero.mpr (dot_den_pos _ _).ne'),
    double_coef, inverseGamma_double, double_val x, double_val y,
    Complex.ofReal_add 1 (dot _ _),double_dot,
    Complex.ofReal_div, as_den x,as_den y,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one,
    ← Complex.mul_conj,← Complex.mul_conj,add_val,map_div₀,map_add,conjugate_den]
  exact algebra (den x x) (den y y) (den x y) (den y x) x.1 y.1 (conj x.1) (conj y.1)
    (den_ne _ _) (den_ne _ _) (den_ne _ _) (den_ne _ _) rfl rfl rfl rfl

/-- The explicit Einstein law in ordinary coordinates, written with
the reciprocal Lorentz factor. -/
theorem einstein_val (x y : Disk) :
    (einstein x y).1 =
      (x.1 + (inverseGamma x : ℂ) * y.1 +
        ((dot x y/(1+inverseGamma x) : ℝ) : ℂ) * x.1) /
        ((1+dot x y : ℝ) : ℂ) := by
  have h := double_formula (scale (1/2) x) (scale (1/2) y)
  rw [double_half,double_half] at h
  exact h

def einsteinGyr (x y : Disk) : Disk → Disk :=
  gyr (scale (1/2) x) (scale (1/2) y)

theorem einstein_gyrocommutative (x y : Disk) :
    einstein x y = einsteinGyr x y (einstein y x) := by
  rw [einstein,gyrocommutative,einsteinGyr,einstein,gyr_scale]

theorem einstein_gyroassociative (x y z : Disk) :
    einstein x (einstein y z) = einstein (einstein x y) (einsteinGyr x y z) := by
  apply doubling.symm.injective
  change scale (1/2) _ = scale (1/2) _
  rw [half_einstein,half_einstein,half_einstein,half_einstein,gyroassociative,
    einsteinGyr,gyr_scale]

theorem einstein_line (u : Heading) (s t : ℝ) :
    einstein (line u s) (line u t) = line u (s+t) := by
  rw [einstein,scale_line,scale_line,← line_add,scale_line]
  congr 1
  ring

end
end Synergetics.Gyro
