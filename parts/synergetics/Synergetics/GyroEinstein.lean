import Synergetics.GyroSpace
import Mathlib.Data.Real.Sqrt

/-!
# Einstein addition on the velocity disk

The speed limit is one. Doubling signed rapidity converts a Möbius
point into its Einstein velocity. We derive the ordinary vector
formula with the reciprocal Lorentz factor.

The change of coordinates in `doubling` doubles signed rapidity.
Ordinary doubling of a disk vector could leave the disk. The
denominator in `double_val` keeps this map inside it.

For `einstein`, halve both inputs, add them in the Mobius disk and
double the result. This is [Ungar2012], March 2013 author copy,
section 8, (85)-(87). The proof of `einstein_val` recovers (19)
on p. 6 at speed limit one. Writing the last coefficient with the
reciprocal Lorentz factor makes it cancel against the denominator
from doubling. For the two laws of addition see (36) on p. 10.

References
[Ungar2012] Abraham Albert Ungar.
Mobius Transformation and Einstein Velocity Addition in the Hyperbolic Geometry of Bolyai and
Lobachevsky.
Nonlinear Analysis, Springer, pp. 721-770, 2012. doi:10.1007/978-1-4614-3498-6_41
-/
set_option autoImplicit false
namespace Synergetics.Gyro
open ComplexConjugate
noncomputable section

/-- Euclidean scalar product of the two real coordinate pairs. -/
def dot (x y : Disk) : ℝ := (conj x.1 * y.1).re

/-- The real part of the conjugate product is the sum of the two coordinate products. -/
theorem dot_coord (x y : Disk) : dot x y = x.1.re*y.1.re + x.1.im*y.1.im := by
  simp only [dot, Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]

/-- As a complex number the dot product is the average of a product and its conjugate. -/
theorem dot_cast (x y : Disk) :
    (dot x y : ℂ) = (conj x.1 * y.1 + x.1 * conj y.1) / 2 := by
  rw [eq_div_iff (by norm_num : (2:ℂ) ≠ 0)]
  apply Complex.ext <;> simp [dot_coord] <;> ring

/-- Two open disk points have dot product of absolute value below one. -/
theorem dot_bound (x y : Disk) : |dot x y| < 1 := by
  apply lt_of_le_of_lt (Complex.abs_re_le_norm _)
  rw [norm_mul,Complex.norm_conj]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (disk_norm x) (disk_norm y).le

/-- One plus the dot product is a positive denominator. -/
theorem dot_den_pos (x y : Disk) : 0 < 1 + dot x y := by
  linarith [(abs_lt.mp (dot_bound x y)).1]

/-- The positive square root of one minus squared speed. -/
def inverseGamma (x : Disk) : ℝ := Real.sqrt (1-Complex.normSq x.1)

/-- The Lorentz factor in units where the speed limit is one. -/
def gamma (x : Disk) : ℝ := 1 / inverseGamma x

/-- Squared speed below one makes the reciprocal factor positive. -/
theorem inverseGamma_pos (x : Disk) : 0 < inverseGamma x :=
  Real.sqrt_pos.mpr (sub_pos.mpr x.2)

/-- The Lorentz factor is positive throughout the disk. -/
theorem gamma_pos (x : Disk) : 0 < gamma x :=
  div_pos zero_lt_one (inverseGamma_pos x)

/-- Doubling after halving restores the original point. -/
theorem double_half (x : Disk) : scale 2 (scale (1/2) x) = x := by
  rw [← scale_mul,show (2:ℝ)*(1/2)=1 by norm_num,scale_one]

/-- Halving after doubling restores the original point. -/
theorem half_double (x : Disk) : scale (1/2) (scale 2 x) = x := by
  rw [← scale_mul,show (1/2:ℝ)*2=1 by norm_num,scale_one]

/-- The change of disk coordinates by doubling rapidity, with halving as its inverse. -/
def doubling : Disk ≃ Disk where
  toFun := scale 2
  invFun := scale (1/2)
  left_inv := half_double
  right_inv := double_half

/-- The doubled point has twice the original vector divided by one plus its squared norm. -/
theorem double_val (x : Disk) :
    (scale 2 x).1 = (2*x.1)/((1+Complex.normSq x.1 : ℝ) : ℂ) := by
  rw [show (2:ℝ) = 1+1 by norm_num,scale_add,scale_one,add_val,
    Complex.ofReal_add,Complex.ofReal_one,← Complex.mul_conj,den,mul_comm x.1 (conj x.1),two_mul]

/-- The radial denominator in the doubling formula is positive. -/
private theorem plus_norm_pos (x : Disk) : 0 < 1 + Complex.normSq x.1 :=
  add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg _)

/-- The reciprocal factor after doubling is a quotient of one minus and one plus the original squared
radius. -/
theorem inverseGamma_double (x : Disk) :
    inverseGamma (scale 2 x) = (1-Complex.normSq x.1)/(1+Complex.normSq x.1) := by
  -- Use nonnegativity of both sides to compare their squares.
  apply (Real.sqrt_eq_iff_eq_sq (sub_nonneg.mpr (scale 2 x).2.le)
    (div_nonneg (sub_nonneg.mpr x.2.le) (plus_norm_pos x).le)).mpr
  rw [double_val, Complex.normSq_div,Complex.normSq_mul,Complex.normSq_ofReal,
    Complex.normSq_ofNat]
  field_simp [(plus_norm_pos x).ne'] <;> ring

/-- The Lorentz factor in terms of the original Mobius radius. -/
theorem gamma_double (x : Disk) :
    gamma (scale 2 x) = (1+Complex.normSq x.1)/(1-Complex.normSq x.1) := by
  rw [gamma,inverseGamma_double,one_div,inv_div]

/-- Replace the quotient of gamma by one plus gamma with a formula using its reciprocal. -/
theorem gamma_fraction (x : Disk) :
    gamma x / (1+gamma x) = 1 / (1+inverseGamma x) := by
  unfold gamma
  field_simp [(inverseGamma_pos x).ne']
  rw [add_comm (inverseGamma x)]

/-- The velocity law transported from the Möbius model. -/
def einstein (x y : Disk) : Disk :=
  scale 2 (add (scale (1/2) x) (scale (1/2) y))

/-- Adding doubled inputs as velocities doubles their Mobius sum. -/
theorem einstein_double (x y : Disk) :
    einstein (scale 2 x) (scale 2 y) = scale 2 (add x y) := by
  rw [einstein,half_double,half_double]

/-- Halving an Einstein sum gives the Mobius sum of the halves. -/
theorem half_einstein (x y : Disk) :
    scale (1/2) (einstein x y) = add (scale (1/2) x) (scale (1/2) y) :=
  half_double _

/-- The radial denominator is the addition denominator with both inputs equal. -/
private theorem as_den (x : Disk) :
    ((1 + Complex.normSq x.1 : ℝ) : ℂ) = den x x := by
  rw [Complex.ofReal_add,Complex.ofReal_one,← Complex.mul_conj,den,mul_comm x.1 (conj x.1)]

/-- Express the dot product of two doubled velocities through the original complex coordinates. -/
private theorem double_dot (x y : Disk) :
    (dot (scale 2 x) (scale 2 y) : ℂ) =
      (2 * (conj x.1 * y.1 + x.1 * conj y.1)) /
      (((1+Complex.normSq x.1 : ℝ) : ℂ) * ((1+Complex.normSq y.1 : ℝ) : ℂ)) := by
  rw [dot_cast, double_val, double_val]
  simp only [map_div₀,map_mul,Complex.conj_ofReal,map_ofNat]
  -- Rewrite both radial factors as known nonzero addition denominators.
  rw [as_den x,as_den y]
  field_simp [den_ne x x,den_ne y y] <;> ring

/-- The denominator from the first point cancels in the coefficient of the first velocity. -/
private theorem double_coef (x y : Disk) :
    (((dot (scale 2 x) (scale 2 y)) / (1+inverseGamma (scale 2 x)) : ℝ) : ℂ) =
      (conj x.1 * y.1 + x.1 * conj y.1) / ((1+Complex.normSq y.1 : ℝ) : ℂ) := by
  -- Compute one plus the reciprocal Lorentz factor before substituting the dot product.
  have hh : 1+inverseGamma (scale 2 x) = 2/(1+Complex.normSq x.1) := by
    rw [inverseGamma_double]
    field_simp [(plus_norm_pos x).ne'] <;> ring
  rw [hh,Complex.ofReal_div,double_dot,Complex.ofReal_div,Complex.ofReal_ofNat]
  rw [as_den x,as_den y]
  field_simp [den_ne x x,den_ne y y] <;> ring

/-- Cross-multiplied identity for the four complex denominators in the doubled sum. -/
private theorem algebra (A B P Q x y X Y : ℂ) (ha : A ≠ 0) (hb : B ≠ 0)
    (hp : P ≠ 0) (hq : Q ≠ 0)
    (ea : A = 1+X*x) (eb : B = 1+Y*y) (ep : P = 1+X*y) (eq : Q = 1+Y*x) :
    (2*((x+y)/P)) * (1+2*(X*y+x*Y)/(A*B)) =
      (2*x/A + (1-x*X)/A * (2*y/B) + (X*y+x*Y)/B * (2*x/A)) *
        (1+(x+y)/P * ((X+Y)/Q)) := by
  -- Express the two factors on the left over products of the denominators.
  have first : 2*((x+y)/P) = (2*(x+y)*Q)/(P*Q) := by
    rw [mul_div_mul_right _ _ hq,mul_div_assoc]
  have second : 1+2*(X*y+x*Y)/(A*B) = (A*B+2*(X*y+x*Y))/(A*B) := by
    rw [add_div,div_self (mul_ne_zero ha hb)]
  -- Combine the three terms of the velocity numerator.
  have third : 2*x/A + (1-x*X)/A * (2*y/B) + (X*y+x*Y)/B * (2*x/A) =
      (2*(x+y)*Q)/(A*B) := by
    rw [div_mul_div_comm,div_mul_div_comm,mul_comm B A,
      ← mul_div_mul_right (2*x) A hb,div_add_div_same,div_add_div_same]
    apply congrArg (fun v : ℂ => v/(A*B))
    rw [eb,eq]
    ring
  -- The last denominator supplies the same numerator as the second factor on the left.
  have fourth : 1+(x+y)/P * ((X+Y)/Q) = (A*B+2*(X*y+x*Y))/(P*Q) := by
    have h : A*B+2*(X*y+x*Y) = P*Q+(x+y)*(X+Y) := by
      rw [ea,eb,ep,eq]
      ring
    rw [h,div_mul_div_comm,add_div,div_self (mul_ne_zero hp hq)]
  rw [first,second,third,fourth,div_mul_div_comm,div_mul_div_comm,mul_comm (P*Q) (A*B)]

set_option maxHeartbeats 1200000 in
/-- Doubling a Mobius sum gives the ordinary velocity formula at the doubled inputs. -/
private theorem double_formula (x y : Disk) :
    (scale 2 (add x y)).1 =
    ((scale 2 x).1 + (inverseGamma (scale 2 x) : ℂ) * (scale 2 y).1 +
      (((dot (scale 2 x) (scale 2 y))/(1+inverseGamma (scale 2 x)) : ℝ) : ℂ) *
        (scale 2 x).1) / ((1+dot (scale 2 x) (scale 2 y) : ℝ) : ℂ) := by
  -- Clear the positive denominators and write all coefficients in the original disk coordinates.
  rw [double_val (add x y),
    div_eq_div_iff (Complex.ofReal_ne_zero.mpr (plus_norm_pos _).ne')
      (Complex.ofReal_ne_zero.mpr (dot_den_pos _ _).ne'),
    double_coef, inverseGamma_double, double_val x, double_val y,
    Complex.ofReal_add 1 (dot _ _),double_dot,
    Complex.ofReal_div, as_den x,as_den y,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one,
    ← Complex.mul_conj,← Complex.mul_conj,add_val,map_div₀,map_add,conjugate_den]
  -- Apply the polynomial calculation with conjugate inputs.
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

/-- Use the Mobius gyration generated by the two halved velocities. -/
def einsteinGyr (x y : Disk) : Disk → Disk :=
  gyr (scale (1/2) x) (scale (1/2) y)

/-- A gyration converts the reversed Einstein sum to the original one. -/
theorem einstein_gyrocommutative (x y : Disk) :
    einstein x y = einsteinGyr x y (einstein y x) := by
  rw [einstein,gyrocommutative,einsteinGyr,einstein,gyr_scale]

/-- Left reassociation of an Einstein sum gyrates its third velocity. -/
theorem einstein_gyroassociative (x y z : Disk) :
    einstein x (einstein y z) = einstein (einstein x y) (einsteinGyr x y z) := by
  -- Test equality after halving and use the Mobius law there.
  apply doubling.symm.injective
  change scale (1/2) _ = scale (1/2) _
  rw [half_einstein,half_einstein,half_einstein,half_einstein,gyroassociative,
    einsteinGyr,gyr_scale]

/-- Signed rapidities on the same diameter add under Einstein addition. -/
theorem einstein_line (u : Heading) (s t : ℝ) :
    einstein (line u s) (line u t) = line u (s+t) := by
  rw [einstein,scale_line,scale_line,← line_add,scale_line]
  congr 1
  ring

end
end Synergetics.Gyro
