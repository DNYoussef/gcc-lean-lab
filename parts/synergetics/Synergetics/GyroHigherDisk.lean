import Synergetics.GyroHigherEinstein
import Synergetics.GyroEinstein

/-!
# The complex disk as a special case

Identifying the real plane with the complex numbers identifies the
two definitions of Möbius addition. By gyroassociativity and left
cancellation this also identifies the explicit orthogonal map with
the complex phase in `Synergetics.Gyro`.

The map `diskEquiv` leaves the complex coordinate unchanged.
The real inner product on the complex numbers supplies the
dot product and the squared modulus supplies the ball norm
squared. The calculation in [Ungar2012], (10)-(13), is the
one behind `disk_add`.

Once addition agrees, left cancellation identifies the
gyrations. The two definitions of scaling agree on radial
lines, so the same map also carries over geodesics and
Einstein addition.

References
[Ungar2012] Abraham Albert Ungar.
Mobius Transformation and Einstein Velocity Addition in the Hyperbolic Geometry of Bolyai and
Lobachevsky.
Nonlinear Analysis, Springer, pp. 721-770, 2012. doi:10.1007/978-1-4614-3498-6_41
Equation numbers refer to [Ungar2013], pp. 4-5.
[Ungar2013] Abraham A. Ungar. Mobius Transformation and Einsten Velocity Addition in the
Hyperbolic Geometry of Bolyai and Lobachevsky. arXiv:1303.4785.
The title follows the spelling in the arXiv record.
-/

set_option autoImplicit false
namespace Synergetics.GyroHigher
open scoped RealInnerProductSpace
noncomputable section

/-- Regard the complex disk as the real inner product ball on the complex numbers. -/
def diskEquiv : Gyro.Disk ≃ Ball ℂ where
  toFun x := ⟨x.1,by rw [real_inner_self_eq_norm_sq,Complex.sq_norm]; exact x.2⟩
  invFun x := ⟨x.1,by rw [← Complex.sq_norm,← real_inner_self_eq_norm_sq]; exact x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Passing to the ball keeps the same complex number. -/
theorem disk_val (x : Gyro.Disk) : (diskEquiv x).1 = x.1 := rfl

/-- The real inner product gives the dot product used in the disk formulas. -/
theorem disk_dot (x y : Gyro.Disk) : ⟪(diskEquiv x).1,(diskEquiv y).1⟫ = Gyro.dot x y := by
  rw [disk_val,disk_val,Complex.inner,mul_comm,Gyro.dot]

/-- The ball denominator is the squared modulus of the complex denominator. -/
theorem disk_den (x y : Gyro.Disk) :
    den (diskEquiv x) (diskEquiv y) = Complex.normSq (Gyro.den x y) := by
  simp only [den,disk_dot,Gyro.dot_coord,Gyro.den,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
  ring

/-- The two additions agree under the change of representation. -/
theorem disk_add (x y : Gyro.Disk) :
    diskEquiv (Gyro.add x y) = add (diskEquiv x) (diskEquiv y) := by
  apply Subtype.ext
  -- Express the common denominator by its squared modulus before comparing real and imaginary parts.
  rw [disk_val,Gyro.add_val,add_val,disk_den,disk_dot,disk_dot,disk_dot,disk_val,disk_val]
  apply Complex.ext <;>
    simp only [Complex.div_re,Complex.div_im] <;>
    simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,
      div_eq_mul_inv,Gyro.dot_coord,Gyro.den,Complex.add_re,Complex.add_im,Complex.one_re,
      Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;>
    ring

/-- The disk phase and the ball gyration act alike on every third point. -/
theorem disk_gyr (x y z : Gyro.Disk) :
    diskEquiv (Gyro.gyr x y z) = gyr (diskEquiv x) (diskEquiv y) (diskEquiv z) := by
  -- Cancel the common left translation and apply gyroassociativity.
  apply add_injective (add (diskEquiv x) (diskEquiv y))
  rw [← gyroassociative,← disk_add,← disk_add,← disk_add,← disk_add,← Gyro.gyroassociative]

/-- A unit heading and a signed radial parameter describe the same point in both models. -/
theorem disk_line (u : Gyro.Heading) (t : ℝ) :
    diskEquiv (Gyro.line u t) = line ⟨u.1,Gyro.heading_norm u⟩ t := by
  apply Subtype.ext
  rw [disk_val]
  apply Complex.ext <;> simp [line,Gyro.line,Complex.smul_re,Complex.smul_im,mul_comm]

/-- Scaling by a real parameter commutes with the disk identification. -/
theorem disk_scale (r : ℝ) (x : Gyro.Disk) :
    diskEquiv (Gyro.scale r x) = scale r (diskEquiv x) := by
  -- Reduce scaling to its action along the radial line through this point.
  rw [← Gyro.line_length x,Gyro.scale_line,disk_line,disk_line,scale_line]

/-- Negation is unchanged by the identification. -/
theorem disk_opposite (x : Gyro.Disk) : diskEquiv (Gyro.opposite x) = opposite (diskEquiv x) :=
  rfl

/-- Both distance formulas give the same real number. -/
theorem disk_distance (x y : Gyro.Disk) :
    distance (diskEquiv x) (diskEquiv y) = Gyro.distance x y := by
  rw [distance,← disk_opposite,← disk_add]
  rfl

/-- Points with the same geodesic parameter correspond under the disk map. -/
theorem disk_geodesic (x y : Gyro.Disk) (t : ℝ) :
    diskEquiv (Gyro.geodesic x y t) = geodesic (diskEquiv x) (diskEquiv y) t := by
  rw [Gyro.geodesic,geodesic,disk_add,disk_scale,disk_add,disk_opposite]

/-- Halving the two inputs and doubling their sum gives the same Einstein operation in both models. -/
theorem disk_einstein (x y : Gyro.Disk) :
    diskEquiv (Gyro.einstein x y) = einstein (diskEquiv x) (diskEquiv y) := by
  rw [Gyro.einstein,einstein,disk_scale,disk_add,disk_scale,disk_scale]

end
end Synergetics.GyroHigher
