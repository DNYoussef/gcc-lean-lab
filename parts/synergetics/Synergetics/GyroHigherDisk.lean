import Synergetics.GyroHigherEinstein
import Synergetics.GyroEinstein

/-!
# The complex disk as a special case

Identifying the real plane with the complex numbers identifies the
two definitions of Möbius addition. By gyroassociativity and left
cancellation this also identifies the explicit orthogonal map with
the complex phase in `Synergetics.Gyro`.
-/

set_option autoImplicit false
namespace Synergetics.GyroHigher
open scoped RealInnerProductSpace
noncomputable section

def diskEquiv : Gyro.Disk ≃ Ball ℂ where
  toFun x := ⟨x.1,by rw [real_inner_self_eq_norm_sq,Complex.sq_norm]; exact x.2⟩
  invFun x := ⟨x.1,by rw [← Complex.sq_norm,← real_inner_self_eq_norm_sq]; exact x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem disk_val (x : Gyro.Disk) : (diskEquiv x).1 = x.1 := rfl

theorem disk_dot (x y : Gyro.Disk) : ⟪(diskEquiv x).1,(diskEquiv y).1⟫ = Gyro.dot x y := by
  rw [disk_val,disk_val,Complex.inner,mul_comm,Gyro.dot]

theorem disk_den (x y : Gyro.Disk) :
    den (diskEquiv x) (diskEquiv y) = Complex.normSq (Gyro.den x y) := by
  simp only [den,disk_dot,Gyro.dot_coord,Gyro.den,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem disk_add (x y : Gyro.Disk) :
    diskEquiv (Gyro.add x y) = add (diskEquiv x) (diskEquiv y) := by
  apply Subtype.ext
  rw [disk_val,Gyro.add_val,add_val,disk_den,disk_dot,disk_dot,disk_dot,disk_val,disk_val]
  apply Complex.ext <;>
    simp only [Complex.div_re,Complex.div_im] <;>
    simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,
      div_eq_mul_inv,Gyro.dot_coord,Gyro.den,Complex.add_re,Complex.add_im,Complex.one_re,
      Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;>
    ring

theorem disk_gyr (x y z : Gyro.Disk) :
    diskEquiv (Gyro.gyr x y z) = gyr (diskEquiv x) (diskEquiv y) (diskEquiv z) := by
  apply add_injective (add (diskEquiv x) (diskEquiv y))
  rw [← gyroassociative,← disk_add,← disk_add,← disk_add,← disk_add,← Gyro.gyroassociative]

theorem disk_line (u : Gyro.Heading) (t : ℝ) :
    diskEquiv (Gyro.line u t) = line ⟨u.1,Gyro.heading_norm u⟩ t := by
  apply Subtype.ext
  rw [disk_val]
  apply Complex.ext <;> simp [line,Gyro.line,Complex.smul_re,Complex.smul_im,mul_comm]

theorem disk_scale (r : ℝ) (x : Gyro.Disk) :
    diskEquiv (Gyro.scale r x) = scale r (diskEquiv x) := by
  rw [← Gyro.line_length x,Gyro.scale_line,disk_line,disk_line,scale_line]

theorem disk_opposite (x : Gyro.Disk) : diskEquiv (Gyro.opposite x) = opposite (diskEquiv x) :=
  rfl

theorem disk_distance (x y : Gyro.Disk) :
    distance (diskEquiv x) (diskEquiv y) = Gyro.distance x y := by
  rw [distance,← disk_opposite,← disk_add]
  rfl

theorem disk_geodesic (x y : Gyro.Disk) (t : ℝ) :
    diskEquiv (Gyro.geodesic x y t) = geodesic (diskEquiv x) (diskEquiv y) t := by
  rw [Gyro.geodesic,geodesic,disk_add,disk_scale,disk_add,disk_opposite]

theorem disk_einstein (x y : Gyro.Disk) :
    diskEquiv (Gyro.einstein x y) = einstein (diskEquiv x) (diskEquiv y) := by
  rw [Gyro.einstein,einstein,disk_scale,disk_add,disk_scale,disk_scale]

end
end Synergetics.GyroHigher
