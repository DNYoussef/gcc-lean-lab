import GrossmanKatz.Arithmetic
import GrossmanKatz.Fitting

/-!
# Complex numbers on generated axes

Non-Newtonian Calculus, Note 7, The First Nonlinear System §9.3, and
Bigeometric Calculus §9.2. A point carries both scales in its type.
Decoding its axes separately identifies this field with the ordinary complex
numbers and its generated modulus with the encoded Euclidean norm.
-/

noncomputable section
namespace GK

variable {A B : Type*}

structure ComplexPlane (α : Scale A) (β : Scale B) where
  re : A
  im : B

namespace ComplexPlane

variable (α : Scale A) (β : Scale B)

def decode : ComplexPlane α β ≃ ℂ where
  toFun z := Fit.plane α β (z.re, z.im)
  invFun z := ⟨α z.re, β z.im⟩
  left_inv z := by simp [Fit.plane]
  right_inv z := by simp [Fit.plane]

instance : Field (ComplexPlane α β) := (decode α β).field

def ringIso : ComplexPlane α β ≃+* ℂ := (decode α β).ringEquiv

/-- Inclusion of the first arithmetic as the real axis. -/
def embed : Number α →+* ComplexPlane α β :=
  (ringIso α β).symm.toRingHom.comp
    (Complex.ofRealHom.comp (Number.ringIso α).toRingHom)

theorem embed_injective : Function.Injective (embed α β) := (embed α β).injective

@[simp] theorem embed_re (x : Number α) : (embed α β x).re = x.val :=
  α.apply_symm_apply x.val

@[simp] theorem embed_im (x : Number α) : (embed α β x).im = β 0 := rfl

def I : ComplexPlane α β := ⟨α 0, β 1⟩

@[simp] theorem ringIso_I : ringIso α β (I α β) = Complex.I := by
  change Fit.plane α β (α 0, β 1) = Complex.I
  simp [Fit.plane]
  rfl

@[simp] theorem I_sq : (I α β)^2 = -1 := by
  apply (ringIso α β).injective
  rw [map_pow, ringIso_I, Complex.I_sq, map_neg, map_one]

theorem neg_I_sq : (-I α β)^2 = -1 := by rw [neg_sq, I_sq]

variable {α β}

@[simp] theorem zero_re : (0 : ComplexPlane α β).re = α 0 := rfl
@[simp] theorem zero_im : (0 : ComplexPlane α β).im = β 0 := rfl
@[simp] theorem one_re : (1 : ComplexPlane α β).re = α 1 := rfl
@[simp] theorem one_im : (1 : ComplexPlane α β).im = β 0 := rfl

@[simp] theorem add_re (z w : ComplexPlane α β) : (z + w).re = add α z.re w.re := rfl
@[simp] theorem add_im (z w : ComplexPlane α β) : (z + w).im = add β z.im w.im := rfl

theorem mul_re (z w : ComplexPlane α β) :
    (z * w).re = α (α.symm z.re * α.symm w.re - β.symm z.im * β.symm w.im) := rfl

theorem mul_im (z w : ComplexPlane α β) :
    (z * w).im = β (α.symm z.re * β.symm w.im + β.symm z.im * α.symm w.re) := rfl

def modulus (z : ComplexPlane α β) : B := β ‖ringIso α β z‖

@[simp] theorem modulus_eq (z : ComplexPlane α β) :
    β.symm z.modulus = ‖ringIso α β z‖ := β.symm_apply_apply _

theorem modulus_formula (z : ComplexPlane α β) :
    z.modulus = β (Real.sqrt ((α.symm z.re)^2 + (β.symm z.im)^2)) := by
  rw [modulus, Complex.norm_def, Complex.normSq_apply, sq, sq]
  rfl

theorem modulus_distance (z : ComplexPlane α β) :
    z.modulus = Fit.distance α β (z.re, z.im) (α 0, β 0) := by
  simp [modulus_formula, Fit.distance_formula]

theorem modulus_sub (z w : ComplexPlane α β) :
    (z - w).modulus = Fit.distance α β (z.re, z.im) (w.re, w.im) := by
  rw [modulus, map_sub, Fit.distance, dist_eq_norm]
  rfl

theorem modulus_eq_zero_iff (z : ComplexPlane α β) : z.modulus = β 0 ↔ z = 0 := by
  simp [modulus]

theorem modulus_mul (z w : ComplexPlane α β) :
    (z * w).modulus = mul β z.modulus w.modulus := by
  rw [mul, modulus_eq, modulus_eq, modulus, map_mul, norm_mul]

theorem modulus_triangle (z w : ComplexPlane α β) :
    β.symm (z + w).modulus ≤ β.symm (add β z.modulus w.modulus) := by
  rw [add, β.symm_apply_apply, modulus_eq, modulus_eq, modulus_eq, map_add]
  exact norm_add_le _ _

theorem modulus_I : (I α β).modulus = β 1 := by rw [modulus, ringIso_I, Complex.norm_I]

section Exponential

theorem exponential_add (z w : ComplexPlane classical geometric) :
    ((z + w).re, (z + w).im.val) = (z.re + w.re, z.im.val * w.im.val) := by
  rw [add_re, add_im, geo_add]
  rfl

theorem exponential_mul (z w : ComplexPlane classical geometric) :
    ((z * w).re, (z * w).im.val) =
      (z.re * w.re - Real.log z.im.val * Real.log w.im.val,
       w.im.val ^ z.re * z.im.val ^ w.re) := by
  rw [mul_re, mul_im, Real.rpow_def_of_pos w.im.property, Real.rpow_def_of_pos z.im.property,
    ← Real.exp_add, mul_comm (Real.log w.im.val) z.re]
  rfl

end Exponential

section Bigeometric

theorem bigeometric_add (z w : ComplexPlane geometric geometric) :
    ((z + w).re.val, (z + w).im.val) =
      (z.re.val * w.re.val, z.im.val * w.im.val) := by
  rw [add_re, add_im, geo_add, geo_add]

theorem bigeometric_mul (z w : ComplexPlane geometric geometric) :
    ((z * w).re.val, (z * w).im.val) =
      (z.re.val ^ Real.log w.re.val / z.im.val ^ Real.log w.im.val,
       z.re.val ^ Real.log w.im.val * z.im.val ^ Real.log w.re.val) := by
  rw [mul_re, mul_im, Real.rpow_def_of_pos z.re.property, Real.rpow_def_of_pos z.im.property,
      Real.rpow_def_of_pos z.re.property, Real.rpow_def_of_pos z.im.property,
      ← Real.exp_sub, ← Real.exp_add]
  rfl

end Bigeometric

end ComplexPlane
end GK
