import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Möbius gyroaddition on the open complex disk

The curvature scale is one. Points carry a proof of strict membership.
All operations on points preserve this invariant. The phase of the
denominator gives the compensating rotation in the associative law.
-/
set_option autoImplicit false
namespace Synergetics.Gyro

open ComplexConjugate
noncomputable section

/-- The open unit disk in the complex plane. -/
abbrev Disk := {z : ℂ // Complex.normSq z < 1}

theorem disk_norm (x : Disk) : ‖x.1‖ < 1 :=
  (sq_lt_one_iff₀ (norm_nonneg _)).mp ((Complex.sq_norm x.1).symm ▸ x.2)

def origin : Disk := ⟨0, by simp⟩

def opposite (x : Disk) : Disk := ⟨-x.1, by rw [Complex.normSq_neg]; exact x.2⟩

def den (x y : Disk) : ℂ := 1 + conj x.1 * y.1

theorem conjugate_den (x y : Disk) : conj (den x y) = den y x := by
  simp only [den, map_add, map_one, map_mul, Complex.conj_conj, mul_comm]

/-- Denominator minus numerator in squared norm factors into the two
positive margins to the unit circle. -/
theorem norm_gap (x y : Disk) :
    Complex.normSq (den x y) - Complex.normSq (x.1 + y.1) =
    (1-Complex.normSq x.1) * (1-Complex.normSq y.1) := by
  simp only [den, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

private theorem norm_gap_pos (x y : Disk) :
    Complex.normSq (x.1 + y.1) < Complex.normSq (den x y) :=
  sub_pos.mp ((norm_gap x y).symm ▸ mul_pos (sub_pos.mpr x.2) (sub_pos.mpr y.2))

theorem den_pos (x y : Disk) : 0 < Complex.normSq (den x y) :=
  lt_of_le_of_lt (Complex.normSq_nonneg _) (norm_gap_pos x y)

theorem den_ne (x y : Disk) : den x y ≠ 0 := by
  intro h
  have hpos := den_pos x y
  simp [h] at hpos

theorem mobius_closed (x y : Disk) : Complex.normSq ((x.1 + y.1) / den x y) < 1 := by
  rw [Complex.normSq_div, div_lt_one (den_pos x y)]
  exact norm_gap_pos x y

/-- Möbius addition of two points. -/
def add (x y : Disk) : Disk := ⟨(x.1+y.1)/den x y, mobius_closed x y⟩

theorem add_val (x y : Disk) : (add x y).1 = (x.1+y.1)/den x y := rfl

/-- Unit complex number representing the gyration. -/
def phase (x y : Disk) : ℂ := den y x / den x y

theorem phase_rev (x y : Disk) : phase y x * phase x y = 1 := by
  unfold phase
  field_simp [den_ne x y, den_ne y x]

theorem conjugate_phase (x y : Disk) : conj (phase x y) = phase y x := by
  rw [phase, map_div₀, conjugate_den, conjugate_den, phase]

theorem phase_unit (x y : Disk) : Complex.normSq (phase x y) = 1 := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj, conjugate_phase, phase_rev, Complex.ofReal_one]

def rotate (u : ℂ) (hu : Complex.normSq u = 1) (x : Disk) : Disk :=
  ⟨u * x.1, by rw [Complex.normSq_mul, hu, one_mul]; exact x.2⟩

def gyr (x y : Disk) : Disk → Disk := rotate (phase x y) (phase_unit x y)

theorem gyr_val (x y z : Disk) : (gyr x y z).1 = phase x y * z.1 := rfl

theorem gyr_inverse (x y z : Disk) : gyr y x (gyr x y z) = z := by
  apply Subtype.ext
  rw [gyr_val, gyr_val, ← mul_assoc, phase_rev, one_mul]

/-- Gyrations are permutations of the whole open disk. -/
def gyrEquiv (x y : Disk) : Disk ≃ Disk where
  toFun := gyr x y
  invFun := gyr y x
  left_inv := gyr_inverse x y
  right_inv := gyr_inverse y x

theorem rotate_den (u : ℂ) (hu : Complex.normSq u = 1) (x y : Disk) :
    den (rotate u hu x) (rotate u hu y) = den x y := by
  change 1 + conj (u * x.1) * (u * y.1) = 1 + conj x.1 * y.1
  rw [map_mul]
  calc
    _ = 1 + (u * conj u) * (conj x.1 * y.1) := by ring
    _ = _ := by rw [Complex.mul_conj, hu, Complex.ofReal_one, one_mul]

theorem rotate_add (u : ℂ) (hu : Complex.normSq u = 1) (x y : Disk) :
    rotate u hu (add x y) = add (rotate u hu x) (rotate u hu y) := by
  apply Subtype.ext
  rw [add_val,rotate_den]
  change u * ((x.1+y.1)/den x y) = (u*x.1 + u*y.1)/den x y
  rw [← mul_add, mul_div_assoc]

theorem gyr_add (a b x y : Disk) :
    gyr a b (add x y) = add (gyr a b x) (gyr a b y) :=
  rotate_add _ _ _ _

theorem gyr_isometry (a b x y : Disk) :
    ‖(gyr a b x).1 - (gyr a b y).1‖ = ‖x.1 - y.1‖ := by
  have h : ‖phase a b‖ = 1 := by
    have he := Complex.sq_norm (phase a b)
    rw [phase_unit] at he
    nlinarith [norm_nonneg (phase a b)]
  rw [gyr_val,gyr_val,← mul_sub,norm_mul,h,one_mul]

theorem origin_add (x : Disk) : add origin x = x := by
  apply Subtype.ext
  simp [add_val,origin,den]

theorem add_origin (x : Disk) : add x origin = x := by
  apply Subtype.ext
  simp [add_val,origin,den]

theorem opposite_add (x : Disk) : add (opposite x) x = origin := by
  apply Subtype.ext
  simp [add_val,opposite,origin]

theorem add_opposite (x : Disk) : add x (opposite x) = origin := by
  apply Subtype.ext
  simp [add_val,opposite,origin]

theorem opposite_opposite (x : Disk) : opposite (opposite x) = x := by
  apply Subtype.ext
  simp only [opposite,neg_neg]

theorem gyrocommutative (x y : Disk) : add x y = gyr x y (add y x) := by
  apply Subtype.ext
  rw [add_val,gyr_val,add_val,phase]
  field_simp [den_ne x y, den_ne y x] <;> ring

private theorem den_add_left (x y z : Disk) :
    den (add x y) z = 1 + ((conj x.1 + conj y.1) / den y x) * z.1 := by
  change 1 + conj ((x.1 + y.1)/den x y) * z.1 = _
  rw [map_div₀,map_add,conjugate_den]

theorem gyroassociative (x y z : Disk) :
    add x (add y z) = add (add x y) (gyr x y z) := by
  apply Subtype.ext
  rw [add_val,add_val (add x y),div_eq_div_iff (den_ne x (add y z))
    (den_ne (add x y) (gyr x y z)),den_add_left,add_val,add_val,gyr_val,phase]
  change _ = _ * (1+conj x.1*((y.1+z.1)/den y z))
  field_simp [den_ne x y, den_ne y x, den_ne y z]
  unfold den
  ring

theorem phase_loop (x y : Disk) : phase (add x y) y = phase x y := by
  unfold phase
  rw [div_eq_div_iff (den_ne _ _) (den_ne _ _),den_add_left]
  change (1 + conj y.1 * ((x.1 + y.1) / den x y)) * _ = _
  field_simp [den_ne x y, den_ne y x]
  unfold den
  ring

theorem gyr_loop (x y : Disk) : gyr (add x y) y = gyr x y := by
  funext z
  apply Subtype.ext
  rw [gyr_val,phase_loop,gyr_val]

/-- The signed area factor of the two position vectors. -/
def area (x y : Disk) : ℝ := x.1.re*y.1.im - x.1.im*y.1.re

theorem phase_eq_one_iff (x y : Disk) : phase x y = 1 ↔ area x y = 0 := by
  rw [phase, div_eq_one_iff_eq (den_ne _ _), ← conjugate_den, Complex.conj_eq_iff_im]
  simp only [den, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.one_im, area, neg_mul, zero_add, sub_eq_add_neg]

theorem gyr_fixed_iff (x y z : Disk) :
    gyr x y z = z ↔ area x y = 0 ∨ z = origin := by
  rw [← phase_eq_one_iff]
  constructor
  · intro h
    have eq := congrArg Subtype.val h
    rw [gyr_val] at eq
    by_cases e : z.1 = 0
    · exact Or.inr (Subtype.ext e)
    · exact Or.inl (mul_right_cancel₀ e (eq.trans (one_mul _).symm))
  · intro h
    apply Subtype.ext
    rw [gyr_val]
    rcases h with he | rfl
    · rw [he, one_mul]
    · exact mul_zero _

theorem gyr_opposite (x z : Disk) : gyr (opposite x) x z = z := by
  apply (gyr_fixed_iff _ _ _).mpr
  left
  simp only [area, opposite, Complex.neg_re, Complex.neg_im]
  ring

theorem left_cancel_add (x y : Disk) : add (opposite x) (add x y) = y := by
  rw [gyroassociative, opposite_add, gyr_opposite, origin_add]

theorem add_left_cancel (x y : Disk) : add x (add (opposite x) y) = y := by
  have h := left_cancel_add (opposite x) y
  rw [opposite_opposite] at h
  exact h

def translation (x : Disk) : Disk ≃ Disk where
  toFun := add x
  invFun := add (opposite x)
  left_inv := left_cancel_add x
  right_inv := add_left_cancel x

theorem add_injective (x : Disk) : Function.Injective (add x) :=
  (translation x).injective

theorem right_gyroassociative (x y z : Disk) :
    add (add x y) z = add x (add y (gyr y x z)) := by
  rw [gyroassociative, gyr_inverse]

def coadd (x y : Disk) : Disk := add x (gyr x (opposite y) y)

theorem coadd_cancel (x y : Disk) : coadd (add x y) (opposite y) = x := by
  rw [coadd, opposite_opposite, gyr_loop, ← gyroassociative, add_opposite, add_origin]

theorem add_right_injective (y : Disk) : Function.Injective (fun x => add x y) := by
  intro x z h
  have e := congrArg (fun a => coadd a (opposite y)) h
  change coadd (add x y) (opposite y) = coadd (add z y) (opposite y) at e
  rw [coadd_cancel, coadd_cancel] at e
  exact e

/-- Exactly the usual collinear triples of the first two points,
together with the case of a zero last point, associate. -/
theorem associative_iff (x y z : Disk) :
    add x (add y z) = add (add x y) z ↔ area x y = 0 ∨ z = origin := by
  rw [gyroassociative, (add_injective _).eq_iff, gyr_fixed_iff]

theorem commute_iff (x y : Disk) : add x y = add y x ↔ area x y = 0 := by
  rw [gyrocommutative x y, gyr_fixed_iff]
  refine ⟨?_, Or.inl⟩
  rintro (h | h)
  · exact h
  · have he : x = opposite y := add_injective y (h.trans (add_opposite y).symm)
    rw [he]
    simp only [area,opposite,Complex.neg_re,Complex.neg_im]
    ring

def east : Disk := ⟨⟨1/2,0⟩, by norm_num [Complex.normSq_apply]⟩
def north : Disk := ⟨⟨0,1/2⟩, by norm_num [Complex.normSq_apply]⟩

theorem perpendicular_example :
    add east north ≠ add north east ∧
    add east (add north east) ≠ add (add east north) east := by
  have hn : area east north ≠ 0 := by norm_num [area,east,north]
  have he : east ≠ origin := by
    intro h
    have e := congrArg (fun p : Disk => p.1.re) h
    norm_num [east,origin] at e
  rw [Ne,commute_iff,Ne,associative_iff]
  exact ⟨hn,not_or_intro hn he⟩

theorem gyr_norm (x y z : Disk) : ‖(gyr x y z).1‖ = ‖z.1‖ := by
  have h := gyr_isometry x y z origin
  have g : gyr x y origin = origin := (gyr_fixed_iff _ _ _).mpr (Or.inr rfl)
  rw [g] at h
  simpa only [origin, sub_zero] using h

/-- The displacement transforms by a compensating rotation. -/
theorem translate_difference (a x y : Disk) :
    add (opposite (add a x)) (add a y) = gyr a x (add (opposite x) y) := by
  have h := gyroassociative a x (add (opposite x) y)
  rw [add_left_cancel] at h
  rw [h, left_cancel_add]

end

end Synergetics.Gyro
