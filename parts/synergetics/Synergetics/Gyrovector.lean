import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Möbius gyroaddition on the open complex disk

The curvature scale is one. Points carry a proof of strict membership.
All operations on points preserve this invariant. The compensating rotation multiplies by
the conjugate of the denominator divided by the denominator. Its angle is minus twice the
argument of that denominator, modulo a full turn.

The compensating rotation multiplies by a complex number of modulus
one, a ratio of conjugate denominators. This formula stays defined
even for opposite inputs, when dividing one sum by the reversed sum
would give zero over zero. See [Ungar2008], equations (2) and (4)-(11).
For cancellation on the right, `coadd_cancel` uses the loop law as
in [Ungar2012], author copy p. 13, equations (43)-(46).

Why can ordinary associativity still hold for some inputs? A rotation
fixes a nonzero point only if it is the identity. The denominator is
real exactly when the two position vectors have zero signed area.
Thus `associative_iff` includes a zero third point as a separate case.
For `commute_iff` a zero sum already forces opposite inputs. The
isometry statement concerns rotations and ordinary Euclidean distance.

References
[Ungar2008] Abraham A. Ungar.
From Mobius to Gyrogroups.
American Mathematical Monthly 115, 138-144, 2008. doi:10.1080/00029890.2008.11920506

[Ungar2012] Abraham Albert Ungar.
Mobius Transformation and Einstein Velocity Addition in the Hyperbolic Geometry of Bolyai and
Lobachevsky.
Nonlinear Analysis, Springer, pp. 721-770, 2012. doi:10.1007/978-1-4614-3498-6_41
-/
set_option autoImplicit false
namespace Synergetics.Gyro

open ComplexConjugate
noncomputable section

/-- The open unit disk in the complex plane. -/
abbrev Disk := {z : ℂ // Complex.normSq z < 1}

/-- The usual radius bound follows since the complex norm is nonnegative. -/
theorem disk_norm (x : Disk) : ‖x.1‖ < 1 :=
  (sq_lt_one_iff₀ (norm_nonneg _)).mp ((Complex.sq_norm x.1).symm ▸ x.2)

/-- The center has squared norm zero and will act as the identity. -/
def origin : Disk := ⟨0, by simp⟩

/-- Negation preserves the squared norm and will give a two-sided inverse. -/
def opposite (x : Disk) : Disk := ⟨-x.1, by rw [Complex.normSq_neg]; exact x.2⟩

/-- The denominator of the disk sum uses the conjugate of the first argument only. -/
def den (x y : Disk) : ℂ := 1 + conj x.1 * y.1

/-- Complex conjugation swaps the arguments of the denominator. -/
theorem conjugate_den (x y : Disk) : conj (den x y) = den y x := by
  simp only [den, map_add, map_one, map_mul, Complex.conj_conj, mul_comm]

/-- Denominator minus numerator in squared norm factors into the two
positive margins to the unit circle. -/
theorem norm_gap (x y : Disk) :
    Complex.normSq (den x y) - Complex.normSq (x.1 + y.1) =
    (1-Complex.normSq x.1) * (1-Complex.normSq y.1) := by
  -- Expanding the real and imaginary parts leaves the same mixed term on each side of the subtraction.
  simp only [den, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

/-- Both points lie strictly inside the disk, so the product of the margins is positive. -/
private theorem norm_gap_pos (x y : Disk) :
    Complex.normSq (x.1 + y.1) < Complex.normSq (den x y) :=
  sub_pos.mp ((norm_gap x y).symm ▸ mul_pos (sub_pos.mpr x.2) (sub_pos.mpr y.2))

/-- The denominator has squared norm greater than a nonnegative number. -/
theorem den_pos (x y : Disk) : 0 < Complex.normSq (den x y) :=
  lt_of_le_of_lt (Complex.normSq_nonneg _) (norm_gap_pos x y)

/-- A positive squared norm rules out a zero denominator in all later divisions. -/
theorem den_ne (x y : Disk) : den x y ≠ 0 := by
  intro h
  have hpos := den_pos x y
  simp [h] at hpos

/-- The numerator has smaller squared norm than the denominator, putting the quotient inside the disk.
-/
theorem mobius_closed (x y : Disk) : Complex.normSq ((x.1 + y.1) / den x y) < 1 := by
  rw [Complex.normSq_div, div_lt_one (den_pos x y)]
  exact norm_gap_pos x y

/-- Möbius addition of two points. -/
def add (x y : Disk) : Disk := ⟨(x.1+y.1)/den x y, mobius_closed x y⟩

/-- The complex coordinate of the disk sum is the defining fraction. -/
theorem add_val (x y : Disk) : (add x y).1 = (x.1+y.1)/den x y := rfl

/-- Unit complex number representing the gyration. -/
def phase (x y : Disk) : ℂ := den y x / den x y

/-- Interchanging the parameters takes the reciprocal, since neither denominator vanishes. -/
theorem phase_rev (x y : Disk) : phase y x * phase x y = 1 := by
  unfold phase
  field_simp [den_ne x y, den_ne y x]

/-- Conjugating both factors of the ratio reverses their order. -/
theorem conjugate_phase (x y : Disk) : conj (phase x y) = phase y x := by
  rw [phase, map_div₀, conjugate_den, conjugate_den, phase]

/-- The phase times its conjugate is one, so multiplication by it preserves lengths. -/
theorem phase_unit (x y : Disk) : Complex.normSq (phase x y) = 1 := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj, conjugate_phase, phase_rev, Complex.ofReal_one]

/-- Multiply by any unit complex number. The squared norm stays below one. -/
def rotate (u : ℂ) (hu : Complex.normSq u = 1) (x : Disk) : Disk :=
  ⟨u * x.1, by rw [Complex.normSq_mul, hu, one_mul]; exact x.2⟩

/-- The gyration of two points is rotation by their denominator ratio. -/
def gyr (x y : Disk) : Disk → Disk := rotate (phase x y) (phase_unit x y)

/-- In complex coordinates the gyration acts by multiplication by the phase. -/
theorem gyr_val (x y z : Disk) : (gyr x y z).1 = phase x y * z.1 := rfl

/-- Applying the reversed gyration cancels the two phases. -/
theorem gyr_inverse (x y z : Disk) : gyr y x (gyr x y z) = z := by
  apply Subtype.ext
  rw [gyr_val, gyr_val, ← mul_assoc, phase_rev, one_mul]

/-- Gyrations are permutations of the whole open disk. -/
def gyrEquiv (x y : Disk) : Disk ≃ Disk where
  toFun := gyr x y
  invFun := gyr y x
  left_inv := gyr_inverse x y
  right_inv := gyr_inverse y x

/-- A common rotation changes neither the product of conjugate times input nor the denominator. -/
theorem rotate_den (u : ℂ) (hu : Complex.normSq u = 1) (x y : Disk) :
    den (rotate u hu x) (rotate u hu y) = den x y := by
  change 1 + conj (u * x.1) * (u * y.1) = 1 + conj x.1 * y.1
  rw [map_mul]
  -- Gather the factor and its conjugate. Their product is the squared norm, which is one.
  calc
    _ = 1 + (u * conj u) * (conj x.1 * y.1) := by ring
    _ = _ := by rw [Complex.mul_conj, hu, Complex.ofReal_one, one_mul]

/-- A common rotation multiplies the numerator once while leaving the denominator fixed. -/
theorem rotate_add (u : ℂ) (hu : Complex.normSq u = 1) (x y : Disk) :
    rotate u hu (add x y) = add (rotate u hu x) (rotate u hu y) := by
  apply Subtype.ext
  -- The denominator is invariant. Distribute the remaining scalar over the two numerator terms.
  rw [add_val,rotate_den]
  change u * ((x.1+y.1)/den x y) = (u*x.1 + u*y.1)/den x y
  rw [← mul_add, mul_div_assoc]

/-- Gyrations respect addition because they are rotations of the whole disk. -/
theorem gyr_add (a b x y : Disk) :
    gyr a b (add x y) = add (gyr a b x) (gyr a b y) :=
  rotate_add _ _ _ _

/-- Multiplying the difference by a unit complex number preserves ordinary distance. -/
theorem gyr_isometry (a b x y : Disk) :
    ‖(gyr a b x).1 - (gyr a b y).1‖ = ‖x.1 - y.1‖ := by
  -- Recover norm one from the squared norm using nonnegativity.
  have h : ‖phase a b‖ = 1 := by
    have he := Complex.sq_norm (phase a b)
    rw [phase_unit] at he
    nlinarith [norm_nonneg (phase a b)]
  -- Factor the common phase out of the difference and multiply norms.
  rw [gyr_val,gyr_val,← mul_sub,norm_mul,h,one_mul]

/-- Putting zero on the left leaves the other input over a denominator of one. -/
theorem origin_add (x : Disk) : add origin x = x := by
  apply Subtype.ext
  simp [add_val,origin,den]

/-- Putting zero on the right gives the same identity. -/
theorem add_origin (x : Disk) : add x origin = x := by
  apply Subtype.ext
  simp [add_val,origin,den]

/-- On the left, the opposite point cancels the numerator. -/
theorem opposite_add (x : Disk) : add (opposite x) x = origin := by
  apply Subtype.ext
  simp [add_val,opposite,origin]

/-- On the right, the opposite point also gives the center. -/
theorem add_opposite (x : Disk) : add x (opposite x) = origin := by
  apply Subtype.ext
  simp [add_val,opposite,origin]

/-- Two negations restore the initial point. -/
theorem opposite_opposite (x : Disk) : opposite (opposite x) = x := by
  apply Subtype.ext
  simp only [opposite,neg_neg]

/-- To reverse the summands, compensate for the change of denominator by the phase. -/
theorem gyrocommutative (x y : Disk) : add x y = gyr x y (add y x) := by
  apply Subtype.ext
  rw [add_val,gyr_val,add_val,phase]
  -- The numerator is symmetric. The ratio of denominators cancels after multiplication.
  field_simp [den_ne x y, den_ne y x] <;> ring

/-- Conjugating a sum reverses its denominator order in the outer fraction. -/
private theorem den_add_left (x y z : Disk) :
    den (add x y) z = 1 + ((conj x.1 + conj y.1) / den y x) * z.1 := by
  change 1 + conj ((x.1 + y.1)/den x y) * z.1 = _
  rw [map_div₀,map_add,conjugate_den]

/-- Regrouping the first two inputs requires rotating the third by their gyration. -/
theorem gyroassociative (x y z : Disk) :
    add x (add y z) = add (add x y) (gyr x y z) := by
  apply Subtype.ext
  -- Cross-multiply the two outer denominators, which are nonzero by disk membership.
  rw [add_val,add_val (add x y),div_eq_div_iff (den_ne x (add y z))
    (den_ne (add x y) (gyr x y z)),den_add_left,add_val,add_val,gyr_val,phase]
  change _ = _ * (1+conj x.1*((y.1+z.1)/den y z))
  -- Clear the remaining factors. The phase supplies precisely the reversed inner denominator.
  field_simp [den_ne x y, den_ne y x, den_ne y z]
  unfold den
  ring

/-- Adding the second point into the first leaves their compensating ratio unchanged. -/
theorem phase_loop (x y : Disk) : phase (add x y) y = phase x y := by
  unfold phase
  -- Compare the two ratios by cross-multiplication before expanding the inner sum.
  rw [div_eq_div_iff (den_ne _ _) (den_ne _ _),den_add_left]
  change (1 + conj y.1 * ((x.1 + y.1) / den x y)) * _ = _
  -- Both sides reduce to the same polynomial after clearing the two nonzero denominators.
  field_simp [den_ne x y, den_ne y x]
  unfold den
  ring

/-- Since the phases agree, the corresponding rotations agree at every point. -/
theorem gyr_loop (x y : Disk) : gyr (add x y) y = gyr x y := by
  funext z
  apply Subtype.ext
  rw [gyr_val,phase_loop,gyr_val]

/-- The signed area factor of the two position vectors. -/
def area (x y : Disk) : ℝ := x.1.re*y.1.im - x.1.im*y.1.re

/-- The phase is one exactly when the two position vectors and the origin are collinear. -/
theorem phase_eq_one_iff (x y : Disk) : phase x y = 1 ↔ area x y = 0 := by
  -- A denominator equals its conjugate exactly when its imaginary part, the signed area, is zero.
  rw [phase, div_eq_one_iff_eq (den_ne _ _), ← conjugate_den, Complex.conj_eq_iff_im]
  simp only [den, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.one_im, area, neg_mul, zero_add, sub_eq_add_neg]

/-- The origin is always fixed. Any other fixed point forces zero signed area. -/
theorem gyr_fixed_iff (x y z : Disk) :
    gyr x y z = z ↔ area x y = 0 ∨ z = origin := by
  rw [← phase_eq_one_iff]
  constructor
  · intro h
    -- A nonzero fixed coordinate cancels from both sides of the multiplication identity.
    have eq := congrArg Subtype.val h
    rw [gyr_val] at eq
    by_cases e : z.1 = 0
    · exact Or.inr (Subtype.ext e)
    · exact Or.inl (mul_right_cancel₀ e (eq.trans (one_mul _).symm))
  · intro h
    -- Conversely either multiplication by one or multiplication of zero leaves the coordinate
    -- unchanged.
    apply Subtype.ext
    rw [gyr_val]
    rcases h with he | rfl
    · rw [he, one_mul]
    · exact mul_zero _

/-- Opposite position vectors have zero signed area, so their turn fixes the whole disk. -/
theorem gyr_opposite (x z : Disk) : gyr (opposite x) x z = z := by
  -- Expand the determinant of a vector and its negative. The products cancel.
  apply (gyr_fixed_iff _ _ _).mpr
  left
  simp only [area, opposite, Complex.neg_re, Complex.neg_im]
  ring

/-- Reassociate opposite left summands. Their turn is trivial and their sum is the origin. -/
theorem left_cancel_add (x y : Disk) : add (opposite x) (add x y) = y := by
  rw [gyroassociative, opposite_add, gyr_opposite, origin_add]

/-- The inverse order follows by negating the first input twice. -/
theorem add_left_cancel (x y : Disk) : add x (add (opposite x) y) = y := by
  have h := left_cancel_add (opposite x) y
  rw [opposite_opposite] at h
  exact h

/-- Left addition is a permutation with inverse given by adding the opposite on the left. -/
def translation (x : Disk) : Disk ≃ Disk where
  toFun := add x
  invFun := add (opposite x)
  left_inv := left_cancel_add x
  right_inv := add_left_cancel x

/-- Cancel a common left summand using the inverse translation. -/
theorem add_injective (x : Disk) : Function.Injective (add x) :=
  (translation x).injective

/-- To move the parentheses right, use the inverse of the correcting rotation. -/
theorem right_gyroassociative (x y z : Disk) :
    add (add x y) z = add x (add y (gyr y x z)) := by
  rw [gyroassociative, gyr_inverse]

/-- Coaddition turns the second input before adding it, to solve for an unknown left summand. -/
def coadd (x y : Disk) : Disk := add x (gyr x (opposite y) y)

/-- Undo a right summand by coadding its opposite. The loop identity supplies the needed phase. -/
theorem coadd_cancel (x y : Disk) : coadd (add x y) (opposite y) = x := by
  rw [coadd, opposite_opposite, gyr_loop, ← gyroassociative, add_opposite, add_origin]

/-- A common right summand cancels by applying the same coaddition to both sides. -/
theorem add_right_injective (y : Disk) : Function.Injective (fun x => add x y) := by
  intro x z h
  -- Coadd the opposite to recover each unknown left input.
  have e := congrArg (fun a => coadd a (opposite y)) h
  change coadd (add x y) (opposite y) = coadd (add z y) (opposite y) at e
  rw [coadd_cancel, coadd_cancel] at e
  exact e

/-- Ordinary associativity holds exactly when the origin and the first two points are
collinear, or the third point is the origin. -/
theorem associative_iff (x y z : Disk) :
    add x (add y z) = add (add x y) z ↔ area x y = 0 ∨ z = origin := by
  -- Cancel the common left translation after reassociating. Only the fixed-point test remains.
  rw [gyroassociative, (add_injective _).eq_iff, gyr_fixed_iff]

/-- The summands commute exactly when their position vectors have zero signed area. -/
theorem commute_iff (x y : Disk) : add x y = add y x ↔ area x y = 0 := by
  -- The reversed sum must be a fixed point. Zero area is already sufficient.
  rw [gyrocommutative x y, gyr_fixed_iff]
  refine ⟨?_, Or.inl⟩
  rintro (h | h)
  · exact h
  -- If the reversed sum is zero, cancel the left input to see the other is its opposite.
  · have he : x = opposite y := add_injective y (h.trans (add_opposite y).symm)
    rw [he]
    simp only [area,opposite,Complex.neg_re,Complex.neg_im]
    ring

/-- A point halfway out along the positive real axis. -/
def east : Disk := ⟨⟨1/2,0⟩, by norm_num [Complex.normSq_apply]⟩
/-- The corresponding point on the positive imaginary axis. -/
def north : Disk := ⟨⟨0,1/2⟩, by norm_num [Complex.normSq_apply]⟩

/-- Two perpendicular radii give concrete failures of commutation and ordinary associativity. -/
theorem perpendicular_example :
    add east north ≠ add north east ∧
    add east (add north east) ≠ add (add east north) east := by
  -- Their signed area is one quarter and the third input has nonzero real part.
  have hn : area east north ≠ 0 := by norm_num [area,east,north]
  have he : east ≠ origin := by
    intro h
    have e := congrArg (fun p : Disk => p.1.re) h
    norm_num [east,origin] at e
  -- These facts rule out both exceptional cases for associativity and the sole one for commutation.
  rw [Ne,commute_iff,Ne,associative_iff]
  exact ⟨hn,not_or_intro hn he⟩

/-- Apply distance preservation with the center as the second point. -/
theorem gyr_norm (x y z : Disk) : ‖(gyr x y z).1‖ = ‖z.1‖ := by
  -- The gyration fixes the center, so distance to the center is radius.
  have h := gyr_isometry x y z origin
  have g : gyr x y origin = origin := (gyr_fixed_iff _ _ _).mpr (Or.inr rfl)
  rw [g] at h
  simpa only [origin, sub_zero] using h

/-- The displacement transforms by a compensating rotation. -/
theorem translate_difference (a x y : Disk) :
    add (opposite (add a x)) (add a y) = gyr a x (add (opposite x) y) := by
  -- Reassociate the translated displacement. The inner opposite cancels, then the outer one does.
  have h := gyroassociative a x (add (opposite x) y)
  rw [add_left_cancel] at h
  rw [h, left_cancel_add]

end

end Synergetics.Gyro
