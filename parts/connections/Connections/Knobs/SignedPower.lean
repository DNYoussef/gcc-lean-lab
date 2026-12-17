import GrossmanKatz.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Signed powers and what goes wrong at zero

Assume p > 0. GrossmanKatz.Scales gives the increasing bijection
sign(x) |x|^p, its inverse with exponent 1/p and its derivative off zero.
We join the half-line derivatives at zero for p >= 1. Above one the
slope there is zero. Below one there is no finite slope at zero: if there
were, composing with the inverse (exponent 1/p > 1, slope 0 at zero) would
give the identity function slope 0, not 1. Thus the slope is finite and
nonzero exactly off zero or for p = 1. Cubing adds the zero solution
to the transformed equation for y' = 1. We do not classify all solutions.
These are textbook arguments (standard; no source cited here).
-/

noncomputable section
namespace Connections.Knobs
open Set GK

variable {p : Real}

/-- At zero the usual derivative formula extends to all exponents at least one. -/
theorem signed_deriv (hp : 1 <= p) :
    HasDerivAt (signedPow p) (p * abs (0 : Real) ^ (p - 1)) 0 := by
  have hn := (zero_lt_one.trans_le hp).ne'
  have h : Ne (0 : Real) 0 \/ 1 <= p := Or.inr hp
  have right : HasDerivWithinAt (signedPow p) (p * abs (0 : Real) ^ (p - 1)) (Ici 0) 0 := by
    rw [abs_zero]
    exact (Real.hasDerivAt_rpow_const h).hasDerivWithinAt.congr_of_mem
      (fun _ hu => signedPow_of_nonneg p hu) (mem_Ici.mpr le_rfl)
  -- Reflect both input and output on the left, cancelling the two signs.
  have left : HasDerivWithinAt (signedPow p) (p * abs (0 : Real) ^ (p - 1)) (Iic 0) 0 := by
    have hd := ((Real.hasDerivAt_rpow_const h).comp_of_eq 0 (hasDerivAt_id' (0 : Real)).neg
      (by simp)).neg
    simp only [mul_neg, mul_one, neg_neg, Function.comp_def] at hd
    rw [abs_zero]
    apply hd.hasDerivWithinAt.congr_of_mem _ (mem_Iic.mpr le_rfl)
    intro u hu
    change signedPow p u = -((-u) ^ p)
    rw [<- signedPow_of_nonneg p (neg_nonneg.mpr hu), signedPow_neg hn, neg_neg]
  exact (left.union right).hasDerivAt (by simp)

/-- Above exponent one the derivative at zero vanishes. -/
theorem signed_flat (hp : 1 < p) : HasDerivAt (signedPow p) 0 0 := by
  simpa [Real.zero_rpow (sub_pos.mpr hp).ne'] using
    signed_deriv hp.le

/-- Below exponent one no finite derivative exists at zero. -/
theorem signed_steep (hp : 0 < p) (h : p < 1) :
    Not (DifferentiableAt Real (signedPow p) 0) := by
  intro hd
  -- Otherwise the identity would have derivative zero by composition.
  have hf := signed_flat (one_lt_one_div hp h)
  have he : signedPow p 0 = 0 := signedPow_zero hp.ne'
  have hf : HasDerivAt (signedPow (1 / p)) 0 (signedPow p 0) := by rw [he]; exact hf
  have hc := hf.comp 0 hd.hasDerivAt
  simp only [Function.comp_def, one_div, signedPow_leftInverse hp.ne' _, zero_mul] at hc
  exact zero_ne_one (hc.unique (hasDerivAt_id' 0))

/-- A finite nonzero derivative exists exactly away from zero or at exponent one. -/
theorem signed_regular (hp : 0 < p) (x : Real) :
    Iff (exists d, HasDerivAt (signedPow p) d x /\ Ne d 0) (Ne x 0 \/ p = 1) := by
  constructor
  . intro he
    cases he with
    | intro d pair =>
      have hd := pair.1
      have hn := pair.2
      by_cases hx : x = 0
      . subst x
        rcases lt_trichotomy p 1 with h | h | h
        . exact False.elim (signed_steep hp h hd.differentiableAt)
        . exact Or.inr h
        . exact False.elim (hn (hd.unique (signed_flat h)))
      exact Or.inl hx
  . rintro (h | rfl)
    . exact Exists.intro _ (And.intro (hasDerivAt_signedPow p h)
        (mul_pos hp (Real.rpow_pos_of_pos (abs_pos.mpr h) _)).ne')
    . have e : signedPow 1 = fun x => x := by
        funext u
        simp [signedPow]
      rw [e]
      exact Exists.intro 1 (And.intro (hasDerivAt_id' x) one_ne_zero)

/-- For y' = 1 and z = signedPow 3 y, the zero path solves z' = b'(b^-1(z)) * 1
because b'(0) = 0. The decoded zero path fails y' = 1 at every time. -/
theorem cubic_extra_solution (t : Real) :
    HasDerivAt (fun _ : Real => (0 : Real))
      (deriv (signedPow 3) (signedPow (1 / 3) 0) * 1) t /\
    Not (HasDerivAt (fun _ : Real => signedPow (1 / 3) 0) 1 t) := by
  have hz : signedPow (1 / 3) 0 = 0 := signedPow_zero (by norm_num)
  rw [hz, (signed_flat (show (1 : Real) < 3 by norm_num)).deriv, zero_mul]
  have hc := hasDerivAt_const t (0 : Real)
  exact And.intro hc (fun h => zero_ne_one (hc.unique h))

end Connections.Knobs
