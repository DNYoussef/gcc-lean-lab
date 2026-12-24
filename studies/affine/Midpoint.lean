import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/- Real arithmetic for state-independent polynomial forcing only.
   No claims about floating point, coordinate changes or the full model. -/
namespace AffineMidpoint

noncomputable def step (f : Real -> Real) (x y : Real) : Real :=
  (y - x) * f (x + (y - x) / 2)

noncomputable def primitive (a b x : Real) : Real := a * x ^ 2 / 2 + b * x

theorem affine_step (a b x y : Real) :
    step (fun t => a * t + b) x y = primitive a b y - primitive a b x := by
  unfold step primitive
  ring

-- Arbitrary consecutive nodes allow zero steps and reversals.
theorem affine_sum (a b : Real) (x : Nat -> Real) (n : Nat) :
    Finset.sum (Finset.range n) (fun i => step (fun t => a * t + b) (x i) (x (i + 1))) =
      primitive a b (x n) - primitive a b (x 0) := by
  simp only [affine_step]
  exact Finset.sum_range_sub (fun i => primitive a b (x i)) n

-- The signed defect for a quadratic is cubic in the signed step.
theorem quadratic_defect (c a b x y : Real) :
    (c * y ^ 3 / 3 + primitive a b y) - (c * x ^ 3 / 3 + primitive a b x) -
      step (fun t => c * t ^ 2 + a * t + b) x y = c * (y - x) ^ 3 / 12 := by
  unfold step primitive
  ring

theorem quadratic_inexact (c a b x y : Real) (hc : Ne c 0) (hxy : Ne y x) :
    Ne ((c * y ^ 3 / 3 + primitive a b y) - (c * x ^ 3 / 3 + primitive a b x))
      (step (fun t => c * t ^ 2 + a * t + b) x y) := by
  apply sub_ne_zero.mp
  rw [quadratic_defect]
  exact div_ne_zero (mul_ne_zero hc (pow_ne_zero 3 (sub_ne_zero.mpr hxy))) (by norm_num)

#print axioms affine_step
#print axioms affine_sum
#print axioms quadratic_defect
#print axioms quadratic_inexact

end AffineMidpoint
