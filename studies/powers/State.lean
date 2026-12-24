import Power
import Mathlib.Tactic.LinearCombination

namespace PowerGuide
variable {f : Real -> Real} {x k m n : Real}

-- The state chart does not need a target value or a solution formula.
theorem powerState (hy : 0 < f x) (hn : Ne n 1)
    (ode : HasDerivAt f (k * x ^ m * (f x) ^ n) x) :
    And (HasDerivAt (fun z => (f z) ^ (1 - n)) ((1 - n) * k * x ^ m) x)
      (((f x) ^ (1 - n)) ^ (1 / (1 - n)) = f x) := by
  refine And.intro ?_ (inverse hy (sub_ne_zero.mpr (Ne.symm hn)))
  have d := (derivative hy (1 - n)).comp x ode
  have cancel : (f x) ^ (1 - n - 1) * (f x) ^ n = 1 := by
    rw [<- Real.rpow_add hy, show 1 - n - 1 + n = 0 by ring, Real.rpow_zero]
  have eq : (1 - n) * (f x) ^ (1 - n - 1) * (k * x ^ m * (f x) ^ n) =
      (1 - n) * k * x ^ m := by
    linear_combination (1 - n) * k * x ^ m * cancel
  rw [eq] at d
  exact d

theorem logState (hy : 0 < f x) (ode : HasDerivAt f (k * x ^ m * f x) x) :
    And (HasDerivAt (fun z => Real.log (f z)) (k * x ^ m) x)
      (Real.exp (Real.log (f x)) = f x) := by
  have d := ode.log hy.ne'
  rw [show k * x ^ m * f x / f x = k * x ^ m by field_simp [hy.ne']] at d
  exact And.intro d (Real.exp_log hy)

#print axioms powerState
#print axioms logState
end PowerGuide
