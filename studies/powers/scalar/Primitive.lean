import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace ScalarPrimitive
noncomputable section

-- This formula works for negative as well as positive transformed slopes.
private theorem recover (v : Real) :
    ((v^5)^4)^((1:Real)/5) = v^4 := by
  have hp : 0 <= v^4 := by positivity
  rw [show (v^5)^4 = (v^4)^5 by ring, <- Real.rpow_natCast_mul hp]
  norm_num

variable {F phi g : Real -> Real} {a b c y : Real}

-- The affine identity is needed near y only, on values taken by phi.
-- No derivative of g or inverse for phi is assumed.
theorem primitive (hp : DifferentiableAt Real phi y)
    (link : deriv phi y * F y = g (phi y))
    (hF : Ne (F y) 0) (hg : Ne (g (phi y)) 0) (ha : Ne a 0)
    (aff : Filter.EventuallyEq (nhds y) (fun z => g (phi z)^5)
      (fun z => a * phi z + b)) :
    HasDerivAt (fun z => 5/(4*a) * g (phi z)^4) (1 / F y) y := by
  have atY : g (phi y)^5 = a * phi y + b := aff.eq_of_nhds
  have nn : Ne ((a * phi y + b)^4) 0 := by
    rw [<- atY]
    exact pow_ne_zero _ (pow_ne_zero _ hg)
  have near : Filter.EventuallyEq (nhds y) (fun z => 5/(4*a) * g (phi z)^4)
      (fun z => 5/(4*a) * ((a * phi z + b)^4)^((1:Real)/5)) := by
    apply Filter.Eventually.mono aff
    intro z hz
    change g (phi z)^5 = a * phi z + b at hz
    change 5/(4*a) * g (phi z)^4 = 5/(4*a) * ((a * phi z + b)^4)^((1:Real)/5)
    rw [<- hz, recover]
  have power := (((hp.hasDerivAt.const_mul a).add_const b).fun_pow 4)
  have d := (power.rpow_const (p := (1:Real)/5) (Or.inl nn)).const_mul (5/(4*a))
  apply HasDerivAt.congr_of_eventuallyEq _ near
  convert d using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  rw [Real.rpow_sub_one nn, <- atY, recover]
  have scale : deriv phi y = g (phi y) / F y := (eq_div_iff hF).mpr link
  rw [scale]
  field_simp

-- At a constant transformed slope c the primitive is simply phi divided by c.
theorem constant (hp : DifferentiableAt Real phi y)
    (link : deriv phi y * F y = c) (hc : Ne c 0) (hF : Ne (F y) 0) :
    HasDerivAt (fun z => phi z / c) (1 / F y) y := by
  have scale : deriv phi y = c / F y := (eq_div_iff hF).mpr link
  convert hp.hasDerivAt.div_const c using 1
  rw [scale]
  field_simp

end
end ScalarPrimitive

#print axioms ScalarPrimitive.primitive
#print axioms ScalarPrimitive.constant
