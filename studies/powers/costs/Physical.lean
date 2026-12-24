import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace B109Physical
noncomputable section

-- No numerical step or reference value is used in these assumptions.
theorem straight (y : Real -> Real) (x : Real) (hp : 0 < y x)
    (hd : HasDerivAt y (y x ^ ((-3:Real)/5) / 8) x) :
    HasDerivAt (fun t => y t ^ ((8:Real)/5)) (1/5) x := by
  have h := hd.rpow_const (p := (8:Real)/5) (Or.inl (ne_of_gt hp))
  have cancel : y x ^ ((-3:Real)/5) * y x ^ ((8:Real)/5 - 1) = 1 := by
    rw [<- Real.rpow_add hp, show (-3:Real)/5 + (8/5-1) = 0 by norm_num, Real.rpow_zero]
  convert h using 1
  linarith

theorem endpoint (y : Real -> Real) (hinit : y 1 = 1)
    (hc : ContinuousOn y (Set.Icc 1 (3/2)))
    (hp : forall x, 1 <= x -> x <= 3/2 -> 0 < y x)
    (hd : forall x, 1 < x -> x < 3/2 -> HasDerivAt y (y x ^ ((-3:Real)/5) / 8) x) :
    y (3/2) = ((11:Real)/10)^((5:Real)/8) := by
  have hw := hc.rpow_const (p := (8:Real)/5)
    (fun x hx => Or.inl (ne_of_gt (hp x hx.1 hx.2)))
  have hm := exists_hasDerivAt_eq_slope
    (fun t => y t ^ ((8:Real)/5)) (fun _ => (1:Real)/5)
    (by norm_num : (1:Real) < 3/2) hw
    (fun x hx => straight y x (hp x hx.1.le hx.2.le) (hd x hx.1 hx.2))
  have slope := hm.choose_spec.2
  change (1:Real)/5 = (y (3/2) ^ ((8:Real)/5) - y 1 ^ ((8:Real)/5)) / (3/2-1) at slope
  rw [hinit, Real.one_rpow, eq_div_iff (by norm_num : Ne ((3:Real)/2-1) 0)] at slope
  have last : y (3/2) ^ ((8:Real)/5) = 11/10 := by linarith only [slope]
  rw [<- last, <- Real.rpow_mul (hp (3/2) (by norm_num) le_rfl).le,
      show (8:Real)/5 * (5/8) = 1 by norm_num, Real.rpow_one]

-- Verify a concrete positive solution so the endpoint statement is nonvacuous.
def curve (x : Real) : Real := (1 + (x-1)/5)^((5:Real)/8)

theorem witness :
    curve 1 = 1 /\ ContinuousOn curve (Set.Icc 1 (3/2)) /\
    (forall x : Real, 1 <= x -> x <= 3/2 -> 0 < curve x) /\
    (forall x : Real, 1 < x -> x < 3/2 ->
      HasDerivAt curve (curve x ^ ((-3:Real)/5) / 8) x) := by
  have base : forall x : Real, 1 <= x -> 0 < 1 + (x-1)/5 := by
    intro x hx
    linarith
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  case refine_1 => norm_num [curve]
  case refine_2 =>
    have hc : Continuous (fun t : Real => 1 + (t-1)/5) :=
      continuous_const.add ((continuous_id.sub continuous_const).div_const _)
    exact hc.continuousOn.rpow_const (fun t ht => Or.inl (ne_of_gt (base t ht.1)))
  case refine_3 => exact fun x hx _ => Real.rpow_pos_of_pos (base x hx) _
  case refine_4 =>
    intro x hx _
    have pos := base x hx.le
    have hd : HasDerivAt (fun t : Real => 1 + (t-1)/5) (1/5) x :=
      (((hasDerivAt_id' x).sub_const 1).div_const 5).const_add 1
    have hp := hd.rpow_const (p := (5:Real)/8) (Or.inl (ne_of_gt pos))
    unfold curve
    rw [<- Real.rpow_mul pos.le,
      show (5:Real)/8 * (-3/5) = 5/8-1 by norm_num]
    convert hp using 1
    ring

end
end B109Physical

#print axioms B109Physical.straight
#print axioms B109Physical.endpoint
#print axioms B109Physical.witness
