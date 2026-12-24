import VariableCap

/- The constrained unit wall is solved at one nonconstant cap.
   The slope is continuous. No second derivative at the switch is asserted. -/
noncomputable section
namespace Warp.Capped
open Set MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1500000

def ramp (t : Real) := (16/5)*(t-1)
def best (t : Real) := - min (ramp t) ((18/5)/(max 1 t)^2)
def wallAt (t : Real) := 1 + intervalIntegral best 1 t volume

theorem regular : Continuous best := by
  have top : Continuous ramp :=
    continuous_const.mul (continuous_id.sub continuous_const)
  exact (top.inf (continuous_const.div ((continuous_const.sup continuous_id).pow 2)
    (fun r => pow_ne_zero _ (lt_of_lt_of_le zero_lt_one (le_max_left 1 r)).ne'))).neg

theorem early {t : Real} (ha : 1 <= t) (hb : t <= 3/2) :
    best t = -(16/5)*(t-1) := by
  have ht : 0 < t := by linarith
  have h : ramp t <= 18/5/t^2 := by
    unfold ramp
    field_simp
    nlinarith only [mul_nonneg (show 0 <= 3-2*t by linarith)
      (show 0 <= 4*t^2+2*t+3 by positivity)]
  unfold best
  rw [max_eq_right ha,min_eq_left h,neg_mul]
  rfl

theorem late {t : Real} (ha : 3/2 <= t) :
    best t = -(18/5/t^2) := by
  have ht : 0 < t := by linarith
  have h : 18/5/t^2 <= ramp t := by
    unfold ramp
    field_simp
    nlinarith only [mul_nonneg (show 0 <= 2*t-3 by linarith)
      (show 0 <= 4*t^2+2*t+3 by positivity)]
  unfold best
  rw [max_eq_right (show 1 <= t by linarith),min_eq_right h]

theorem normalized : intervalIntegral best 1 2 volume = -1 := by
  have i (x y : Real) : IntervalIntegrable best volume x y := regular.intervalIntegrable x y
  have l : intervalIntegral best 1 (3/2) volume =
      -(8/5)*((3/2-1)^2) - (-(8/5)*((1-1)^2)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -(8/5)*(x-1)^2) _ (i _ _)
    intro t ht
    rw [uIcc_of_le (by norm_num : (1:Real) <= 3/2)] at ht
    rw [early ht.1 ht.2]
    apply ((((hasDerivAt_id' t).sub_const 1).pow 2).const_mul (-(8/5))).congr_deriv
    ring
  have u : intervalIntegral best (3/2) 2 volume = (18/5)/2 - (18/5)/(3/2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => (18/5)/x) _ (i _ _)
    intro t ht
    rw [uIcc_of_le (by norm_num : (3/2:Real) <= 2)] at ht
    have pos := lt_of_lt_of_le (by norm_num : (0:Real) < 3/2) ht.1
    rw [late ht.1]
    apply ((hasDerivAt_const t (18/5)).div (hasDerivAt_id' t) pos.ne').congr_deriv
    ring
  rw [<- intervalIntegral.integral_add_adjacent_intervals (i 1 (3/2)) (i _ 2), l,u]
  norm_num

theorem realized : Wall 1 2 wallAt best := by
  refine And.intro (by simp [wallAt]) (And.intro (by simp [wallAt,normalized])
    (And.intro regular.continuousOn ?_))
  intro t _
  exact (intervalIntegral.integral_hasDerivAt_right (regular.intervalIntegrable 1 t)
    (regular.stronglyMeasurableAtFilter _ _) regular.continuousAt).const_add 1
end Warp.Capped
#print axioms Warp.Capped.realized
