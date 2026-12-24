import Ramp

noncomputable section
namespace Warp.Capped
open Set MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem ramp_cost : action 1 2 best = 1114/375 := by
  let e := fun t => t^2*(best t)^2
  have hc : Continuous e := (continuous_id.pow 2).mul (regular.pow 2)
  let p := fun x : Real => (16/5)^2*((x^5)/5 - x^4/2 + x^3/3)
  have l : intervalIntegral e 1 (3/2) volume = p (3/2) - p 1 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := p) _ (hc.intervalIntegrable _ _)
    intro t ht
    rw [uIcc_of_le (by norm_num : (1:Real) <= 3/2)] at ht
    have d := hasDerivAt_id' t
    have dp := ((((d.pow 5).div_const 5).fun_sub ((d.pow 4).div_const 2)).fun_add
      ((d.pow 3).div_const 3)).const_mul ((16/5)^2)
    apply dp.congr_deriv
    unfold e
    rw [early ht.1 ht.2]
    ring
  let q := fun x : Real => -((18/5)^2)/x
  have u : intervalIntegral e (3/2) 2 volume = q 2 - q (3/2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := q) _ (hc.intervalIntegrable _ _)
    intro t ht
    rw [uIcc_of_le (by norm_num : (3/2:Real) <= 2)] at ht
    have pos := lt_of_lt_of_le (by norm_num : (0:Real) < 3/2) ht.1
    apply ((hasDerivAt_const t (-((18/5)^2))).div (hasDerivAt_id' t) pos.ne').congr_deriv
    unfold e
    rw [late ht.1]
    field_simp
    ring
  change intervalIntegral e 1 2 volume = _
  rw [<- intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 1 (3/2)) (hc.intervalIntegrable _ 2),l,u]
  norm_num [p,q]

theorem best_capped (t : Real) : -ramp t <= best t :=
  neg_le_neg (min_le_left _ _)

theorem ramp_bound {f d : Real -> Real} (w : Wall 1 2 f d)
    (cap : forall r, Membership.mem (Icc 1 2) r -> -ramp r <= d r) :
    1114/375 + action 1 2 (fun t => d t - best t) <= action 1 2 d := by
  rw [<- ramp_cost]
  apply projection (by norm_num) (by norm_num) w regular.continuousOn
    normalized cap (c := 18/5)
  intro t ht
  unfold best slopeFor
  rw [max_eq_right ht.1]

theorem minimum {f d : Real -> Real} (w : Wall 1 2 f d)
    (cap : forall r, Membership.mem (Icc 1 2) r -> -ramp r <= d r) :
    1114/375 <= action 1 2 d := by
  have pos : 0 <= action 1 2 (fun t => d t-best t) := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t _
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  exact (le_add_of_nonneg_right pos).trans (ramp_bound w cap)
end Warp.Capped

#print axioms Warp.Capped.ramp_bound
#print axioms Warp.Capped.minimum
#print axioms Warp.Capped.best_capped
#print axioms Warp.Capped.ramp_cost
