import Transport
import TimePowers
import ChangedState

namespace Coordinates
noncomputable section

theorem positiveH (p : Real) (hp : Ne p 0) : 0 < TimePowers.H p := by
  unfold TimePowers.H
  rcases lt_or_gt_of_ne hp with hn | hpos
  next => exact div_pos_of_neg_of_neg (sub_neg.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hn)) hn
  next => exact div_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hpos)) hpos

theorem time_only (p : Real) (hp : Ne p 0) : step p 1 = TimePowers.endpoint p := by
  have ht : 1+width p/2 = (1+(3/2:Real)^p)/2 := by unfold width; ring
  have hu : 1+width p/2*(1/(8*p)) = 1+TimePowers.H p/16 := by
    unfold width TimePowers.H
    ring
  have hv : 0 < (1+(3/2:Real)^p)/2 := by positivity
  have hH := positiveH p hp
  have hs : 0 < 1+TimePowers.H p/16 := by positivity
  unfold step
  rw [initial p 1 hp one_ne_zero, ht, hu, transported _ _ _ _ hp one_ne_zero hv hs]
  unfold back TimePowers.endpoint
  rw [div_one, Real.rpow_one, show (1:Real)-8/(5*1) = -3/5 by norm_num]
  unfold TimePowers.H width
  ring

theorem state_only (q : Real) (hq : Ne q 0) (hs : 0 < 1+q/32) :
    step 1 q = ChangedState.endpoint q := by
  have hw : width 1 = 1/2 := by unfold width; norm_num
  have hu : (1:Real)+1/2/2*(q/(8*1)) = 1+q/32 := by ring
  unfold step
  rw [initial 1 q one_ne_zero hq, hw, hu,
      transported _ _ _ _ one_ne_zero hq (by norm_num) hs]
  rw [div_one, sub_self, Real.rpow_zero, mul_one]
  unfold back ChangedState.endpoint ChangedState.updated ChangedState.stage
  congr 1
  ring

end
end Coordinates

#print axioms Coordinates.time_only
#print axioms Coordinates.state_only
