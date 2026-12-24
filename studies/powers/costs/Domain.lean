import ChangedState

set_option autoImplicit false

namespace B109Domain
open ChangedState

-- The midpoint state is 1+q/32. The second slope is q/8 times stage q.
theorem bounds (q : Real) (lo : -2 <= q) (hi : q <= 4) (hne : Ne q 0) :
    15/16 <= 1+q/32 /\ 1+q/32 <= 9/8 /\ 7/8 <= updated q := by
  have hs : 0 < 1+q/32 := by linarith
  refine And.intro (by linarith) (And.intro (by linarith) ?_)
  unfold updated
  rcases lt_or_gt_of_ne hne with hn | hp
  next =>
    have hd : 8/(5*q) <= 0 :=
      div_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)
    have hf : stage q <= 1 :=
      Real.rpow_le_one hs.le (by linarith) (by linarith)
    have h := mul_le_mul_of_nonpos_left hf (show q/16 <= 0 by linarith)
    linarith only [lo, h]
  next =>
    have hf : 0 < stage q := Real.rpow_pos_of_pos hs _
    have h := mul_pos (show 0 < q/16 by linarith) hf
    linarith only [h]

theorem positive (q : Real) (lo : -2 <= q) (hi : q <= 4) (hne : Ne q 0) :
    0 < 1+q/32 /\ 0 < updated q := by
  have h := bounds q lo hi hne
  exact And.intro (lt_of_lt_of_le (by norm_num) h.1) (lt_of_lt_of_le (by norm_num) h.2.2)

theorem decoded (q : Real) (lo : -2 <= q) (hi : q <= 4) (hne : Ne q 0) :
    0 < endpoint q := Real.rpow_pos_of_pos (positive q lo hi hne).2 _

end B109Domain

#print axioms B109Domain.bounds
#print axioms B109Domain.positive
#print axioms B109Domain.decoded
