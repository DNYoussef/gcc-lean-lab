import Mechanism

namespace PhysicalStep
open Mechanism DirectionOrdering StepValues

private theorem preserve {W rate h s z v : Real} (hw : 0 < W) (hs : Ne s 0)
    (hz : 0 < z) (eq : stage s W rate h = W^s*z)
    (hb : 0 < 1+s*(rate*h/W)*z^(1-1/s)) (out : advance s W rate h = v) :
    0 < stage s W rate h /\ 0 < update s W rate h /\ update s W rate h = v^s := by
  have hp := Real.rpow_pos_of_pos hw s
  have hu : 0 < update s W rate h := by
    rw [update_eq hw hs hz eq]
    exact mul_pos hp hb
  refine And.intro (by rw [eq]; exact mul_pos hp hz) (And.intro hu ?_)
  rw [<- out, advance, <- Real.rpow_mul hu.le, show 1/s*s=1 by field_simp, Real.rpow_one]

private theorem lower {d W : Real} (hw : 0 < W) (low : -W < d) : -1 < d/W := by
  have p := div_pos (show 0 < d+W by linarith only [low]) hw
  rw [add_div, div_self hw.ne'] at p
  linarith only [p]

theorem preserveA {W rate h : Real} (hw : 0 < W) (low : -W < rate*h) :
    0 < Mechanism.stage (3/2) W rate h /\
    0 < Mechanism.update (3/2) W rate h /\
    Mechanism.update (3/2) W rate h = (StepValues.A W (rate*h)) ^ ((3:Real)/2) := by
  have ht := lower hw low
  have hz : 0 < 1+3*(rate*h/W)/4 := by linarith only [ht]
  have hs : Ne (3/2:Real) 0 := by norm_num
  refine preserve hw hs hz ?_ ?_ (stepA hw low)
  next =>
    rw [stage_eq hw hs]
    ring
  next =>
    rw [show (1:Real)-1/(3/2)=1/3 by norm_num]
    have hb := (bases hw low).1
    unfold baseA x at hb
    convert hb using 1
    ring

theorem preserveB {W rate h : Real} (hw : 0 < W) (low : -W < rate*h) :
    0 < Mechanism.stage (3/4) W rate h /\
    0 < Mechanism.update (3/4) W rate h /\
    Mechanism.update (3/4) W rate h = (StepValues.B W (rate*h)) ^ ((3:Real)/4) := by
  have ht := lower hw low
  have hz : 0 < 1+3*(rate*h/W)/8 := by linarith only [ht]
  have hs : Ne (3/4:Real) 0 := by norm_num
  refine preserve hw hs hz ?_ ?_ (stepB hw low)
  next =>
    rw [stage_eq hw hs]
    ring
  next =>
    rw [show (1:Real)-1/(3/4)=-(1/3) by norm_num, Real.rpow_neg hz.le]
    have hb := (bases hw low).2
    unfold baseB y at hb
    convert hb using 1
    ring

end PhysicalStep

#print axioms PhysicalStep.preserveA
#print axioms PhysicalStep.preserveB
