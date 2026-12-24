import StepValues

namespace Mechanism
noncomputable section
open DirectionOrdering StepValues

variable {W rate h s z : Real}

def rhs (s rate u : Real) := s*rate*u^(1-1/s)
def stage (s W rate h : Real) := W^s + h/2 * rhs s rate (W^s)
def update (s W rate h : Real) := W^s + h * rhs s rate (stage s W rate h)
def advance (s W rate h : Real) := (update s W rate h)^(1/s)

theorem initialSlope (hW : 0 < W) (hs : Ne s 0) :
    rhs s rate (W^s) = s*rate*(W^s/W) := by
  unfold rhs
  rw [<- Real.rpow_mul hW.le, show s*(1-1/s) = s-1 by field_simp,
    Real.rpow_sub hW, Real.rpow_one]

theorem physical (n s c Y : Real) (hy : 0 < Y) (hs : Ne s 0) :
    let r := 1-n
    let q := r*s
    q*Y^(q-1)*(c*Y^n) = rhs s (r*c) ((Y^r)^s) := by
  dsimp
  rw [initialSlope (Real.rpow_pos_of_pos hy _) hs, <- Real.rpow_mul hy.le,
    <- Real.rpow_sub hy, show (1-n)*s-(1-n) = (1-n)*s-1+n by ring,
    Real.rpow_add hy]
  ring

theorem powerTime {k m X : Real} (hx : 0 < X) (hm : Ne (m+1) 0) :
    k*X^m / ((m+1)*X^m) = k/(m+1) := by
  have hp := Real.rpow_pos_of_pos hx m
  field_simp

theorem logTime {k X : Real} (hx : 0 < X) : k*X^(-1:Real)/(1/X) = k := by
  rw [Real.rpow_neg_one]
  field_simp

theorem stage_eq (hW : 0 < W) (hs : Ne s 0) :
    stage s W rate h = W^s * (1+s*(rate*h/W)/2) := by
  unfold stage
  rw [initialSlope hW hs]
  ring

theorem update_eq (hW : 0 < W) (hs : Ne s 0) (hz : 0 < z)
    (eq : stage s W rate h = W^s*z) :
    update s W rate h = W^s * (1+s*(rate*h/W)*z^(1-1/s)) := by
  unfold update
  rw [eq]
  unfold rhs
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hW s).le hz.le, <- Real.rpow_mul hW.le,
    show s*(1-1/s) = s-1 by field_simp, Real.rpow_sub hW, Real.rpow_one]
  ring

theorem decoded (hW : 0 < W) (hs : Ne s 0) (hz : 0 < z)
    (eq : update s W rate h = W^s*z) :
    advance s W rate h = W*z^(1/s) := by
  unfold advance
  rw [eq, Real.mul_rpow (Real.rpow_pos_of_pos hW s).le hz.le,
    <- Real.rpow_mul hW.le, show s*(1/s)=1 by field_simp, Real.rpow_one]

private theorem lower {d : Real} (hW : 0 < W) (low : -W < d) :
    -1 < d/W := by
  have h := div_pos (show 0 < d+W by linarith only [low]) hW
  rw [add_div, div_self hW.ne'] at h
  linarith only [h]

theorem bases {d : Real} (hW : 0 < W) (low : -W < d) :
    0 < baseA (d/W) (x (d/W)) /\ 0 < baseB (d/W) (y (d/W)) := by
  by_cases zero : d = 0
  next =>
    rw [zero]
    norm_num [baseA,baseB]
  have a := data hW low zero
  have cmp := base_comparison _ _ _ (lower hW low) (div_ne_zero zero hW.ne') a.hx a.hy
  exact And.intro (lt_of_le_of_lt (sq_nonneg _) cmp.2) cmp.1

theorem stepA (hW : 0 < W) (low : -W < rate*h) :
    advance (3/2) W rate h = StepValues.A W (rate*h) := by
  let t := rate*h/W
  have ht : -1 < t := lower hW low
  have hz : 0 < 1+3*t/4 := by linarith only [ht]
  have hs : Ne (3/2:Real) 0 := by norm_num
  have eq : stage (3/2) W rate h = W^(3/2:Real)*(1+3*t/4) := by
    rw [stage_eq hW hs]
    unfold t
    ring
  have up := update_eq hW hs hz eq
  rw [show (1:Real)-1/(3/2)=1/3 by norm_num] at up
  have e : update (3/2) W rate h = W^(3/2:Real)*baseA t (x t) := by
    rw [up]
    unfold baseA x t
    ring
  have out := decoded hW hs (bases hW low).1 e
  rw [show (1:Real)/(3/2)=2/3 by norm_num] at out
  exact out

theorem stepB (hW : 0 < W) (low : -W < rate*h) :
    advance (3/4) W rate h = StepValues.B W (rate*h) := by
  let t := rate*h/W
  have ht : -1 < t := lower hW low
  have hz : 0 < 1+3*t/8 := by linarith only [ht]
  have hs : Ne (3/4:Real) 0 := by norm_num
  have eq : stage (3/4) W rate h = W^(3/4:Real)*(1+3*t/8) := by
    rw [stage_eq hW hs]
    unfold t
    ring
  have up := update_eq hW hs hz eq
  rw [show (1:Real)-1/(3/4)=-(1/3) by norm_num, Real.rpow_neg hz.le] at up
  have e : update (3/4) W rate h = W^(3/4:Real)*baseB t (y t) := by
    rw [up]
    unfold baseB y t
    ring
  have out := decoded hW hs (bases hW low).2 e
  rw [show (1:Real)/(3/4)=4/3 by norm_num] at out
  exact out

theorem swap : Ne (advance (3/2) 1 1 1) (StepValues.B 1 1) := by
  rw [stepA (by norm_num) (by norm_num), mul_one]
  have a := data (W:=1) (d:=1) (by norm_num) (by norm_num) (by norm_num)
  have h := normalized_A_gt_B (1/1) _ _ _ _ (by norm_num) (by norm_num) a.hx a.hy a.ha a.hb
  simpa only [div_one] using h.ne'

end
end Mechanism

#print axioms Mechanism.initialSlope
#print axioms Mechanism.physical
#print axioms Mechanism.powerTime
#print axioms Mechanism.logTime
#print axioms Mechanism.stage_eq
#print axioms Mechanism.update_eq
#print axioms Mechanism.decoded
#print axioms Mechanism.bases
#print axioms Mechanism.stepA
#print axioms Mechanism.stepB
#print axioms Mechanism.swap
