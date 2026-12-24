import Transport
import LogCases
import LogStateTime
import LogTimeState

set_option autoImplicit false
namespace LogCharts
open Coordinates
noncomputable section

-- At transformed time v, differentiate the inverse clock x(v).
-- At transformed state u, differentiate the forward state map at y(u).
def logJac (x : Real) := 1/x
def logFactor (u : Real) := logJac (Real.exp u) * physical (Real.exp u)
def stateRate (p v u : Real) := logFactor u * jac (1/p) v
def bothRate (v u : Real) := logFactor u * Real.exp v
def timeRate (q v u : Real) := jac q (back q u) * physical (back q u) * Real.exp v

theorem logDerivative (x : Real) (hx : 0 < x) : HasDerivAt Real.log (logJac x) x := by
  simpa only [logJac, one_div] using Real.hasDerivAt_log hx.ne'

-- For the negative time powers the inverse clock derivative is negative too.
theorem inverseFactor (p v : Real) (hp : Ne p 0) (hv : 0 < v) :
    jac p (back p v) * jac (1/p) v = 1 := by
  unfold jac back
  rw [<- Real.rpow_mul hv.le, mul_mul_mul_comm, <- Real.rpow_add hv,
      show (1/p)*(p-1)+(1/p-1) = 0 by field_simp; ring, Real.rpow_zero]
  field_simp

-- Each statement starts with the physical derivative at the physical point.
theorem stateChain (y : Real -> Real) (p v : Real) (hv : 0 < v)
    (hy : 0 < y (back p v))
    (hd : HasDerivAt y (physical (y (back p v))) (back p v)) :
    HasDerivAt (fun w => Real.log (y (back p w)))
      (stateRate p v (Real.log (y (back p v)))) v := by
  unfold stateRate logFactor
  rw [Real.exp_log hy]
  exact ((logDerivative _ hy).comp _ hd).comp v (derivative (1/p) v hv)

theorem bothChain (y : Real -> Real) (v : Real)
    (hy : 0 < y (Real.exp v))
    (hd : HasDerivAt y (physical (y (Real.exp v))) (Real.exp v)) :
    HasDerivAt (fun w => Real.log (y (Real.exp w)))
      (bothRate v (Real.log (y (Real.exp v)))) v := by
  unfold bothRate logFactor
  rw [Real.exp_log hy]
  exact ((logDerivative _ hy).comp _ hd).comp v (Real.hasDerivAt_exp v)

theorem timeChain (y : Real -> Real) (q v : Real) (hq : Ne q 0)
    (hy : 0 < y (Real.exp v))
    (hd : HasDerivAt y (physical (y (Real.exp v))) (Real.exp v)) :
    HasDerivAt (fun w => y (Real.exp w) ^ q)
      (timeRate q v ((y (Real.exp v))^q)) v := by
  have inv : back q (y (Real.exp v) ^ q) = y (Real.exp v) := by
    unfold back
    rw [<- Real.rpow_mul hy.le, show q*(1/q)=1 by field_simp, Real.rpow_one]
  unfold timeRate
  rw [inv]
  exact ((derivative q _ hy).comp _ hd).comp v (Real.hasDerivAt_exp v)

private theorem logFactor_eq (u : Real) :
    logFactor u = Real.exp (-8*u/5) / 8 := by
  unfold logFactor physical logJac
  rw [<- Real.exp_mul,
      show -8*u/5 = u*(-3/5)-u by ring, Real.exp_sub]
  ring

theorem stateSlope (p v u : Real) :
    stateRate p v u = 1/(8*p) * v^(1/p-1) * Real.exp (-8*u/5) := by
  rw [stateRate, logFactor_eq, jac]
  ring

theorem bothSlope (v u : Real) :
    bothRate v u = Real.exp v / 8 * Real.exp (-8*u/5) := by
  rw [bothRate, logFactor_eq]
  ring

theorem timeSlope (q v u : Real) (hq : Ne q 0) (hu : 0 < u) :
    timeRate q v u = q/8 * u^(1-8/(5*q)) * Real.exp v := by
  have h := transported 1 q 1 u one_ne_zero hq zero_lt_one hu
  unfold Coordinates.slope at h
  rw [show jac 1 (back 1 1) = 1 by simp [jac, back], div_one, Real.one_rpow,
      mul_one, mul_one] at h
  unfold timeRate
  rw [h]

-- The same explicit midpoint procedure in all three charts.
def step (f : Real -> Real -> Real) (start width u : Real) : Real :=
  u + width * f (start+width/2) (u+width/2*f start u)

def stateStep (p : Real) := Real.exp (step (stateRate p) 1 (width p) 0)
def bothStep := Real.exp (step bothRate 0 LogTimeState.L 0)
def timeStep (q : Real) := back q (step (timeRate q) 0 LogTimeState.L 1)

theorem clockMid (p : Real) : 0 < 1+width p/2 := by
  unfold width
  linarith only [Real.rpow_pos_of_pos (by norm_num : (0:Real) < 3/2) p]

theorem state (p : Real) (hp : Ne p 0) :
    stateStep p = LogStateTime.power p := by
  have hv : 1 + width p / 2 = (1+(3/2:Real)^p)/2 := by unfold width; ring
  have hs : stateRate p 1 0 = 1/(8*p) := by
    rw [stateSlope, Real.one_rpow]
    norm_num
  unfold stateStep step LogStateTime.power LogStateTime.decode
  rw [hv, hs, stateSlope,
      show -8*(0+width p/2*(1/(8*p)))/5 = -(TimePowers.H p / 10) by
        unfold width TimePowers.H; field_simp; ring]
  congr 1
  unfold width TimePowers.H
  field_simp
  ring

private theorem half : Real.exp (LogTimeState.L/2) = Real.sqrt (3/2) := by
  rw [LogTimeState.L, Real.exp_half, Real.exp_log (by norm_num : (0:Real) < 3/2)]

theorem both : bothStep = LogStateTime.result 132 := by
  have hs : bothRate 0 0 = 1/8 := by rw [bothSlope]; norm_num
  change bothStep = LogStateTime.decode LogTimeState.L (Real.sqrt (3/2))
  unfold bothStep step LogStateTime.decode
  rw [hs, bothSlope, zero_add, zero_add, half,
      show -8*(0+LogTimeState.L/2*(1/8))/5 = -(LogTimeState.L / 10) by ring]
  congr 1
  ring

theorem legal (q : Real) (lo : -2 <= q) (hq : Ne q 0) :
    0 < 1+q*LogTimeState.L/16 /\ 0 < LogTimeState.U q := by
  have l : 0 < LogTimeState.L := Real.log_pos (by norm_num)
  have h : LogTimeState.L <= 1/2 := by
    unfold LogTimeState.L
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:Real) < 3/2)]
  have a : 0 < 1+q*LogTimeState.L/16 := by
    linarith only [mul_le_mul_of_nonneg_right lo l.le, h]
  have sq : Real.sqrt (3/2) <= 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:Real) <= 3/2)]
  have d : 0 < LogTimeState.D := by unfold LogTimeState.D; positivity
  have b : LogTimeState.D <= 1/8 := by
    unfold LogTimeState.D
    linarith only [mul_le_mul h sq (Real.sqrt_nonneg _) (by norm_num)]
  refine And.intro a ?_
  unfold LogTimeState.U
  rcases lt_or_gt_of_ne hq with hn | hp
  next =>
    have e : 8/(5*q) <= 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)
    have f : LogTimeState.S q <= 1 :=
      Real.rpow_le_one a.le (by linarith only [mul_neg_of_neg_of_pos hn l]) (by linarith)
    have g : LogTimeState.D * LogTimeState.S q <= 1/8 := by
      linarith only [mul_le_mul_of_nonneg_left f d.le, b]
    linarith only [mul_le_mul_of_nonpos_left g hn.le, lo]
  next =>
    have s : 0 < LogTimeState.S q := Real.rpow_pos_of_pos a _
    positivity

theorem time (q : Real) (lo : -2 <= q) (hq : Ne q 0) :
    timeStep q = LogTimeState.endpoint q := by
  have hs : timeRate q 0 1 = q/8 := by
    rw [timeSlope q 0 1 hq zero_lt_one, Real.one_rpow, Real.exp_zero, mul_one, mul_one]
  unfold timeStep step
  rw [hs, zero_add, show 1+LogTimeState.L/2*(q/8) = 1+q*LogTimeState.L/16 by ring,
      timeSlope _ _ _ hq (legal q lo hq).1, half]
  unfold back LogTimeState.endpoint LogTimeState.U LogTimeState.D LogTimeState.S
  congr 1
  ring

theorem ordinaryTime : stateStep 1 = LogCases.y212 := by
  rw [state 1 one_ne_zero]
  unfold LogStateTime.power LogStateTime.decode TimePowers.H LogCases.y212
  norm_num
  ring

theorem ordinaryState : timeStep 1 = LogCases.y140 := by
  rw [time 1 (by norm_num) one_ne_zero]
  unfold LogTimeState.endpoint LogTimeState.U LogTimeState.S LogTimeState.D
    LogTimeState.L LogCases.y140
  rw [div_one, Real.rpow_one, show (1:Real)-8/(5*1) = -3/5 by norm_num]
  simp only [one_mul]
  ring

end
end LogCharts

#print axioms LogCharts.logDerivative
#print axioms LogCharts.inverseFactor
#print axioms LogCharts.stateChain
#print axioms LogCharts.bothChain
#print axioms LogCharts.timeChain
#print axioms LogCharts.stateSlope
#print axioms LogCharts.bothSlope
#print axioms LogCharts.timeSlope
#print axioms LogCharts.clockMid
#print axioms LogCharts.state
#print axioms LogCharts.both
#print axioms LogCharts.legal
#print axioms LogCharts.time
#print axioms LogCharts.ordinaryTime
#print axioms LogCharts.ordinaryState
