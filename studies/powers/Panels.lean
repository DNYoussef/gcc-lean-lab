import Power
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace PowerGuide
noncomputable section
open MeasureTheory Set
variable {a b m t x : Real}

def area (k m a b : Real) :=
  intervalIntegral (fun x : Real => k * x ^ m) a b volume

def panel (g : Real -> Real) (u v : Real) := (v - u) * g ((u + v) / 2)

theorem powerArea (k : Real) (ha : 0 < a) (hb : 0 < b) (hm : Ne (m + 1) 0) :
    area k m a b = k * ((b ^ (m + 1) - a ^ (m + 1)) / (m + 1)) := by
  have ne : Ne m (-1) := by intro h; apply hm; rw [h]; norm_num
  unfold area
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr (And.intro ne (notMem_uIcc_of_lt ha hb)))]

theorem flatPanel (k : Real) (ha : 0 < a) (hb : 0 < b) (ht : Ne t 0)
    (h : t = m + 1) :
    area k m a b = panel (fun _ => k / t) (a ^ t) (b ^ t) := by
  subst t
  rw [powerArea k ha hb ht]
  unfold panel
  ring

theorem linePanel (k : Real) (ha : 0 < a) (hb : 0 < b) (ht : Ne t 0)
    (h : t = (m + 1) / 2) :
    area k m a b = panel (fun z => (k / t) * z) (a ^ t) (b ^ t) := by
  have hm : Ne (m + 1) 0 := by intro e; apply ht; rw [h,e]; norm_num
  have sqr (z : Real) (hz : 0 < z) : z ^ (m + 1) = z ^ t * z ^ t := by
    rw [<- Real.rpow_add hz, show t + t = m + 1 by linarith]
  rw [powerArea k ha hb hm, sqr a ha, sqr b hb]
  unfold panel
  rw [show m + 1 = 2*t by linarith]
  ring

theorem logChange (k : Real) (hx : 0 < x) :
    And (HasDerivAt Real.log (1 / x) x)
      (And (Real.exp (Real.log x) = x) (k * x ^ (-1 : Real) / (1 / x) = k)) := by
  refine And.intro ?_ (And.intro (Real.exp_log hx) ?_)
  { simpa only [one_div] using Real.hasDerivAt_log hx.ne' }
  { rw [Real.rpow_neg_one]
    field_simp [hx.ne'] }

theorem logPanel (k : Real) (ha : 0 < a) (hb : 0 < b) :
    area k (-1) a b = panel (fun _ => k) (Real.log a) (Real.log b) := by
  unfold area panel
  simp only [Real.rpow_neg_one]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb, Real.log_div hb.ne' ha.ne']
  ring

-- Preserving the integral is weaker than exact midpoint evaluation.
theorem substitution (k m : Real) (ha : 0 < a) (hb : 0 < b) (ht : Ne t 0) :
    area k m a b = area (k/t) (exponent m t) (a ^ t) (b ^ t) := by
  have pa := Real.rpow_pos_of_pos ha t
  have pb := Real.rpow_pos_of_pos hb t
  by_cases hm : m + 1 = 0
  case pos =>
    have h : m = -1 := by linarith
    rw [h, reciprocal t, logPanel k ha hb, logPanel (k/t) pa pb,
      Real.log_rpow ha, Real.log_rpow hb]
    unfold panel
    field_simp
  have e : exponent m t + 1 = (m + 1) / t := by unfold exponent; ring
  have ne : Ne (exponent m t + 1) 0 := by rw [e]; exact div_ne_zero hm ht
  have cancel : t * ((m + 1) / t) = m + 1 := by field_simp
  rw [powerArea k ha hb hm, powerArea (k/t) pa pb ne, e,
      <- Real.rpow_mul hb.le, <- Real.rpow_mul ha.le, cancel]
  field_simp

#print axioms substitution
theorem reverse (k m a b : Real) : area k m b a = -area k m a b :=
  intervalIntegral.integral_symm a b

-- For reciprocal-square on [1,2], inverse time runs from 1 down to 1/2.
theorem orientationControl : Not (area 1 (-2) 1 2 = -(1/2)) := by
  rw [flatPanel (t := -1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [panel, Real.rpow_neg_one]

#print axioms reverse
#print axioms orientationControl
#print axioms powerArea
#print axioms flatPanel
#print axioms linePanel
#print axioms logChange
#print axioms logPanel
end
end PowerGuide
