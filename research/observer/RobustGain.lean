import ReferenceNetwork

/-! Quantitative information from a reference whose calibration is only
known up to a radius. The report is binary and gain is in nats. -/
set_option autoImplicit false
noncomputable section

namespace QuantumInfo.ReferenceNetwork
open Matrix Fuller.Gain QuantumInfo.Reference

/-- Use transfer to supply drift from network comparisons. The bound
uses the calibrated anchor and remains valid if the interval crosses zero. -/
theorem gain_floor (R S A C : PairOp) (h : R.PosSemidef) (k : S.PosSemidef)
    (l : C.PosSemidef) (hr : trace R = 1) (hs : trace S = 1) (hc : trace C = 1)
    (p : Real) (hp : 0 < p) (hq : p < 1)
    {eps : Real} (drift : abs (contrast C - contrast A) <= eps) :
    p*(1-p)*((contrast R - contrast S)*max 0 (abs (contrast A)-eps)/2)^2 <=
      gain p (matchProb R C) (matchProb S C) := by
  have a := match_bounds R C h l hr hc
  have b := match_bounds S C k l hs hc
  refine le_trans ?_ (quadratic_floor hp hq a.1 a.2 b.1 b.2)
  have safe : max 0 (abs (contrast A)-eps) <= abs (contrast C) := by
    have t := abs_sub_le (contrast A) (contrast C) 0
    rw [sub_zero,sub_zero,abs_sub_comm (contrast A)] at t
    exact max_le (abs_nonneg _) (by linarith)
  have sq := mul_self_le_mul_self (le_max_left 0 _) safe
  rw [<- pow_two, <- pow_two] at sq
  rw [sq_abs] at sq
  rw [match_probability R C hr hc,match_probability S C hs hc]
  have pn := sub_pos.mpr hq
  linarith only [mul_le_mul_of_nonneg_left sq
    (show 0 <= p*(1-p)*(contrast R - contrast S)^2 by positivity)]

end QuantumInfo.ReferenceNetwork
