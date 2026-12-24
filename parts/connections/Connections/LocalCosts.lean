import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Assume the two component inequalities directly. This file does not
   formalize a stress tensor or any energy condition. -/
namespace LocalCosts
set_option autoImplicit false
set_option maxHeartbeats 950000

theorem slope {r A q dm dc : Real}
    (hr : 0 < r) (hA : 0 < A) (hq : 0 < q)
    (haxis : 2*abs (-A*q*dc/r) <= 2*dm/r^2) : r*A*q*abs dc <= dm := by
  rw [abs_div,abs_of_pos hr,abs_mul,abs_mul,abs_neg,
    abs_of_pos hA,abs_of_pos hq] at haxis
  field_simp at haxis
  linarith only [haxis]

theorem angular_cost {r A q dm u p J K h : Real}
    (hr : 0 < r) (hA : 0 < A) (hq : 0 < q)
    (d : r*A*q*abs u <= dm) (cap : dm <= K) (pressure : p <= h)
    (dj : 2*abs J <= (2*dm/r^2+3*((A*q*u)^2/4))+
      (2*dm/r^2*p+(A*q*u)^2/4)) :
    r^2*(2*abs J) <= (2+2*h+K)*dm := by
  have dm0 : 0 <= dm := le_trans (by positivity) d
  have e : (r*A*q*abs u)^2 <= K*dm := by
    rw [pow_two]
    exact mul_le_mul (d.trans cap) d (by positivity) (dm0.trans cap)
  rw [mul_pow,sq_abs] at e
  field_simp at dj
  linarith only [dj,e,mul_le_mul_of_nonneg_right pressure dm0]

theorem total_cost {a r A q dm J C : Real}
    (ha : 0 < a) (har : a <= r) (hA : 0 < A) (hq : 0 < q)
    (red : A <= q) (hq1 : q <= 1)
    (test : r^2*(2*abs J) <= C*dm) :
    abs (2*r*A^2*J/q) <= C/a*dm := by
  have hr := ha.trans_le har
  rw [abs_div,abs_mul,abs_of_pos hq,abs_of_pos (show 0 < 2*r*A^2 by positivity)]
  have small : A^2 <= q := by
    rw [pow_two]
    exact (mul_le_of_le_one_right hA.le (red.trans hq1)).trans red
  have extra := mul_le_mul_of_nonneg_right (mul_le_mul har small
    (sq_nonneg A) hr.le) (show 0 <= 2*r*abs J by positivity)
  field_simp
  linarith only [extra,mul_le_mul_of_nonneg_left test hq.le]

end LocalCosts
#print axioms LocalCosts.slope
#print axioms LocalCosts.angular_cost
#print axioms LocalCosts.total_cost
