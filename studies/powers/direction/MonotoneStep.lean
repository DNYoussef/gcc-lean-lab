import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MonotoneStep
variable {W V d x y a b : Real}

theorem cube {u v : Real} (h : u^3 <= v^3) : u <= v :=
  ((show Odd 3 by decide).strictMono_pow (R := Real)).le_iff_le.mp h

theorem firstTerm (hW : 0 < W) (ex : x^3 = 1 + 3*d/(4*W)) :
    (W^2*x)^3 = W^5*(W+3*d/4) := by
  rw [mul_pow, ex]
  field_simp

theorem secondTerm (hW : 0 < W) (ex : x^3 = 1 + 3*d/(4*W)) :
    (W*x^2)^3 = W*(W+3*d/4)^2 := by
  rw [mul_pow, show (x^2)^3 = (x^3)^2 by ring, ex]
  field_simp

theorem expand (hW : 0 < W) (ea : (a/W)^3 = (1 + 3*d/(2*W)*x)^2) :
    a^3 = W^3 + 3*d*(W^2*x) + (3*d/2)^2*(W*x^2) := by
  rw [div_pow] at ea
  rw [(div_eq_iff (by positivity : Ne (W^3) 0)).mp ea]
  field_simp
  ring

theorem forward (hW : 0 < W) (hWV : W <= V) (hd : 0 < d)
    (_hx : 0 < x) (_hy : 0 < y)
    (ex : x^3 = 1 + 3*d/(4*W)) (ey : y^3 = 1 + 3*d/(4*V))
    (ea : (a/W)^3 = (1 + 3*d/(2*W)*x)^2)
    (eb : (b/V)^3 = (1 + 3*d/(2*V)*y)^2) : a <= b := by
  have hV := lt_of_lt_of_le hW hWV
  have first : W^2*x <= V^2*y := by
    apply cube
    rw [firstTerm hW ex, firstTerm hV ey]
    gcongr
  have second : W*x^2 <= V*y^2 := by
    apply cube
    rw [secondTerm hW ex, secondTerm hV ey]
    gcongr
  apply cube
  rw [expand hW ea, expand hV eb]
  gcongr

theorem reverseBase (hW : 0 < W) (low : -W < d)
    (ex : x^3 = 1 + 3*d/(8*W)) : 0 < 1 + 3*d/(4*(W*x)) := by
  have hx : 3/4 < x := by
    by_contra! le
    have hc := (show Odd 3 by decide).strictMono_pow.monotone le
    change x^3 <= (3/4 : Real)^3 at hc
    rw [ex] at hc
    field_simp at hc
    linarith
  have xp : 0 < x := by linarith
  field_simp
  nlinarith

theorem reverse (hW : 0 < W) (hWV : W <= V) (hd : d < 0)
    (hx : 0 < x) (hy : 0 < y)
    (ex : x^3 = 1 + 3*d/(8*W)) (ey : y^3 = 1 + 3*d/(8*V))
    (base : 0 < 1 + 3*d/(4*(W*x)))
    (ea : (a/W)^3 = (1 + 3*d/(4*(W*x)))^4)
    (eb : (b/V)^3 = (1 + 3*d/(4*(V*y)))^4) : a <= b := by
  have hV := lt_of_lt_of_le hW hWV
  have xy : x <= y := by
    apply cube
    rw [ex, ey]
    apply add_le_add_right
    field_simp
    nlinarith
  have prod : W*x <= V*y := by gcongr
  have step : 1 + 3*d/(4*(W*x)) <= 1 + 3*d/(4*(V*y)) := by
    apply add_le_add_right
    field_simp
    nlinarith [mul_le_mul_of_nonpos_left prod hd.le]
  rw [div_pow] at ea eb
  apply cube
  rw [(div_eq_iff (by positivity : Ne (W^3) 0)).mp ea,
      (div_eq_iff (by positivity : Ne (V^3) 0)).mp eb]
  gcongr

#print axioms cube
#print axioms firstTerm
#print axioms secondTerm
#print axioms expand
#print axioms forward
#print axioms reverseBase
#print axioms reverse
end MonotoneStep
