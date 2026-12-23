import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Linear readings with two fixed coefficients. -/
set_option autoImplicit false
namespace Observer.LinearReading

theorem interpolate {x z y w : Real} (det : Ne (x*w-y*z) 0) (u v k l : Real) :
    k*u + l*v = (u*w-y*v)/(x*w-y*z) * (k*x+l*z) +
      (x*v-u*z)/(x*w-y*z) * (k*y+l*w) := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, <- add_div, eq_div_iff det]
  ring

theorem bound (a b : Real) {x y r s : Real} (hx : abs x <= r) (hy : abs y <= s) :
    abs (a*x + b*y) <= abs a*r + abs b*s := by
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

end Observer.LinearReading
