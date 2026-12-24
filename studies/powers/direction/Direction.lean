import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DirectionExact

-- Reflection of strict order, including negative real inputs.
theorem cubeLT {u v : Real} (h : u^3 < v^3) : u < v := by
  apply lt_of_not_ge
  intro hv
  have hs : 0 <= u^2 + u*v + v^2 := by
    nlinarith only [sq_nonneg u, sq_nonneg v, sq_nonneg (u+v)]
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr hv) hs]

theorem forwardA {t x A : Real} (ht : 0 < t)
    (hx : x^3 = 1 + 3*t/4) (ha : A^3 = (1 + 3*t*x/2)^2) :
    A < 1+t := by
  have hx1 : 1 < x := cubeLT (by linarith only [hx, ht])
  have xpos : 0 < x := by linarith only [hx1]
  have h : 0 < x-1 := sub_pos.mpr hx1
  have hp : 0 < 16*x^4 + 5*x^3 - 6*x^2 - 13*x + 7 := by
    rw [show 16*x^4 + 5*x^3 - 6*x^2 - 13*x + 7 =
      16*(x-1)^4 + 69*(x-1)^3 + 105*(x-1)^2 + 54*(x-1) + 9 by ring]
    positivity
  apply cubeLT
  apply sub_pos.mp
  rw [ha, show t = 4*(x^3-1)/3 by linarith only [hx]]
  convert (show 0 < 4/27 * (x-1)^3 * (x^2+x+1) *
      (16*x^4 + 5*x^3 - 6*x^2 - 13*x + 7) by positivity) using 1
  ring

set_option maxHeartbeats 1600000 in
theorem backwardB {t y B : Real} (hl : -1 < t) (ht : t < 0)
    (hy : y^3 = 1 + 3*t/8) (hb : B^3 = (1 + 3*t/(4*y))^4) :
    1+t < B := by
  have lo : 17/20 < y := cubeLT (by linarith only [hy, hl])
  have hi : y < 1 := cubeLT (by linarith only [hy, ht])
  have ypos : 0 < y := by linarith only [lo]
  have h : 0 < y-17/20 := sub_pos.mpr lo
  have hp : 0 < 64*y^8 + 74*y^7 + 84*y^6 - 70*y^5 - 62*y^4 -
      135*y^3 + 27*y^2 + 54 := by
    rw [show 64*y^8 + 74*y^7 + 84*y^6 - 70*y^5 - 62*y^4 -
      135*y^3 + 27*y^2 + 54 =
      64*(y-17/20)^8 + 2546/5*(y-17/20)^7 + 90951/50*(y-17/20)^6 +
      3682189/1000*(y-17/20)^5 + 17920087/4000*(y-17/20)^4 +
      1248966411/400000*(y-17/20)^3 + 8057522901/8000000*(y-17/20)^2 +
      225393327/160000000*(y-17/20) + 62473833/3200000000 by ring]
    positivity
  have hs : 0 < 1-y := sub_pos.mpr hi
  apply cubeLT
  apply sub_pos.mp
  rw [hb, show t = 8*(y^3-1)/3 by linarith only [hy]]
  convert (show 0 < 8/27 * (1-y)^3 * (y^2+y+1) *
      (64*y^8 + 74*y^7 + 84*y^6 - 70*y^5 - 62*y^4 -
      135*y^3 + 27*y^2 + 54) / y^4 by positivity) using 1
  field_simp
  ring

#print axioms cubeLT
#print axioms forwardA
#print axioms backwardB
end DirectionExact
