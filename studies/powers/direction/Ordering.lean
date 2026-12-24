import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DirectionOrdering

private theorem cube_lt {a b : Real} : a^3 < b^3 <-> a < b :=
  (show Odd (3 : Nat) from by decide).pow_lt_pow

noncomputable def baseA (t x : Real) : Real := 1 + 3*t*x/2
noncomputable def baseB (t y : Real) : Real := 1 + 3*t/(4*y)

theorem base_comparison (t x y : Real)
    (ht : -1 < t) (hn : Ne t 0)
    (hx : x^3 = 1+3*t/4) (hy : y^3 = 1+3*t/8) :
    0 < baseB t y /\ (baseB t y)^2 < baseA t x := by
  have hyl : (3/4 : Real) < y := cube_lt.mp (by nlinarith [hy])
  have yp : 0 < y := by linarith
  have hB : 0 < baseB t y := by
    rw [show baseB t y = (4*y+3*t)/(4*y) by unfold baseB; field_simp]
    apply div_pos _ (by positivity)
    linarith
  have link : x^3 = 2*y^3-1 := by linarith
  have factor :
      (x*y^2)^3 - (y+y^3-1)^3 =
        (y-1)^3*(y^2+y+1)*(y^4+2*y^3+y-1) := by
    calc
      _ = x^3*y^6 - (y+y^3-1)^3 := by ring
      _ = _ := by rw [link]; ring
  have g : 0 < y^2+y+1 := by positivity
  have j : 0 < y^4+2*y^3+y-1 := by nlinarith [sq_nonneg (y^2)]
  have signed : 0 < t * (x*y^2 - (y+y^3-1)) := by
    rcases lt_or_gt_of_ne hn with neg | pos
    next =>
      have yl : y < 1 := cube_lt.mp (by nlinarith [hy])
      have h : (y-1)^3 < 0 := by simpa using cube_lt.mpr (by linarith : y-1 < 0)
      have d := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h g) j
      have comp : x*y^2 < y+y^3-1 := cube_lt.mp (by linarith only [factor,d])
      exact mul_pos_of_neg_of_neg neg (sub_neg.mpr comp)
    next =>
      have yl : 1 < y := cube_lt.mp (by nlinarith [hy])
      have h : 0 < (y-1)^3 := pow_pos (by linarith) _
      have d := mul_pos (mul_pos h g) j
      have comp : y+y^3-1 < x*y^2 := cube_lt.mp (by linarith only [factor,d])
      exact mul_pos pos (sub_pos.mpr comp)
  have delta : (baseA t x - (baseB t y)^2)*y^2 =
      (3/2)*t*(x*y^2-(y+y^3-1)) := by
    unfold baseA baseB
    rw [show t = (8/3)*(y^3-1) by linarith]
    field_simp
    ring
  have prod : 0 < (baseA t x-(baseB t y)^2)*y^2 := by
    rw [delta]
    nlinarith only [signed]
  exact And.intro hB (sub_pos.mp (pos_of_mul_pos_left prod (sq_nonneg y)))

theorem normalized_A_gt_B (t x y a b : Real)
    (ht : -1 < t) (hn : Ne t 0)
    (hx : x^3 = 1+3*t/4) (hy : y^3 = 1+3*t/8)
    (ha : a^3 = (baseA t x)^2) (hb : b^3 = (baseB t y)^4) : b < a := by
  have h := (base_comparison t x y ht hn hx hy).2
  apply cube_lt.mp
  rw [ha,hb]
  calc
    (baseB t y)^4 = ((baseB t y)^2)^2 := by ring
    _ < _ := by nlinarith only [mul_self_lt_mul_self (sq_nonneg _) h]

end DirectionOrdering

#print axioms DirectionOrdering.base_comparison
#print axioms DirectionOrdering.normalized_A_gt_B
