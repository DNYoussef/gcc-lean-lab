import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Four cyclic sides followed by two diagonals. The only geometric
   assumptions are the displayed inequalities on real numbers. -/
namespace RectangleError
open Real
noncomputable section

structure Six where
  a : Real
  b : Real
  c : Real
  d : Real
  p : Real
  q : Real

def Near (x : Six) (t e : Real) : Prop :=
  |x.a - 1| <= e /\ |x.b - 1| <= e /\ |x.c - 1| <= e /\ |x.d - 1| <= e /\
  |x.p - t| <= e /\ |x.q - t| <= e

def Quad (x : Six) (m : Real) : Prop :=
  x.p^2 + x.q^2 + 4*m^2 <= x.a^2 + x.b^2 + x.c^2 + x.d^2

private theorem estimate {x : Six} {t e m : Real} (h : Near x t e)
    (q : Quad x m) (he : e <= t) :
    2*(t-e)^2 + 4*m^2 <= 4*(1+e)^2 := by
  have side (z : Real) (hz : |z - 1| <= e) : z^2 <= (1+e)^2 := by
    apply sq_le_sq'
    . linarith only [(abs_le.mp hz).1]
    . linarith only [(abs_le.mp hz).2]
  have diag (z : Real) (hz : |z - t| <= e) : (t-e)^2 <= z^2 :=
    by
      apply sq_le_sq' <;> linarith only [he, (abs_le.mp hz).1]
  unfold Quad at q
  linarith only [q, side _ h.1, side _ h.2.1, side _ h.2.2.1,
    side _ h.2.2.2.1, diag _ h.2.2.2.2.1, diag _ h.2.2.2.2.2]

def radius : Real := (2 - sqrt 2) / (1 + sqrt 2)

private theorem root : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)

theorem cycle_floor {x : Six} {e : Real} (h : Near x 2 e) (q : Quad x 0) :
    radius <= e := by
  unfold radius
  field_simp
  have hr := sqrt_nonneg 2
  by_cases he : e <= 2
  . have pos := (abs_nonneg _).trans h.1
    have le : 2 - e <= sqrt 2 * (1 + e) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, root]
      linarith only [estimate h q he]
    linarith only [le]
  have ep : 0 <= e := (abs_nonneg _).trans h.1
  linarith only [he, hr, mul_nonneg ep hr]

def square : Six :=
  let s := 1 + radius
  { a := s, b := s, c := s, d := s, p := sqrt 2 * s, q := sqrt 2 * s }

theorem square_witness :
    0 < 1 + radius /\ Near square 2 radius /\ Quad square 0 := by
  have pos : 0 <= radius := by
    apply div_nonneg _ (by positivity)
    nlinarith only [root]
  have diag : sqrt 2 * (1 + radius) - 2 = -radius := by
    unfold radius
    field_simp
    ring
  refine And.intro (by positivity) (And.intro ?_ ?_)
  . simp [Near, square, diag, abs_of_nonneg pos]
  . unfold Quad square
    dsimp only
    rw [mul_pow, root]
    linarith

theorem midpoint_bound {x : Six} {e m : Real} (h : Near x (sqrt 2) e)
    (q : Quad x m) (he : e <= 1) :
    4*m^2 <= (8 + 4*sqrt 2)*e + 2*e^2 := by
  have ht : 1 <= sqrt 2 := by nlinarith only [root, sqrt_nonneg 2]
  linarith only [estimate h q (he.trans ht), root]

#print axioms cycle_floor
#print axioms square_witness
#print axioms midpoint_bound

end
end RectangleError
