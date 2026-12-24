import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/- Conditional scalar estimates only. Existence of the block distances and
   the reverse inequality must be justified separately in any application. -/
namespace ReplicaBound

variable {F G d c L : Real}

structure Estimates (F G d c L b r u v : Real) : Prop where
  r_nonneg : 0 <= r
  u_nonneg : 0 <= u
  v_nonneg : 0 <= v
  triangle : r <= b^2 * d + u + v
  fine : u^2 <= c^2 * b^2
  surrogate : v^2 <= c^2 * b^2
  lower : b^4 * (F - G) - L <= r^2

def Block (F G d c L b : Real) : Prop :=
  Exists fun r => Exists fun u => Exists fun v => Estimates F G d c L b r u v

theorem finite_bound (hc : 0 <= c) (hL : 0 <= L)
    {b : Real} (hb : 1 <= b) (h : Block F G d c L b) :
    b * (F - G - d^2) <= L + 4*c*d + 4*c^2 := by
  refine h.elim fun r h => h.elim fun u h => h.elim fun v h => ?_
  have bp : 0 < b := by linarith
  have cap (x : Real) (hx : x^2 <= c^2 * b^2) : x <= c*b := by
    apply le_of_not_gt
    intro hgt
    have lt := mul_self_lt_mul_self (mul_nonneg hc bp.le) hgt
    linarith only [hx, lt]
  have bound : r <= b^2*d + 2*c*b := by linarith only [h.triangle, cap u h.fine, cap v h.surrogate]
  have sq := mul_self_le_mul_self h.r_nonneg bound
  have h23 : b^2 <= b^3 := by nlinarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg b)]
  have h13 : 1 <= b^3 := by nlinarith only [hb, h23, sq_nonneg (b - 1)]
  apply le_of_mul_le_mul_left _ (show 0 < b^3 by positivity)
  linarith only [h.lower, sq, mul_le_mul_of_nonneg_left h13 hL,
    mul_le_mul_of_nonneg_left h23 (sq_nonneg c)]

theorem upper (hd : 0 <= d) (hc : 0 <= c) (hL : 0 <= L)
    (blocks : forall m : Nat, 0 < m -> Block F G d c L m) :
    F - G <= d^2 := by
  by_contra! h
  have gap : 0 < F - G - d^2 := sub_pos.mpr h
  refine (exists_nat_gt ((L + 4*c*d + 4*c^2) / (F - G - d^2))).elim fun m hm => ?_
  have mp : 0 < (m : Real) := lt_of_le_of_lt (by positivity) hm
  have pos : 0 < m := Nat.cast_pos.mp mp
  have hb : 1 <= (m : Real) := by exact_mod_cast (show 1 <= m from pos)
  have lt := mul_lt_mul_of_pos_right hm gap
  field_simp at lt
  linarith only [lt, finite_bound hc hL hb (blocks m pos)]

theorem equality (hd : 0 <= d) (hc : 0 <= c) (hL : 0 <= L)
    (blocks : forall m : Nat, 0 < m -> Block F G d c L m)
    (lower : d^2 <= F - G) : F - G = d^2 :=
  le_antisymm (upper hd hc hL blocks) lower

#print axioms finite_bound
#print axioms upper
#print axioms equality

end ReplicaBound
