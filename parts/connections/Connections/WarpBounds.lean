import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Connections

/-- A pointwise bound in a matched clock. The first conclusion compares
    spatial speed with the clock rate. The second retains the extra term. -/
theorem warpClockBound {A q c dt x e u : Real}
    (hA : 0 < A) (hq : 0 < q) (hq1 : q <= 1)
    (matched : 1 + abs c <= q / A)
    (component : abs x <= e) (future : 0 <= dt - c*x)
    (causal : e^2 - u^2 + (u/q)^2 <= A^2 * (dt - c*x)^2) :
    e <= dt /\ A*e + (1-q)*e <= A*dt := by
  have he := (abs_nonneg x).trans component
  have radial : u^2 <= (u/q)^2 := by
    rw [div_pow]
    field_simp
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith only [hq, hq1])
  have cone : e <= A*(dt - c*x) := by
    apply le_of_sq_le_sq _ (mul_nonneg hA.le future)
    rw [mul_pow]
    linarith only [causal, radial]
  have tilt : -(abs c * e) <= c*x := by
    have prod := mul_le_mul_of_nonneg_left component (abs_nonneg c)
    rw [<- abs_mul] at prod
    exact (neg_le_neg prod).trans (neg_abs_le _)
  have budget := mul_le_mul_of_nonneg_right
    (show A*(1 + abs c) <= q by field_simp at matched; linarith only [matched]) he
  have bound : A*e + (1-q)*e <= A*dt := by
    linarith only [budget, cone, mul_le_mul_of_nonneg_left tilt hA.le]
  exact And.intro (le_of_mul_le_mul_left
    ((le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hq1) he)).trans bound) hA) bound

/-- Removing the matching condition can reverse the clock comparison. -/
theorem warpClockWithoutMatching :
    exists A q c dt x e u : Real, 0 < A /\ 0 < q /\ q <= 1 /\
      abs x <= e /\ 0 <= dt - c*x /\
      e^2 - u^2 + (u/q)^2 <= A^2 * (dt - c*x)^2 /\
      q/A < 1 + abs c /\ dt < e := by
  refine Exists.intro 1 (Exists.intro 1 (Exists.intro (1/4) (Exists.intro (3/4)
    (Exists.intro (-1) (Exists.intro 1 (Exists.intro 0 ?_))))))
  norm_num

end Connections

#print axioms Connections.warpClockBound
#print axioms Connections.warpClockWithoutMatching
