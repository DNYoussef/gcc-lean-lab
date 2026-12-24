import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Round trips and a derivative check for signed logarithmic coordinates. -/
namespace Connections.RealCharts
noncomputable section
open Real Set

def shifted (e x : Real) :=
  if x < 0 then -log (-x+e) else if 0 < x then log (x+e) else 0

def unpack (u : Real) :=
  if u < 0 then -exp (-u) else if 0 < u then exp u else 0

/-- Zero and one minus the offset have the same coordinate. -/
theorem collision {e : Real} (h : e < 1) : Not (Function.Injective (shifted e)) := by
  intro inj
  have hit : shifted e (1-e) = shifted e 0 := by
    simp [shifted, show 0 < 1-e by linarith, show Not (1-e < 0) by linarith]
  have := inj hit
  linarith

theorem smallPositive {e x : Real} (he : 0 <= e) (hx : 0 < x) (h : x+e < 1) :
    unpack (shifted e x) < 0 := by
  have neg := log_neg (by linarith : 0 < x+e) h
  simp [shifted, unpack, hx, not_lt.mpr hx.le, neg, exp_pos]

theorem smallNegative {e x : Real} (he : 0 <= e) (hx : x < 0) (h : -x+e < 1) :
    0 < unpack (shifted e x) := by
  have neg := log_neg (by linarith : 0 < -x+e) h
  have pos := neg_pos.mpr neg
  simp [shifted, unpack, hx, pos, not_lt.mpr pos.le, exp_pos]

theorem largeNegative {e x : Real} (hx : x < 0) (h : 1 < -x+e) :
    unpack (shifted e x) = x-e := by
  have neg := neg_lt_zero.mpr (log_pos h)
  unfold shifted unpack
  rw [if_pos hx, if_pos neg, neg_neg, exp_log (by linarith : 0 < -x+e)]
  ring

/-- On the negative branch the extra sign reverses the derivative of log magnitude. -/
theorem negativeSlope {e x : Real} (he : 0 <= e) (hx : x < 0) :
    HasDerivAt (shifted e) (1 / (-x+e)) x := by
  have g := ((((hasDerivAt_id' x).neg).add_const e).log (by dsimp; linarith)).neg
  simp only [neg_div,neg_neg] at g
  apply g.congr_of_eventuallyEq
  apply Filter.eventually_of_mem (gt_mem_nhds hx)
  intro t ht
  exact if_pos (show t < 0 from ht)

/-- Blend the original state with a chart update whose increment is zero. -/
def blend (enc dec : Real -> Real) (k x : Real) :=
  (1-k)*x + k*dec (enc x + 0)

theorem blendTest (enc dec : Real -> Real) (k x : Real) :
    blend enc dec k x = x <-> k = 0 \/ dec (enc x) = x := by
  unfold blend
  rw [add_zero, <- sub_eq_zero, show (1-k)*x + k*dec (enc x) - x =
    k*(dec (enc x)-x) by ring, mul_eq_zero, sub_eq_zero]

def encode (x : Real) := if x < 0 then -log (1-x) else log (1+x)
def decode (u : Real) := if u < 0 then 1-exp (-u) else exp u-1

theorem physical (x : Real) : decode (encode x) = x := by
  unfold encode decode
  by_cases h : x < 0
  . rw [if_pos h, if_pos (neg_lt_zero.mpr (log_pos (by linarith : 1 < 1-x))),
        neg_neg, exp_log (by linarith : 0 < 1-x)]
    ring
  . rw [if_neg h, if_neg (not_lt.mpr (log_nonneg (by linarith : 1 <= 1+x))),
        exp_log (by linarith : 0 < 1+x)]
    ring

theorem coordinate (u : Real) : encode (decode u) = u := by
  unfold encode decode
  by_cases h : u < 0
  . have gt := one_lt_exp_iff.mpr (neg_pos.mpr h)
    rw [if_pos h, if_pos (by linarith : 1-exp (-u) < 0),
        sub_sub_cancel, log_exp, neg_neg]
  . have ge := one_le_exp_iff.mpr (le_of_not_gt h)
    rw [if_neg h, if_neg (by linarith : Not (exp u-1 < 0)),
        add_sub_cancel, log_exp]

def scale : Equiv Real Real := Equiv.mk decode encode coordinate physical

theorem zeroStep (k x : Real) : blend encode decode k x = x :=
  (blendTest _ _ _ _).mpr (Or.inr (physical x))

/-- Differentiate both branches. At zero the two one-sided derivatives agree. -/
theorem derivative (x : Real) : HasDerivAt encode (1/(1+|x|)) x := by
  have left : forall t : Real, t <= 0 -> encode t = -log (1-t) := by
    intro t ht
    rcases ht.eq_or_lt with h | h
    . simp [h,encode]
    . simp [encode,h]
  have right : forall t : Real, 0 <= t -> encode t = log (1+t) :=
    fun t ht => if_neg (not_lt.mpr ht)
  rcases lt_trichotomy x 0 with h | h | h
  . have g := (((hasDerivAt_id' x).const_sub 1).log (by dsimp; linarith)).neg
    rw [abs_of_neg h, <- sub_eq_add_neg]
    simp only [neg_div,neg_neg] at g
    exact g.congr_of_eventuallyEq (Filter.eventually_of_mem (gt_mem_nhds h)
      (fun t ht => left t (le_of_lt ht)))
  . subst x
    have l : HasDerivWithinAt encode 1 (Iic 0) 0 := by
      have g := (((hasDerivAt_id' (0:Real)).const_sub 1).log (by norm_num)).neg
      norm_num at g
      exact g.hasDerivWithinAt.congr left (left _ le_rfl)
    have r : HasDerivWithinAt encode 1 (Ici 0) 0 := by
      have g := ((hasDerivAt_id' (0:Real)).const_add 1).log (by norm_num)
      norm_num at g
      exact g.hasDerivWithinAt.congr right (right _ le_rfl)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ, abs_zero, add_zero, div_one] using l.union r
  . rw [abs_of_pos h]
    have g := ((hasDerivAt_id' x).const_add 1).log (by dsimp; linarith)
    exact g.congr_of_eventuallyEq (Filter.eventually_of_mem (lt_mem_nhds h)
      (fun t ht => right t (le_of_lt ht)))

theorem transformed {y : Real -> Real} {v t : Real} (h : HasDerivAt y v t) :
    HasDerivAt (fun s => encode (y s)) (v / (1+|y t|)) t := by
  simpa only [div_eq_mul_inv, one_mul, mul_comm, Function.comp_def] using (derivative (y t)).comp t h

end
end Connections.RealCharts
