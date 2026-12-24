import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed positive odds multiplier approximates halving the probability.
Definitions and arguments here adapt the earlier study's
[odds, update, discrepancy, carry_ratio and carry_minimax](https://github.com/DNYoussef/gcc-lean-lab/blob/4077b705877d992be2b71ff95e32149def436fd5/studies/connected/Matching%20equations/SaturationAndOdds.lean#L9-L98).
Agreement with that model follows by comparing definitions. This file imports
only Mathlib and proves no cross-module identification. -/

namespace Connections.OddsOptimum
open Real
noncomputable section

def odds (p : Real) := p / (1-p)
def update (r p : Real) := r*p / (r*p + (1-p))
def ratio (r p : Real) := odds (update r p) / odds (p/2)
def loss (r p : Real) := |log (ratio r p)|

/-- Only two priors are needed to measure the worst error, by 'bounds' below. -/
def worst (r : Real) := max (loss r (1/3)) (loss r (2/3))

/-- For a positive multiplier and an interior prior, both probabilities stay interior. -/
theorem interior {r p : Real} (hr : 0 < r) (hp : 0 < p) (hu : p < 1) :
    (0 < update r p /\ update r p < 1) /\ (0 < p/2 /\ p/2 < 1) := by
  have h := add_pos (mul_pos hr hp) (sub_pos.mpr hu)
  unfold update
  exact And.intro (And.intro (div_pos (mul_pos hr hp) h)
    (by field_simp; linarith)) (by constructor <;> linarith)

/-- The log of the ratio really is a difference of logs on this domain. -/
theorem logLoss {r p : Real} (hr : 0 < r) (hp : 0 < p) (hu : p < 1) :
    loss r p = |log (odds (update r p)) - log (odds (p/2))| := by
  have pos {x : Real} (h : 0 < x /\ x < 1) : 0 < odds x :=
    div_pos h.1 (sub_pos.mpr h.2)
  have a := (interior hr hp hu).1
  have b := (interior hr hp hu).2
  unfold loss ratio
  rw [log_div (pos a).ne' (pos b).ne']

theorem ratioFormula {r p : Real} (hr : 0 < r) (hp : 0 < p) (hu : p < 1) :
    ratio r p = r*(2-p)/(1-p) := by
  have plus := (add_pos (mul_pos hr hp) (sub_pos.mpr hu)).ne'
  have left := (sub_pos.mpr hu).ne'
  have right : Ne (1-p/2) 0 := by linarith
  have e : 1 - r*p / (r*p+(1-p)) = (1-p) / (r*p+(1-p)) := by
    field_simp
    ring
  unfold ratio odds update
  rw [e]
  field_simp

theorem endpoints {r : Real} (hr : 0 < r) :
    ratio r (1/3) = 5*r/2 /\ ratio r (2/3) = 4*r := by
  constructor <;> rw [ratioFormula hr (by norm_num) (by norm_num)] <;> ring

/-- The larger of the two endpoint errors bounds the entire interval. -/
theorem bounds {r p : Real} (hr : 0 < r) (ha : 1/3 <= p) (hb : p <= 2/3) :
    loss r p <= worst r := by
  have den : 0 < 1-p := by linarith
  have lo : 5*r/2 <= ratio r p := by
    rw [ratioFormula hr (by linarith) (by linarith)]
    field_simp
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr ha)]
  have hi : ratio r p <= 4*r := by
    rw [ratioFormula hr (by linarith) (by linarith)]
    field_simp
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hb)]
  have pos : 0 < 5*r/2 := by linarith
  unfold worst loss
  rw [(endpoints hr).1, (endpoints hr).2]
  apply abs_le.mpr
  constructor
  . exact le_trans (neg_le_neg (le_max_left _ _))
      (le_trans (neg_abs_le _) (log_le_log pos lo))
  . exact le_trans (log_le_log (lt_of_lt_of_le pos lo) hi)
      (le_trans (le_abs_self _) (le_max_right _ _))

/-- The endpoint-specific perfect multipliers are 2/5 and 1/4. -/
theorem exactMatches {r : Real} (hr : 0 < r) :
    (ratio r (1/3) = 1 <-> r = 2/5) /\ (ratio r (2/3) = 1 <-> r = 1/4) := by
  rw [(endpoints hr).1, (endpoints hr).2]
  constructor <;> constructor <;> intro h <;> linarith

def best : Real := sqrt ((2/5)*(1/4))

theorem location : 0 < best /\ best^2 = 1/10 /\ best < 1/3 := by
  have hp : 0 < best := Real.sqrt_pos.mpr (by norm_num)
  have sq : best^2 = 1/10 := by unfold best; rw [sq_sqrt (by norm_num)]; norm_num
  refine And.intro hp (And.intro sq ?_)
  by_contra! h
  nlinarith

/-- The two ratios at the optimum are reciprocal, so the signed logs cancel. -/
theorem balance : log (5*best/2) = -log (4*best) := by
  have hp := location.1
  have h : 5*best/2 * (4*best) = 1 := by linarith only [location.2.1]
  have a : 0 < 5*best/2 := by linarith
  have b : 0 < 4*best := by linarith
  have z := log_mul a.ne' b.ne'
  rw [h, log_one] at z
  linarith

/-- Both endpoint errors attain the same sharp bound. -/
theorem attained :
    loss best (1/3) = log (4*best) /\ loss best (2/3) = log (4*best) /\
    worst best = log (4*best) := by
  have hp := location.1
  have h : 1 < 4*best := by nlinarith [location.2.1]
  unfold worst loss
  rw [(endpoints hp).1, (endpoints hp).2, balance, abs_neg,
    abs_of_pos (log_pos h), max_self]
  exact And.intro rfl (And.intro rfl rfl)

/-- Every different positive multiplier loses strictly at one endpoint. -/
theorem unique {r : Real} (hr : 0 < r) (hne : Ne r best) :
    worst best < worst r := by
  rw [attained.2.2]
  unfold worst loss
  rw [(endpoints hr).1, (endpoints hr).2]
  have hp := location.1
  rcases lt_or_gt_of_ne hne with h | h
  . have z := log_lt_log (show 0 < 5*r/2 by linarith)
      (show 5*r/2 < 5*best/2 by linarith)
    rw [balance] at z
    exact lt_of_lt_of_le (by linarith : log (4*best) < -log (5*r/2))
      (le_trans (neg_le_abs _) (le_max_left _ _))
  . exact lt_of_lt_of_le (log_lt_log (by linarith) (show 4*best < 4*r by linarith))
      (le_trans (le_abs_self _) (le_max_right _ _))

/-- Among positive fixed multipliers, exactly one reaches this uniform tolerance. -/
theorem unrestricted {r : Real} (hr : 0 < r) :
    (forall p : Real, 1/3 <= p -> p <= 2/3 -> loss r p <= log (4*best)) <-> r = best := by
  constructor
  . intro h
    by_contra ne
    have e := unique hr ne
    rw [attained.2.2] at e
    exact (not_le.mpr e) (max_le (h _ le_rfl (by norm_num)) (h _ (by norm_num) le_rfl))
  . intro h p ha hb
    rw [h, <- attained.2.2]
    exact bounds location.1 ha hb

/-- The error at the floor exceeds the unrestricted minimum. -/
theorem floorValue :
    worst best < worst (1/3) /\ worst (1/3) = log (4/3) := by
  have h : (0:Real) < 1/3 := by norm_num
  refine And.intro (unique h location.2.2.ne') ?_
  unfold worst loss
  rw [(endpoints h).1, (endpoints h).2,
    show (5:Real)*(1/3)/2 = 5/6 by norm_num, show (4:Real)*(1/3) = 4/3 by norm_num,
    abs_of_neg (log_neg (by norm_num) (by norm_num)), <- log_inv,
    abs_of_pos (log_pos (by norm_num)), max_eq_right (log_le_log (by norm_num) (by norm_num))]

/-- Every multiplier strictly above the floor worsens the right endpoint. -/
theorem aboveFloor {r : Real} (hr : 1/3 < r) : worst (1/3) < worst r := by
  rw [floorValue.2]
  unfold worst loss
  rw [(endpoints (show 0 < r by linarith)).2]
  exact lt_of_lt_of_le (log_lt_log (by norm_num) (show 4/3 < 4*r by linarith))
    (le_trans (le_abs_self _) (le_max_right _ _))

/-- With a lower bound of one third, the floor is optimal. -/
theorem restricted {r : Real} (hr : 1/3 <= r) : worst (1/3) <= worst r := by
  rcases hr.eq_or_lt with h | h
  . rw [h]
  . exact (aboveFloor h).le

/-- A rational improvement, without evaluating a square root. -/
theorem checkFraction :
    worst (5/16) = log (32/25) /\ worst (5/16) < worst (1/3) := by
  have h : (0:Real) < 5/16 := by norm_num
  have e : worst (5/16) = log (32/25) := by
    unfold worst loss
    rw [(endpoints h).1, (endpoints h).2,
      show (5:Real)*(5/16)/2 = 25/32 by norm_num, show (4:Real)*(5/16) = 5/4 by norm_num,
      abs_of_neg (log_neg (by norm_num) (by norm_num)), <- log_inv,
      show Inv.inv ((25:Real)/32) = 32/25 by norm_num, abs_of_pos (log_pos (by norm_num)),
      max_eq_left (log_le_log (by norm_num) (by norm_num))]
  refine And.intro e ?_
  rw [e, floorValue.2]
  exact log_lt_log (by norm_num) (by norm_num)

end
end Connections.OddsOptimum
