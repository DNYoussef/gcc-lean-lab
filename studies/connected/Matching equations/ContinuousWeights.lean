import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A strict margin permits a continuous transition between the two extreme
   weights. We do not require a continuous optimizer at the threshold. -/
namespace ContinuousWeights
open intervalIntegral
noncomputable section

def P (d : Real -> Real) (a b : Real) :=
  intervalIntegral (fun x => max (d x) 0) a b MeasureTheory.volume

def N (d : Real -> Real) (a b : Real) :=
  intervalIntegral (fun x => max (-d x) 0) a b MeasureTheory.volume

theorem negative_iff {a b R : Real} (hab : a < b) (hR : 1 <= R)
    {d : Real -> Real} (hd : Continuous d) :
    (exists w : Real -> Real, Continuous w /\ (forall x, 1 <= w x /\ w x <= R) /\
      intervalIntegral (fun x => w x * d x) a b MeasureTheory.volume < 0) <->
    P d a b < R * N d a b := by
  let ideal := fun x => max (d x) 0 - R * max (-d x) 0
  have cp : Continuous (fun x => max (d x) 0) := hd.max continuous_const
  have cn : Continuous (fun x => max (-d x) 0) := hd.neg.max continuous_const
  have cr : Continuous (fun x => R * max (-d x) 0) := continuous_const.mul cn
  have ci : Continuous ideal := cp.sub cr
  have area : intervalIntegral ideal a b MeasureTheory.volume = P d a b - R * N d a b := by
    unfold ideal P N
    rw [integral_sub (cp.intervalIntegrable _ _) (cr.intervalIntegrable _ _), integral_const_mul]
  constructor
  . intro ok
    cases ok; rename_i w h
    apply sub_neg.mp
    rw [<- area]
    apply lt_of_le_of_lt _ h.2.2
    refine integral_mono_on hab.le (ci.intervalIntegrable _ _) ((h.1.mul hd).intervalIntegrable _ _) ?_
    intro x _
    rcases le_total 0 (d x) with pos | neg
    . rw [max_eq_left pos, max_eq_right (neg_nonpos.mpr pos), mul_zero, sub_zero]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (h.2.1 x).1 pos
    rw [max_eq_right neg, max_eq_left (neg_nonneg.mpr neg), mul_neg, zero_sub, neg_neg]
    exact mul_le_mul_of_nonpos_right (h.2.1 x).2 neg
  intro strict
  have length := sub_pos.mpr hab
  have posR : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let eta := (R * N d a b - P d a b) / (2 * (b-a) * R)
  have pos : 0 < eta := div_pos (sub_pos.mpr strict) (mul_pos (mul_pos zero_lt_two length) posR)
  let w := fun x => 1 + (R-1) * min 1 (max (-d x) 0 / eta)
  have continuous : Continuous w :=
    continuous_const.add (continuous_const.mul (continuous_const.min (cn.div_const eta)))
  have range (x : Real) : 1 <= w x /\ w x <= R := by
    have unit : 0 <= min 1 (max (-d x) 0 / eta) :=
      le_min zero_le_one (div_nonneg (le_max_right _ _) pos.le)
    unfold w
    constructor
    . exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hR) unit)
    linarith only [mul_le_mul_of_nonneg_left (min_le_left 1 (max (-d x) 0 / eta)) (sub_nonneg.mpr hR)]
  refine Exists.intro w (And.intro continuous (And.intro range ?_))
  have bound (x : Real) : w x * d x <= ideal x + R * eta := by
    have slack := (mul_pos posR pos).le
    unfold ideal
    rcases le_total 0 (d x) with plus | minus
    . unfold w
      rw [max_eq_left plus, max_eq_right (neg_nonpos.mpr plus), zero_div,
        min_eq_right zero_le_one, mul_zero, add_zero, one_mul, mul_zero, sub_zero]
      exact le_add_of_nonneg_right slack
    rw [max_eq_right minus, max_eq_left (neg_nonneg.mpr minus), mul_neg, zero_sub, neg_neg]
    rcases le_total eta (-d x) with far | near
    . have high : w x = R := by
        unfold w
        rw [max_eq_left (neg_nonneg.mpr minus), min_eq_left ((one_le_div pos).mpr far)]
        ring
      rw [high]
      exact le_add_of_nonneg_right slack
    have first := mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans (range x).1) minus
    linarith only [first, mul_le_mul_of_nonneg_left near posR.le]
  refine lt_of_le_of_lt (integral_mono_on (g := fun x => ideal x + R * eta) hab.le
    ((continuous.mul hd).intervalIntegrable _ _) ((ci.add continuous_const).intervalIntegrable _ _)
    (fun x _ => bound x)) ?_
  rw [integral_add (g := fun _ => R * eta) (ci.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    area, integral_const, smul_eq_mul]
  have half : (b-a)*(R*eta) = (R * N d a b - P d a b)/2 := by
    unfold eta
    field_simp
  linarith only [strict, half]

end
#print axioms negative_iff
end ContinuousWeights
