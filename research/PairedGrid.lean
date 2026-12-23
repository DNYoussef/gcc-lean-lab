import EntropyBridge
import Warp.ExploreRegrid

/- The paired score in the first Warp Explorer. These are estimates
   on a sampled diagnostic, with no energy or speed interpretation. -/
open Finset Filter
noncomputable section
namespace Warp.Explore
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem channel {x y : Real} (hx : 0 < x) (hy : 0 < y)
    (hx2 : x <= 2) (hy2 : y <= 2) :
    4*(x-y)^2 + (3-(x+y))*(x-y)^4/3 + (x-y)^6/320 <= PathFloor.cost x y := by
  refine le_trans (add_le_add (add_le_add le_rfl ?_) ?_)
    (EntropyBridge.sixth_edge hx hy)
  . have den : 0 < 3*(x+y)^2 := by positivity
    apply le_of_mul_le_mul_right _ den
    rw [div_mul_cancel_of_imp (by intro h; exact (den.ne' h).elim)]
    linarith only [show 0 <= ((x+y)-2)^2*(x+y+1)*(x-y)^4 by positivity]
  . have m := max_le hx2 hy2
    have b : (x+y)^3 <= 4^3 := by gcongr; linarith
    have t := mul_le_mul m b (by positivity) (by norm_num)
    have den : 0 < 5*max x y*(x+y)^3 := by positivity
    apply le_of_mul_le_mul_right _ den
    rw [div_mul_cancel_of_imp (by intro h; exact (den.ne' h).elim)]
    linarith only [mul_le_mul_of_nonneg_right t (show 0 <= (x-y)^6 by positivity)]

/-- Reuse the sixth-order path bound for both positive margins. -/
theorem paired_sixth {x y : Real} (hx : safe x) (hy : safe y) :
    (x-y)^2 + (x-y)^4/12 + (x-y)^6/1280 <= edge x y := by
  have a := channel hx.1 hy.1 (by linarith [hx.2]) (by linarith [hy.2])
  have b := channel hx.2 hy.2 (by linarith [hx.1]) (by linarith [hy.1])
  unfold edge
  linarith only [a,b]

private theorem upper {u v d : Real} (hu : 0 < u) (hv : 0 < v)
    (rel : (u-v)^4 <= 36*(u*v)*d^4) :
    PathFloor.cost u v <= 4*(u-v)^2 + 12*d^4 := by
  refine (EdgeRemainder.quadratic_upper hu hv).trans ?_
  rw [add_mul]
  apply add_le_add le_rfl
  have den : 0 < 3*(u*v) := by positivity
  rw [div_mul_eq_mul_div]
  apply le_of_mul_le_mul_right _ den
  rw [div_mul_cancel_of_imp (by intro h; exact (den.ne' h).elim)]
  linarith only [rel]

private theorem local_bounds {x y : Real} (hy : 0 < y) (hxy : y <= x)
    (hx : x <= 1) (step : x-y <= y) :
    let e := edge (1-x^2) (1-y^2)
    And (4*(x-y)*(x^3-y^3) - (x-y)^4 <= 3*e)
        (3*e <= 4*(x-y)*(x^3-y^3) + 8*(x-y)^4) := by
  have xp := hy.trans_le hxy
  have p : 1 <= 2-x^2 := by nlinarith
  have q : 1 <= 2-y^2 := by nlinarith
  have rel : (x^2-y^2)^4 <= 36*(x^2*y^2)*(x-y)^4 := by
    have t : (x+y)^2 <= 6*(x*y) := by nlinarith
    have z := mul_self_le_mul_self (sq_nonneg _) t
    linarith only [mul_le_mul_of_nonneg_right z (show 0 <= (x-y)^4 by positivity)]
  have rel2 : ((2-x^2)-(2-y^2))^4 <= 36*((2-x^2)*(2-y^2))*(x-y)^4 := by
    have w := mul_le_mul p q (by norm_num) (by linarith)
    have z := mul_self_le_mul_self (sq_nonneg (x+y)) (show (x+y)^2 <= 4 by nlinarith)
    have u : (x+y)^2*(x+y)^2 <= 36*((2-x^2)*(2-y^2)) := by linarith
    linarith only [mul_le_mul_of_nonneg_right u (show 0 <= (x-y)^4 by positivity)]
  have a := upper (sq_pos_of_pos xp) (sq_pos_of_pos hy) rel
  have b := upper (by linarith : 0 < 2-x^2) (by linarith : 0 < 2-y^2) rel2
  have lo := paired_sixth (x:=1-x^2) (y:=1-y^2)
    (by constructor <;> nlinarith) (by constructor <;> nlinarith)
  constructor
  . linarith only [lo, show 0 <= (x^2-y^2)^4 by positivity,
      show 0 <= (x^2-y^2)^6 by positivity]
  . simp only [edge, sub_sub_cancel, show (1:Real)+(1-x^2) = 2-x^2 by ring,
      show (1:Real)+(1-y^2) = 2-y^2 by ring]
    linarith only [a,b]

def rootMargin (n : Nat) : Real := Real.sqrt (1/(n:Real))
def leading (n : Nat) : Real := 4*(1-rootMargin n)*(1-(rootMargin n)^3)/3

/-- Both bounds use the same endpoint as the linear ramp. -/
theorem curved_bounds {n : Nat} (hn : 0 < n) :
    And (leading n - (1/(n:Real))^2/3 <= score n (curved n))
        (score n (curved n) <= leading n + 8*(1/(n:Real))^2/3) := by
  let s := rootMargin n
  let d := (1-s)/(n:Real)
  let t (i : Nat) := 1-(i:Real)*d
  have hp : 0 < (n:Real) := by positivity
  have h1 : (1:Real) <= n := by exact_mod_cast hn
  have hs : 0 < s := by unfold s rootMargin; positivity
  have sq : s^2 = 1/(n:Real) := Real.sq_sqrt (by positivity)
  have hs1 : s <= 1 := by nlinarith [one_div_le_one_div_of_le (by norm_num : (0:Real)<1) h1]
  have hd : 0 <= d := div_nonneg (sub_nonneg.mpr hs1) hp.le
  have small : d <= 1/(n:Real) := div_le_div_of_nonneg_right (by linarith) hp.le
  have nd : (n:Real)*d = 1-s := by unfold d; field_simp
  have stop : t n = s := by unfold t; linarith
  let inc := fun i => (t i)^3 - (t (i+1))^3
  let value := fun i => 3*edge (curved n i) (curved n (i+1))
  have step (i : Nat) (hi : Membership.mem (range n) i) :
      And (4*d*inc i - d^4 <= value i) (value i <= 4*d*inc i + 8*d^4) := by
    have tr : s <= t (i+1) := by
      have hi' : ((i+1:Nat):Real) <= n := by exact_mod_cast mem_range.mp hi
      unfold t
      linarith only [nd, mul_le_mul_of_nonneg_right hi' hd]
    have unit : t i <= 1 := sub_le_self _ (by positivity)
    have diff : t i - t (i+1) = d := by simp only [t, Nat.cast_add, Nat.cast_one]; ring
    have h := local_bounds (hs.trans_le tr) (show t (i+1) <= t i by linarith) unit
      (by nlinarith only [diff,tr,sq,small,hs,hs1])
    dsimp only at h
    rw [diff] at h
    exact h
  have tel : (range n).sum inc = 1-s^3 := by
    rw [show inc = fun i => -((t (i+1))^3 - (t i)^3) by funext i; unfold inc; ring,
      sum_neg_distrib, sum_range_sub (fun i => (t i)^3), stop]
    simp [t]
  have low := sum_le_sum (s:=range n) (fun i hi => (step i hi).1)
  have high := sum_le_sum (s:=range n) (fun i hi => (step i hi).2)
  simp only [value, sum_sub_distrib, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul, <- mul_sum, tel] at low high
  have err : (n:Real)^2*d^4 <= (1/(n:Real))^2 := by
    have h : d^4 <= (1/(n:Real))^4 := by gcongr
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg (n:Real))).trans_eq ?_
    field_simp
  have core : (n:Real)*d*(1-s^3) = (1-s)*(1-s^3) := by rw [nd]
  change And (4*(1-s)*(1-s^3)/3 - _ <= _) (_ <= 4*(1-s)*(1-s^3)/3 + _)
  unfold score
  constructor
  . linarith only [mul_le_mul_of_nonneg_left low hp.le, err, core]
  . linarith only [mul_le_mul_of_nonneg_left high hp.le, err, core]

/-- The square-root regrid has finite paired limit 4/3, versus 1 on
    the linear ramp even though both agree at the two endpoints. -/
theorem curved_limit :
    Tendsto (fun n => score n (curved n)) atTop (nhds (4/3)) := by
  have h : Tendsto (fun n : Nat => 1/(n:Real)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have s : Tendsto rootMargin atTop (nhds 0) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h
  have main : Tendsto leading atTop (nhds (4/3)) := by
    have a := (tendsto_const_nhds (x:=(1:Real))).sub s
    have b := (tendsto_const_nhds (x:=(1:Real))).sub (s.pow 3)
    simpa [leading] using (((a.const_mul 4).mul b).div_const 3)
  have lo := main.sub ((h.pow 2).div_const 3)
  have hi := main.add (((h.pow 2).const_mul 8).div_const 3)
  simp only [zero_pow (by decide : Not (2 = 0)), zero_div, mul_zero, sub_zero, add_zero] at lo hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    ((eventually_gt_atTop (0:Nat)).mono (fun _ hn => (curved_bounds hn).1))
    ((eventually_gt_atTop (0:Nat)).mono (fun _ hn => (curved_bounds hn).2))

end Warp.Explore
#print axioms Warp.Explore.paired_sixth
#print axioms Warp.Explore.curved_bounds
#print axioms Warp.Explore.curved_limit
