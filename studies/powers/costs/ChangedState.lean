import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace ChangedState

noncomputable section

-- Exact real arithmetic. The midpoint stage state is 1+q/32.
-- stage is the powered factor used in the second slope, before scaling by q/8.
def stage (q : Real) : Real := (1+q/32)^(1-8/(5*q))
def updated (q : Real) : Real := 1 + (q/16)*stage q
def endpoint (q : Real) : Real := updated q ^ (1/q)

-- Clear the denominator of the exponent by taking a positive integer power.
private theorem upperStage {q b : Real} (m : Int) (n : Nat)
    (hx : 0 < 1+q/32) (hb : 0 < b) (hn : 0 < (n:Real))
    (he : (1-8/(5*q))*(n:Real) = (m:Real))
    (h : (1+q/32)^m <= b^n) : stage q <= b := by
  have hp : 0 < stage q := Real.rpow_pos_of_pos hx _
  apply (Real.rpow_le_rpow_iff hp.le hb.le hn).mp
  rw [Real.rpow_natCast, Real.rpow_natCast]
  unfold stage
  rw [<- Real.rpow_mul_natCast hx.le, he, Real.rpow_intCast]
  exact h

-- Twice the state power is an integer in every case.
private theorem square {q : Real} (hq : Ne q 0) (hu : 0 < updated q) :
    endpoint q ^ (2*q) = updated q ^ 2 := by
  unfold endpoint
  rw [<- Real.rpow_mul hu.le, show 1/q * (2*q) = 2 by field_simp, Real.rpow_two]

private theorem posBound {q b t : Real} (k : Int) (hq : 0 < q)
    (ht : 0 < t) (hk : 2*q = (k:Real)) (hb : stage q <= b)
    (h : (1+(q/16)*b)^2 <= t^k) : endpoint q <= t := by
  have hx : 0 < 1+q/32 := by linarith
  have hs : 0 < stage q := Real.rpow_pos_of_pos hx _
  have hu : 0 < updated q := by
    unfold updated
    exact add_pos zero_lt_one (mul_pos (by linarith) hs)
  have hp : 0 < endpoint q := Real.rpow_pos_of_pos hu _
  have lim : updated q <= 1+(q/16)*b :=
    add_le_add_right (mul_le_mul_of_nonneg_left hb (by linarith)) _
  apply (Real.rpow_le_rpow_iff hp.le ht.le (show 0 < 2*q by linarith)).mp
  rw [square (ne_of_gt hq) hu, hk, Real.rpow_intCast]
  apply le_trans _ h
  simpa [pow_two] using mul_self_le_mul_self hu.le lim

-- For a negative q the update and decoding each reverse the inequality.
private theorem negBound {q b t : Real} (k : Int) (hq : q < 0)
    (ht : 0 < t) (hk : 2*q = (k:Real)) (hb : stage q <= b)
    (hp : 0 < 1+(q/16)*b)
    (h : t^k <= (1+(q/16)*b)^2) : endpoint q <= t := by
  have lim : 1+(q/16)*b <= updated q :=
    add_le_add_right (mul_le_mul_of_nonpos_left hb (by linarith)) _
  have hu := hp.trans_le lim
  have hy : 0 < endpoint q := Real.rpow_pos_of_pos hu _
  apply (Real.rpow_le_rpow_iff_of_neg ht hy (show 2*q < 0 by linarith)).mp
  rw [square (ne_of_lt hq) hu, hk, Real.rpow_intCast]
  apply h.trans
  simpa [pow_two] using mul_self_le_mul_self hp.le lim


private theorem upper200 : endpoint (-2) <= 10613771/10000000 := by
  have hs : stage (-2) <= 890324445/1000000000 := by
    apply upperStage (9) 5 <;> norm_num
  apply negBound (-4) (by norm_num) (by norm_num) (by norm_num) hs <;> norm_num

private theorem upper204 : endpoint (-1) <= 10613771/10000000 := by
  have hs : stage (-1) <= 920768515/1000000000 := by
    apply upperStage (13) 5 <;> norm_num
  apply negBound (-2) (by norm_num) (by norm_num) (by norm_num) hs <;> norm_num

private theorem upper208 : endpoint (-1/2) <= 10613771/10000000 := by
  have hs : stage (-1/2) <= 935996915/1000000000 := by
    apply upperStage (21) 5 <;> norm_num
  apply negBound (-1) (by norm_num) (by norm_num) (by norm_num) hs <;> norm_num

private theorem upper216 : endpoint (1/2) <= 10613771/10000000 := by
  have hs : stage (1/2) <= 966465951/1000000000 := by
    apply upperStage (-11) 5 <;> norm_num
  apply posBound (1) (by norm_num) (by norm_num) (by norm_num) hs
  norm_num

private theorem upper224 : endpoint (3/2) <= 10613771/10000000 := by
  have hs : stage (3/2) <= 996950690/1000000000 := by
    apply upperStage (-1) 15 <;> norm_num
  apply posBound (3) (by norm_num) (by norm_num) (by norm_num) hs
  norm_num

private theorem upper228 : endpoint (2) <= 10613788/10000000 := by
  have hs : stage (2) <= 1012198730/1000000000 := by
    apply upperStage (1) 5 <;> norm_num
  apply posBound (4) (by norm_num) (by norm_num) (by norm_num) hs
  norm_num

private theorem upper232 : endpoint (3) <= 10613771/10000000 := by
  have hs : stage (3) <= 1042705740/1000000000 := by
    apply upperStage (7) 15 <;> norm_num
  apply posBound (6) (by norm_num) (by norm_num) (by norm_num) hs
  norm_num

private theorem upper236 : endpoint (4) <= 10613771/10000000 := by
  have hs : stage (4) <= 1073226811/1000000000 := by
    apply upperStage (3) 5 <;> norm_num
  apply posBound (8) (by norm_num) (by norm_num) (by norm_num) hs
  norm_num

private theorem lower228 : 10613787/10000000 <= endpoint 2 := by
  have hs : 1012198729/1000000000 <= stage 2 := by
    have a : 0 < stage 2 := Real.rpow_pos_of_pos (by norm_num) _
    apply (Real.rpow_le_rpow_iff (by norm_num) a.le (by norm_num : (0:Real) < (5:Nat))).mp
    rw [Real.rpow_natCast, Real.rpow_natCast]
    unfold stage
    rw [<- Real.rpow_mul_natCast (by norm_num : 0 <= 1+(2:Real)/32),
      show (1-8/(5*(2:Real)))*(5:Nat) = 1 by norm_num, Real.rpow_one]
    norm_num
  have h : (10613787/10000000 : Real)^2 <= updated 2 := by unfold updated; linarith
  have hu : 0 < updated 2 := by linarith
  have he : 0 < endpoint 2 := Real.rpow_pos_of_pos hu _
  apply (Real.rpow_le_rpow_iff (by norm_num) he.le (by norm_num : (0:Real)<2)).mp
  rw [Real.rpow_two, Real.rpow_two]
  unfold endpoint
  rw [<- Real.rpow_mul_natCast hu.le, show (1/(2:Real))*(2:Nat) = 1 by norm_num,
    Real.rpow_one]
  exact h

private theorem miss {y E : Real} (hy : y <= 10613771/10000000)
    (hE : 10613788475341354/10000000000000000 <= E) : E < 1000000 * |y-E| := by
  rw [abs_of_neg (by linarith : y-E < 0)]
  linarith

-- Order of indices: 200, 204, 208, 216, 224, 228, 232, 236.
theorem classify (E : Real)
    (hE : 10613788475341354/10000000000000000 <= E)
    (hE' : E <= 10613788475341356/10000000000000000) :
    E < 1000000 * |endpoint (-2)-E| /\
    E < 1000000 * |endpoint (-1)-E| /\
    E < 1000000 * |endpoint (-1/2)-E| /\
    E < 1000000 * |endpoint (1/2)-E| /\
    E < 1000000 * |endpoint (3/2)-E| /\
    1000000 * |endpoint 2-E| <= E /\
    E < 1000000 * |endpoint (3)-E| /\
    E < 1000000 * |endpoint (4)-E| := by
  have good : 1000000 * |endpoint 2-E| <= E := by
    rw [abs_of_neg (by linarith [upper228] : endpoint 2-E < 0)]
    linarith [lower228]
  exact And.intro (miss upper200 hE) (And.intro (miss upper204 hE)
    (And.intro (miss upper208 hE) (And.intro (miss upper216 hE)
    (And.intro (miss upper224 hE) (And.intro good
    (And.intro (miss upper232 hE) (miss upper236 hE)))))))

end
end ChangedState
#print axioms ChangedState.classify
