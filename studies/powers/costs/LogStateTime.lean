import TimePowers

set_option autoImplicit false
namespace LogStateTime
open TimePowers
noncomputable section

-- h is chart width divided by the initial time Jacobian.
-- j is the initial Jacobian divided by the midpoint Jacobian.
-- The stage in log state is h/16. Its slope factor is exp(-h/10).
def decode (h j : Real) : Real := Real.exp (h/8*j*Real.exp (-(h/10)))

def power (p : Real) : Real :=
  decode (H p) (((1+(3/2:Real)^p)/2)^(1/p-1))

def result (i : Nat) : Real :=
  match i with
  | 12 => power (-2)
  | 52 => power (-1)
  | 92 => power (-1/2)
  | 132 => decode (Real.log (3/2)) (Real.sqrt (3/2))
  | 172 => power (1/2)
  | 252 => power (3/2)
  | 292 => power 2
  | 332 => power 3
  | 372 => power 4
  | _ => 0

private theorem low {z : Real} (hz : z <= 591/10000) :
    exactY < 1000000 * |Real.exp z - exactY| := by
  have h : Real.exp z <= 1061/1000 := by
    refine le_trans (Real.exp_le_exp.mpr hz) ?_
    refine le_trans (Real.exp_bound' (by norm_num : (0:Real) <= 591/10000)
      (by norm_num) (by decide : 0 < (4:Nat))) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith only [target.1, h, neg_le_abs (Real.exp z - exactY)]

private theorem high {z : Real} (hz : 5958/100000 <= z) :
    exactY < 1000000 * |Real.exp z - exactY| := by
  have h : 106139/100000 <= Real.exp z := by
    refine le_trans ?_ (Real.exp_le_exp.mpr hz)
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg
      (by norm_num : (0:Real) <= 5958/100000) 4)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith only [target.2, h, le_abs_self (Real.exp z - exactY)]

-- Seven cases are below the target. Bound the negative exponential
-- by the reciprocal of the linear lower bound on the positive one.
private theorem ceiling (p vl hl hu j : Real)
    (v : vl <= (3/2:Real)^p) (h : hl <= H p /\ H p <= hu)
    (hp : 1/p-1 <= 0) (vlp : 0 < vl) (hlp : 0 < hl)
    (jac : ((1+vl)/2)^(1/p-1) <= j)
    (cut : hu/8*j <= 591/10000 * (hl/10+1)) :
    exactY < 1000000 * |power p - exactY| := by
  have hh := hlp.trans_le h.1
  have hj := (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1+vl)/2)
    (show (1+vl)/2 <= (1+(3/2:Real)^p)/2 by linarith) hp).trans jac
  have hhu := hh.trans_le h.2
  have hjp : 0 < j := lt_of_lt_of_le (by positivity) hj
  unfold power decode
  apply low
  apply le_of_not_gt
  intro hbad
  have bad := mul_lt_mul_of_pos_right hbad (Real.exp_pos (H p/10))
  rw [mul_assoc (_ * _) (Real.exp _) (Real.exp _), <- Real.exp_add,
    neg_add_cancel, Real.exp_zero, mul_one] at bad
  apply (not_le_of_gt bad)
  refine le_trans ?_ (le_trans cut ?_)
  { gcongr
    exact h.2 }
  linarith only [h.1, Real.add_one_le_exp (H p/10)]

-- For two cases above the target a bound in the other direction is needed.
private theorem floor (h j a b k c : Real) (ha : 0 < a) (hk : 0 < k) (hc : 0 < c)
    (l : a <= h) (u : h <= b) (jac : k <= j)
    (hyp : c * Real.exp (b/10) <= 1) (cut : 5958/100000 <= a/8*k*c) :
    exactY < 1000000 * |decode h j - exactY| := by
  have hh := ha.trans_le l
  have hj := hk.trans_le jac
  have s : c <= Real.exp (-(h/10)) := by
    apply le_of_not_gt
    intro hbad
    have bad := mul_lt_mul_of_pos_right hbad (Real.exp_pos (h/10))
    rw [<- Real.exp_add, neg_add_cancel, Real.exp_zero] at bad
    apply (not_le_of_gt bad)
    exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [u])) hc.le) hyp
  unfold decode
  apply high
  apply le_trans cut
  gcongr

private theorem high132 : exactY < 1000000 * |result 132 - exactY| := by
  have a : 4054/10000 < Real.log (3/2) := by
    apply (Real.lt_log_iff_exp_lt (by norm_num : (0:Real) < 3/2)).mpr
    refine lt_of_le_of_lt (Real.exp_bound' (by norm_num : (0:Real) <= 4054/10000)
      (by norm_num) (by decide : 0 < (5:Nat))) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have b : Real.log (3/2) < 4056/10000 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num : (0:Real) < 3/2)).mpr
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg
      (by norm_num : (0:Real) <= 4056/10000) 5)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have j : 12247/10000 <= Real.sqrt (3/2) := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:Real) <= 3/2),
      Real.sqrt_nonneg (3/2)]
  apply floor _ _ _ _ _ (9602/10000) (by norm_num) (by norm_num) (by norm_num) a.le b.le j
  { refine le_trans (mul_le_mul_of_nonneg_left
      (Real.exp_bound' (by norm_num : (0:Real) <= 4056/10000/10) (by norm_num)
      (by decide : 0 < (4:Nat))) (by norm_num)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial] }
  norm_num

private theorem high172 : exactY < 1000000 * |result 172 - exactY| := by
  have v : 122474/100000 <= (3/2:Real)^(1/(2:Real)) /\
      (3/2:Real)^(1/(2:Real)) <= 122475/100000 := by
    apply box 1 2 <;> norm_num
  have h : 4494/10000 <= H (1/2) /\ H (1/2) <= 4496/10000 := by
    unfold H; constructor <;> linarith only [v.1, v.2]
  have j : 11123/10000 <= ((1+(3/2:Real)^(1/(2:Real)))/2)^(1/(1/2:Real)-1) := by
    rw [show (1:Real)/(1/2)-1 = 1 by norm_num, Real.rpow_one]
    linarith only [v.1]
  apply floor _ _ _ _ _ (956/1000) (by norm_num) (by norm_num) (by norm_num) h.1 h.2 j
  { refine le_trans (mul_le_mul_of_nonneg_left
      (Real.exp_bound' (by norm_num : (0:Real) <= 4496/10000/10) (by norm_num)
      (by decide : 0 < (4:Nat))) (by norm_num)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial] }
  norm_num

private theorem low12 : exactY < 1000000 * |result 12 - exactY| := by
  have v : 4444443/10000000 <= (3/2:Real)^((-2):Real) /\
      (3/2:Real)^((-2):Real) <= 4444446/10000000 := by
    apply box (-2) 1 <;> norm_num
  apply ceiling (-2) (4444443/10000000) (2777771/10000000) (2777784/10000000) (16292730/10000000) v.1
  { unfold H; constructor <;> linarith only [v.1, v.2] }
  { norm_num }
  { norm_num }
  { norm_num }
  { exact (box (a:=0) (-3) 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  norm_num

private theorem low52 : exactY < 1000000 * |result 52 - exactY| := by
  have v : 6666665/10000000 <= (3/2:Real)^((-1):Real) /\
      (3/2:Real)^((-1):Real) <= 6666668/10000000 := by
    apply box (-1) 1 <;> norm_num
  apply ceiling (-1) (6666665/10000000) (3333327/10000000) (3333340/10000000) (14400005/10000000) v.1
  { unfold H; constructor <;> linarith only [v.1, v.2] }
  { norm_num }
  { norm_num }
  { norm_num }
  { exact (box (a:=0) (-2) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  norm_num

private theorem low92 : exactY < 1000000 * |result 92 - exactY| := by
  have v : 8164964/10000000 <= (3/2:Real)^((-1/2):Real) /\
      (3/2:Real)^((-1/2):Real) <= 8164967/10000000 := by
    apply box (-1) 2 <;> norm_num
  apply ceiling (-1/2) (8164964/10000000) (3670062/10000000) (3670075/10000000) (13347086/10000000) v.1
  { unfold H; constructor <;> linarith only [v.1, v.2] }
  { norm_num }
  { norm_num }
  { norm_num }
  { exact (box (a:=0) (-3) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  norm_num

private theorem low252 : exactY < 1000000 * |result 252 - exactY| := by
  have v : 18371172/10000000 <= (3/2:Real)^((3/2):Real) /\
      (3/2:Real)^((3/2):Real) <= 18371175/10000000 := by
    apply box (3) 2 <;> norm_num
  apply ceiling (3/2) (18371172/10000000) (5580776/10000000) (5580789/10000000) (8899884/10000000) v.1
  { unfold H; constructor <;> linarith only [v.1, v.2] }
  { norm_num }
  { norm_num }
  { norm_num }
  { exact (box (a:=0) (-1) 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  norm_num

private theorem low292 : exactY < 1000000 * |result 292 - exactY| := by
  have v : 22499999/10000000 <= (3/2:Real)^((2):Real) /\
      (3/2:Real)^((2):Real) <= 22500001/10000000 := by
    apply box (2) 1 <;> norm_num
  apply ceiling (2) (22499999/10000000) (6249994/10000000) (6250007/10000000) (7844648/10000000) v.1
  { unfold H; constructor <;> linarith only [v.1, v.2] }
  { norm_num }
  { norm_num }
  { norm_num }
  { exact (box (a:=0) (-1) 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  norm_num

private theorem low332 : exactY < 1000000 * |result 332 - exactY| := by
  have v : 33749999/10000000 <= (3/2:Real)^((3):Real) /\
      (3/2:Real)^((3):Real) <= 33750001/10000000 := by
    apply box (3) 1 <;> norm_num
  apply ceiling (3) (33749999/10000000) (7916660/10000000) (7916673/10000000) (5934282/10000000) v.1
  { unfold H; constructor <;> linarith only [v.1, v.2] }
  { norm_num }
  { norm_num }
  { norm_num }
  { exact (box (a:=0) (-2) 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  norm_num

private theorem low372 : exactY < 1000000 * |result 372 - exactY| := by
  have v : 50624999/10000000 <= (3/2:Real)^((4):Real) /\
      (3/2:Real)^((4):Real) <= 50625001/10000000 := by
    apply box (4) 1 <;> norm_num
  apply ceiling (4) (50624999/10000000) (10156244/10000000) (10156257/10000000) (4352953/10000000) v.1
  { unfold H; constructor <;> linarith only [v.1, v.2] }
  { norm_num }
  { norm_num }
  { norm_num }
  { exact (box (a:=0) (-3) 4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  norm_num

theorem fail (i : Nat) (hi : Membership.mem [12,52,92,132,172,252,292,332,372] i) :
    TimePowers.exactY < 1000000 * |result i - TimePowers.exactY| := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exact low12
  exact low52
  exact low92
  exact high132
  exact high172
  exact low252
  exact low292
  exact low332
  exact low372

end
end LogStateTime
#print axioms LogStateTime.fail
