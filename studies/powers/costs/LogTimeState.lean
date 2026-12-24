import TimePowers
import Mathlib.Tactic.FieldSimp

namespace LogTimeState
noncomputable section
open TimePowers

def L : Real := Real.log (3/2)
def D : Real := L * Real.sqrt (3/2) / 8
def S (q : Real) : Real := (1+q*L/16)^((1:Real)-8/(5*q))
def U (q : Real) : Real := 1+q*(D*S q)
def endpoint (q : Real) : Real := U q ^ (1/q)

def result (i : Nat) : Real :=
  match i with
  | 120 => endpoint (-2)
  | 124 => endpoint (-1)
  | 128 => endpoint (-1/2)
  | 136 => endpoint (1/2)
  | 144 => endpoint (3/2)
  | 148 => endpoint 2
  | 152 => endpoint 3
  | 156 => endpoint 4
  | _ => 0

private theorem logLo : 40545/100000 <= L := by
  apply le_of_lt
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0:Real) < 3/2)).mpr
  refine lt_of_le_of_lt (Real.exp_bound' (by norm_num : (0:Real) <= 40545/100000)
      (by norm_num) (by decide : 0 < (6:Nat))) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem logHi : L <= 40548/100000 := by
  apply le_of_lt
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0:Real) < 3/2)).mpr
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num :
      (0:Real) <= 40548/100000) 6)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem dLo : 62069/1000000 <= D := by
  have sq : 12247/10000 <= Real.sqrt (3/2) := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:Real) <= 3/2),Real.sqrt_nonneg (3/2)]
  have h := mul_le_mul logLo sq (by norm_num) (show 0 <= L by linarith only [logLo])
  unfold D
  linarith only [h]

private theorem dHi : D <= 62079/1000000 := by
  have sq : Real.sqrt (3/2) <= 12248/10000 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:Real) <= 3/2)]
  have h := mul_le_mul logHi sq (Real.sqrt_nonneg _) (by norm_num)
  unfold D
  linarith only [h]

private theorem square (q : Real) (hn : Ne q 0) (hu : 0 < U q) :
    endpoint q ^ (2*q) = U q ^ 2 := by
  unfold endpoint
  rw [<- Real.rpow_mul hu.le, show 1/q * (2*q) = 2 by field_simp, Real.rpow_two]

private theorem posBound (q bound : Real) (j : Int) (hq : 0 < q)
    (hj : 2*q = (j:Real)) (hs : S q <= bound)
    (test : (1+q*(62079/1000000*bound))^2 <= (10613/10000:Real)^j) :
    exactY < 1000000 * |endpoint q - exactY| := by
  have hl : 0 < L := by linarith only [logLo]
  have hd : 0 < D := by linarith only [dLo]
  have hp : 0 < S q := Real.rpow_pos_of_pos (by positivity) _
  have hu : 0 < U q := by unfold U; positivity
  have lim : U q <= 1+q*(62079/1000000*bound) := by
    unfold U
    gcongr
    exact dHi
  have upper : endpoint q <= 10613/10000 := by
    have he : 0 < endpoint q := Real.rpow_pos_of_pos hu _
    apply (Real.rpow_le_rpow_iff he.le (by norm_num) (show 0 < 2*q by positivity)).mp
    rw [square q hq.ne' hu, hj, Real.rpow_intCast]
    apply le_trans _ test
    simpa [pow_two] using mul_self_le_mul_self hu.le lim
  linarith only [upper,target.1,neg_le_abs (endpoint q-exactY)]

private theorem negBound (q bound : Real) (j : Int) (hq : q < 0) (hmin : -2 <= q)
    (hj : 2*q = (j:Real)) (hb : 0 < bound) (hs : bound <= S q)
    (test : (1+q*(62069/1000000*bound))^2 <= (10614/10000:Real)^j) :
    exactY < 1000000 * |endpoint q - exactY| := by
  have hl : 0 < L := by linarith only [logLo]
  have hd : 0 < D := by linarith only [dLo]
  have base : 0 < 1+q*L/16 := by nlinarith only [logHi,mul_le_mul_of_nonneg_right hmin hl.le]
  have power : 0 <= 1-8/(5*q) := by
    have dn : 8/(5*q) <= 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)
    linarith
  have small : S q <= 1 := Real.rpow_le_one base.le
    (by nlinarith only [mul_neg_of_neg_of_pos hq hl]) power
  have ds : D*S q <= 62079/1000000 := by
    linarith only [mul_le_mul_of_nonneg_left small hd.le,dHi]
  have hu : 0 < U q := by
    unfold U
    nlinarith only [mul_le_mul_of_nonpos_left ds hq.le,hmin]
  have lim : U q <= 1+q*(62069/1000000*bound) := by
    unfold U
    exact add_le_add_right (mul_le_mul_of_nonpos_left (mul_le_mul dLo hs hb.le hd.le) hq.le) _
  have lower : 10614/10000 <= endpoint q := by
    have he : 0 < endpoint q := Real.rpow_pos_of_pos hu _
    apply (Real.rpow_le_rpow_iff_of_neg he (by norm_num : (0:Real) < 10614/10000) (show 2*q < 0 by linarith)).mp
    rw [square q hq.ne hu, hj, Real.rpow_intCast]
    apply le_trans _ test
    simpa [pow_two] using mul_self_le_mul_self hu.le lim
  linarith only [lower,target.2,le_abs_self (endpoint q-exactY)]

private theorem miss120 : exactY < 1000000 * |endpoint (-2) - exactY| := by
  apply negBound (-2) (91062/100000) (-4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
  unfold S
  apply le_trans _ (Real.rpow_le_rpow (x:=(1+(-2)*40548/100000/16)) (by norm_num) (by linarith only [logHi]) (by norm_num : 0 <= ((1:Real)-8/(5*(-2)))))
  exact (box (a:=91062/100000) (x:=(1+(-2)*40548/100000/16)) (p:=((1:Real)-8/(5*(-2)))) (b:=2) 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

private theorem miss124 : exactY < 1000000 * |endpoint (-1) - exactY| := by
  apply negBound (-1) (93543/100000) (-2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
  unfold S
  apply le_trans _ (Real.rpow_le_rpow (x:=(1+(-1)*40548/100000/16)) (by norm_num) (by linarith only [logHi]) (by norm_num : 0 <= ((1:Real)-8/(5*(-1)))))
  exact (box (a:=93543/100000) (x:=(1+(-1)*40548/100000/16)) (p:=((1:Real)-8/(5*(-1)))) (b:=2) 13 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

private theorem miss128 : exactY < 1000000 * |endpoint (-1/2) - exactY| := by
  apply negBound (-1/2) (94784/100000) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
  unfold S
  apply le_trans _ (Real.rpow_le_rpow (x:=(1+(-1/2)*40548/100000/16)) (by norm_num) (by linarith only [logHi]) (by norm_num : 0 <= ((1:Real)-8/(5*(-1/2)))))
  exact (box (a:=94784/100000) (x:=(1+(-1/2)*40548/100000/16)) (p:=((1:Real)-8/(5*(-1/2)))) (b:=2) 21 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

private theorem miss136 : exactY < 1000000 * |endpoint (1/2) - exactY| := by
  apply posBound (1/2) (97269/100000) (1) (by norm_num) (by norm_num) _ (by norm_num)
  unfold S
  apply le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:Real) < (1+(1/2)*40545/100000/16)) (by linarith only [logLo]) (by norm_num : ((1:Real)-8/(5*(1/2))) <= 0)) _
  exact (box (b:=97269/100000) (x:=(1+(1/2)*40545/100000/16)) (p:=((1:Real)-8/(5*(1/2)))) (a:=0) (-11) 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

private theorem miss144 : exactY < 1000000 * |endpoint (3/2) - exactY| := by
  apply posBound (3/2) (99752/100000) (3) (by norm_num) (by norm_num) _ (by norm_num)
  unfold S
  apply le_trans (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:Real) < (1+(3/2)*40545/100000/16)) (by linarith only [logLo]) (by norm_num : ((1:Real)-8/(5*(3/2))) <= 0)) _
  exact (box (b:=99752/100000) (x:=(1+(3/2)*40545/100000/16)) (p:=((1:Real)-8/(5*(3/2)))) (a:=0) (-1) 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

private theorem miss148 : exactY < 1000000 * |endpoint (2) - exactY| := by
  apply posBound (2) (100994/100000) (4) (by norm_num) (by norm_num) _ (by norm_num)
  unfold S
  apply le_trans (Real.rpow_le_rpow (by linarith only [logLo]) (by linarith only [logHi] : 1+(2)*L/16 <= (1+(2)*40548/100000/16)) (by norm_num : 0 <= ((1:Real)-8/(5*(2))))) _
  exact (box (b:=100994/100000) (x:=(1+(2)*40548/100000/16)) (p:=((1:Real)-8/(5*(2)))) (a:=0) (1) 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

private theorem miss152 : exactY < 1000000 * |endpoint (3) - exactY| := by
  apply posBound (3) (103479/100000) (6) (by norm_num) (by norm_num) _ (by norm_num)
  unfold S
  apply le_trans (Real.rpow_le_rpow (by linarith only [logLo]) (by linarith only [logHi] : 1+(3)*L/16 <= (1+(3)*40548/100000/16)) (by norm_num : 0 <= ((1:Real)-8/(5*(3))))) _
  exact (box (b:=103479/100000) (x:=(1+(3)*40548/100000/16)) (p:=((1:Real)-8/(5*(3)))) (a:=0) (7) 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

private theorem miss156 : exactY < 1000000 * |endpoint (4) - exactY| := by
  apply posBound (4) (105965/100000) (8) (by norm_num) (by norm_num) _ (by norm_num)
  unfold S
  apply le_trans (Real.rpow_le_rpow (by linarith only [logLo]) (by linarith only [logHi] : 1+(4)*L/16 <= (1+(4)*40548/100000/16)) (by norm_num : 0 <= ((1:Real)-8/(5*(4))))) _
  exact (box (b:=105965/100000) (x:=(1+(4)*40548/100000/16)) (p:=((1:Real)-8/(5*(4)))) (a:=0) (3) 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

theorem fail (i : Nat) (hi : Membership.mem [120,124,128,136,144,148,152,156] i) :
    TimePowers.exactY < 1000000 * |result i - TimePowers.exactY| := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h | h | h | h | h | h | h | h
  next => subst i; exact miss120
  next => subst i; exact miss124
  next => subst i; exact miss128
  next => subst i; exact miss136
  next => subst i; exact miss144
  next => subst i; exact miss148
  next => subst i; exact miss152
  next => subst i; exact miss156

end
end LogTimeState
#print axioms LogTimeState.fail

