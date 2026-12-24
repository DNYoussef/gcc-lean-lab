import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

set_option autoImplicit false
namespace TimePowers
noncomputable section
variable {x p a b : Real}

theorem box (m : Int) (n : Nat) (hn : 0 < (n:Real)) (hp : p*n = m)
    (hx : 0 < x) (ha : 0 <= a) (hb : 0 <= b)
    (lo : a^n <= x^m) (hi : x^m <= b^n) :
    a <= x^p /\ x^p <= b := by
  have u := Real.rpow_nonneg hx.le p
  constructor
  { apply (Real.rpow_le_rpow_iff ha u hn).mp
    rw [Real.rpow_natCast, <- Real.rpow_mul hx.le, hp, Real.rpow_intCast]
    exact lo }
  { apply (Real.rpow_le_rpow_iff u hb hn).mp
    rw [<- Real.rpow_mul hx.le, hp, Real.rpow_intCast, Real.rpow_natCast]
    exact hi }

-- One explicit midpoint step in power time, retaining the original state.
-- The physical rate at the start is 1/8. All bounds below use rationals.
def H (p : Real) := ((3/2 : Real)^p - 1)/p
def endpoint (p : Real) : Real :=
  1 + H p / 8 * (((1+(3/2 : Real)^p)/2)^((1:Real)/p-1)) *
    ((1+H p/16)^(((-3):Real)/5))

def exactY : Real := (11/10:Real)^((5:Real)/8)
theorem target :
    10613788475341354/10000000000000000 <= exactY /\
    exactY <= 10613788475341356/10000000000000000 := by
  unfold exactY
  apply box 5 8 <;> norm_num

private theorem below (y : Real) (hy : y <= 106137/100000) :
    exactY < 1000000 * |y - exactY| := by
  linarith [target.1,neg_le_abs (y-exactY)]

private theorem above (y : Real) (hy : 106138/100000 <= y) :
    exactY < 1000000 * |y - exactY| := by
  linarith [target.2,le_abs_self (y-exactY)]

private theorem ceiling (p vl hl hu j s : Real)
    (v : vl <= (3/2 : Real)^p) (h : hl <= H p /\ H p <= hu)
    (hp : 1/p-1 <= 0) (vlp : 0 < vl) (hlp : 0 < hl)
    (jac : ((1+vl)/2)^(1/p-1) <= j) (state : (1+hl/16)^((-3:Real)/5) <= s)
    (cut : 1+hu/8*j*s <= 106137/100000) :
    exactY < 1000000 * |endpoint p - exactY| := by
  have hh := hlp.trans_le h.1
  have hj := (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1+vl)/2)
    (show (1+vl)/2 <= (1+(3/2:Real)^p)/2 by linarith) hp).trans jac
  have hs := (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1+hl/16)
    (show 1+hl/16 <= 1+H p/16 by linarith [h.1]) (by norm_num : (-3:Real)/5 <= 0)).trans state
  have hhu := hh.trans_le h.2
  have jp : 0 < j := lt_of_lt_of_le (by positivity) hj
  apply below
  apply le_trans _ cut
  unfold endpoint
  gcongr
  exact h.2

theorem fail20 : exactY < 1000000 * |endpoint (-2/1) - exactY| := by
  have v : (4444443/10000000) <= (3/2:Real)^(-2/(1:Real)) /\ (3/2:Real)^(-2/(1:Real)) <= (4444446/10000000) := by
    apply box (-2) 1 <;> norm_num
  apply ceiling (-2/1) (4444443/10000000) (2777771/10000000) (2777784/10000000) (16292730/10000000) (9897261/10000000) v.1
  { unfold H; constructor <;> linarith [v.1, v.2] }
  { norm_num }
  { norm_num }
  { norm_num }
  { exact (box (a:=0) (-3) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  { exact (box (a:=0) (-3) 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  { norm_num }

theorem fail60 : exactY < 1000000 * |endpoint (-1/1) - exactY| := by
  have v : (6666665/10000000) <= (3/2:Real)^(-1/(1:Real)) /\ (3/2:Real)^(-1/(1:Real)) <= (6666668/10000000) := by
    apply box (-1) 1 <;> norm_num
  apply ceiling (-1/1) (6666665/10000000) (3333327/10000000) (3333340/10000000) (14400005/10000000) (9877049/10000000) v.1
  { unfold H; constructor <;> linarith [v.1, v.2] }
  { norm_num }
  { norm_num }
  { norm_num }
  { exact (box (a:=0) (-2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  { exact (box (a:=0) (-3) 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  { norm_num }

theorem fail100 : exactY < 1000000 * |endpoint (-1/2) - exactY| := by
  have v : (8164964/10000000) <= (3/2:Real)^(-1/(2:Real)) /\ (3/2:Real)^(-1/(2:Real)) <= (8164967/10000000) := by
    apply box (-1) 2 <;> norm_num
  apply ceiling (-1/2) (8164964/10000000) (3670062/10000000) (3670075/10000000) (13347086/10000000) (9864851/10000000) v.1
  { unfold H; constructor <;> linarith [v.1, v.2] }
  { norm_num }
  { norm_num }
  { norm_num }
  { exact (box (a:=0) (-3) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  { exact (box (a:=0) (-3) 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  { norm_num }

theorem fail260 : exactY < 1000000 * |endpoint (3/2) - exactY| := by
  have v : (18371172/10000000) <= (3/2:Real)^(3/(2:Real)) /\ (3/2:Real)^(3/(2:Real)) <= (18371175/10000000) := by
    apply box (3) 2 <;> norm_num
  apply ceiling (3/2) (18371172/10000000) (5580776/10000000) (5580789/10000000) (8899884/10000000) (9796392/10000000) v.1
  { unfold H; constructor <;> linarith [v.1, v.2] }
  { norm_num }
  { norm_num }
  { norm_num }
  { exact (box (a:=0) (-1) 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  { exact (box (a:=0) (-3) 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  { norm_num }

theorem fail300 : exactY < 1000000 * |endpoint (2/1) - exactY| := by
  have v : (22499999/10000000) <= (3/2:Real)^(2/(1:Real)) /\ (3/2:Real)^(2/(1:Real)) <= (22500001/10000000) := by
    apply box (2) 1 <;> norm_num
  apply ceiling (2/1) (22499999/10000000) (6249994/10000000) (6250007/10000000) (7844648/10000000) (9772712/10000000) v.1
  { unfold H; constructor <;> linarith [v.1, v.2] }
  { norm_num }
  { norm_num }
  { norm_num }
  { exact (box (a:=0) (-1) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  { exact (box (a:=0) (-3) 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  { norm_num }

theorem fail340 : exactY < 1000000 * |endpoint (3/1) - exactY| := by
  have v : (33749999/10000000) <= (3/2:Real)^(3/(1:Real)) /\ (3/2:Real)^(3/(1:Real)) <= (33750001/10000000) := by
    apply box (3) 1 <;> norm_num
  apply ceiling (3/1) (33749999/10000000) (7916660/10000000) (7916673/10000000) (5934282/10000000) (9714397/10000000) v.1
  { unfold H; constructor <;> linarith [v.1, v.2] }
  { norm_num }
  { norm_num }
  { norm_num }
  { exact (box (a:=0) (-2) 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  { exact (box (a:=0) (-3) 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  { norm_num }

theorem fail380 : exactY < 1000000 * |endpoint (4/1) - exactY| := by
  have v : (50624999/10000000) <= (3/2:Real)^(4/(1:Real)) /\ (3/2:Real)^(4/(1:Real)) <= (50625001/10000000) := by
    apply box (4) 1 <;> norm_num
  apply ceiling (4/1) (50624999/10000000) (10156244/10000000) (10156257/10000000) (4352953/10000000) (9637477/10000000) v.1
  { unfold H; constructor <;> linarith [v.1, v.2] }
  { norm_num }
  { norm_num }
  { norm_num }
  { exact (box (a:=0) (-3) 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  { exact (box (a:=0) (-3) 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 }
  { norm_num }

theorem fail180 : exactY < 1000000 * |endpoint (1/2) - exactY| := by
  have v : 122474/100000 <= (3/2:Real)^(1/(2:Real)) /\
      (3/2:Real)^(1/(2:Real)) <= 122475/100000 := by
    apply box 1 2 <;> norm_num
  have h : 44948/100000 <= H (1/2) /\ H (1/2) <= 44950/100000 := by
    unfold H; constructor <;> linarith [v.1,v.2]
  have hn : 0 < H (1/2) := by linarith [h.1]
  have hs0 : 98345/100000 <= (1+44950/100000/16:Real)^((-3:Real)/5) := by
    exact (box (b:=1) (-3) 5 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hs := hs0.trans (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1+H (1/2)/16)
    (by linarith [h.2]) (by norm_num : (-3:Real)/5 <= 0))
  apply above
  unfold endpoint
  rw [show (1:Real)/(1/2)-1 = 1 by norm_num, Real.rpow_one]
  apply le_trans (b := 1+44948/100000/8*((1+122474/100000)/2)*(98345/100000))
  { norm_num }
  gcongr <;> linarith [h.1,v.1]

end
end TimePowers
#print axioms TimePowers.fail20
#print axioms TimePowers.fail60
#print axioms TimePowers.fail100
#print axioms TimePowers.fail260
#print axioms TimePowers.fail300
#print axioms TimePowers.fail340
#print axioms TimePowers.fail380
#print axioms TimePowers.fail180
#print axioms TimePowers.target
