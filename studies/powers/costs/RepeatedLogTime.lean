import TimePowers
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
namespace RepeatedLogTime
noncomputable section

def power (y : Real) := y ^ ((-3:Real)/5)
-- The log-time grid has physical coordinates (3/2)^(i/N).
-- Doubling N places starts at even indices and midpoint times at odd indices.
def clock (N i : Nat) := (3/2:Real)^((i:Real)/(N:Real))
def weight (N i : Nat) := Real.log (3/2) * clock (2*N) i
def run (N : Nat) : Nat -> Real
  | 0 => 1
  | i+1 =>
    let y := run N i
    let mid := y + weight N (2*i) * power y / ((16*N:Nat):Real)
    y + weight N (2*i+1) * power mid / ((8*N:Nat):Real)
def result (i : Nat) : Real :=
  if i = 141 then run 2 2 else if i = 142 then run 4 4 else run 8 8

-- Box, fifth, root and advance reuse the ordinary-state interval argument.
def S : Nat := 1000000000
def Box (l u : Nat) (y : Real) := (l:Real) <= y*S /\ y*S <= (u:Real)
variable {l u p q a b r s L U N j : Nat} {y : Real}

theorem fifth (hy : 0 < y) : (power y)^5 * y^3 = 1 := by
  rw [power, <- Real.rpow_mul_natCast hy.le, show (-3:Real)/5*((5:Nat):Real) =
    -((3:Nat):Real) by norm_num, Real.rpow_neg hy.le, Real.rpow_natCast]
  field_simp

theorem root (h : Box l u y) (hp : 0 < l)
    (lo : p^5*u^3 <= S^8) (hi : S^8 <= q^5*l^3) : Box p q (power y) := by
  have sl : 0 < (S:Real) := by norm_num [S]
  have ls : 0 < (l:Real) := by exact_mod_cast hp
  have ys := lt_of_lt_of_le ls h.1
  have hy := pos_of_mul_pos_left ys sl.le
  have eq : (power y*S)^5 * (y*S)^3 = (S:Real)^8 := by
    calc
      _ = ((power y)^5*y^3)*S^8 := by ring
      _ = _ := by rw [fifth hy, one_mul]
  have odd : Odd (5:Nat) := by decide
  constructor
  next =>
    apply odd.pow_le_pow.mp
    apply le_of_mul_le_mul_right _ (pow_pos ys 3)
    rw [eq]
    calc
      _ <= (p:Real)^5 * (u:Real)^3 :=
        mul_le_mul_of_nonneg_left ((show Odd (3:Nat) by decide).pow_le_pow.mpr h.2) (by positivity)
      _ <= _ := by exact_mod_cast lo
  next =>
    apply odd.pow_le_pow.mp
    apply le_of_mul_le_mul_right _ (pow_pos ys 3)
    rw [eq]
    calc
      _ <= (q:Real)^5 * (l:Real)^3 := by exact_mod_cast hi
      _ <= _ := mul_le_mul_of_nonneg_left ((show Odd (3:Nat) by decide).pow_le_pow.mpr h.1)
        (by positivity)

theorem advance {d : Nat} {v : Real} (h : Box l u y) (hv : Box p q v) (hd : 0 < d)
    (lo : d*a <= d*l+p) (hi : d*u+q <= d*b) : Box a b (y + v/d) := by
  have dp : 0 < (d:Real) := by exact_mod_cast hd
  have low : (d:Real)*a <= (d:Real)*l+p := by exact_mod_cast lo
  have high : (d:Real)*u+q <= (d:Real)*b := by exact_mod_cast hi
  have eq : (d:Real)*((y+v/d)*S) = (d:Real)*(y*S)+v*S := by field_simp
  constructor
  next =>
    apply le_of_mul_le_mul_left _ dp
    rw [eq]
    exact low.trans (add_le_add (mul_le_mul_of_nonneg_left h.1 dp.le) hv.1)
  next =>
    apply le_of_mul_le_mul_left _ dp
    rw [eq]
    exact (add_le_add (mul_le_mul_of_nonneg_left h.2 dp.le) hv.2).trans high


theorem logBounds : Box 405465100 405465120 (Real.log (3/2)) := by
  have lo : 405465100/1000000000 < Real.log (3/2) := by
    apply (Real.lt_log_iff_exp_lt (by norm_num : (0:Real) < 3/2)).mpr
    refine lt_of_le_of_lt (Real.exp_bound' (by norm_num : (0:Real) <= 405465100/1000000000)
      (by norm_num) (by decide : 0 < (10:Nat))) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hi : Real.log (3/2) < 405465120/1000000000 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num : (0:Real) < 3/2)).mpr
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num :
      (0:Real) <= 405465120/1000000000) 10)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  unfold Box S
  constructor <;> push_cast <;> linarith only [lo,hi]

theorem product {v : Real} (h : Box l u y) (hv : Box p q v)
    (lo : a*S <= l*p) (hi : u*q <= b*S) : Box a b (y*v) := by
  have sp : 0 < (S:Real) := by norm_num [S]
  have eq : y*v*S*S = (y*S)*(v*S) := by ring
  constructor
  next =>
    apply le_of_mul_le_mul_right _ sp
    rw [eq]
    exact le_trans (show (a:Real)*S <= (l:Real)*p by exact_mod_cast lo)
      (mul_le_mul h.1 hv.1 (by positivity) ((Nat.cast_nonneg _).trans h.1))
  next =>
    apply le_of_mul_le_mul_right _ sp
    rw [eq]
    exact le_trans (mul_le_mul h.2 hv.2 ((Nat.cast_nonneg _).trans hv.1) (by positivity))
      (by exact_mod_cast hi)
theorem clockBox {n i : Nat} (hn : 0 < n)
    (lo : l^n * 2^i <= 3^i*S^n) (hi : 3^i*S^n <= u^n * 2^i) :
    Box l u (clock n i) := by
  have np : 0 < (n:Real) := by exact_mod_cast hn
  have cp : 0 <= clock n i*S := by unfold clock; positivity
  have e : (clock n i*S)^n * 2^i = (3:Real)^i*S^n := by
    unfold clock
    rw [mul_pow, <- Real.rpow_mul_natCast (by norm_num : (0:Real) <= 3/2),
        div_mul_cancel_of_imp (by intro h; exact False.elim (np.ne' h)),
        Real.rpow_natCast, div_pow]
    field_simp
  constructor
  next =>
    apply (Real.rpow_le_rpow_iff (Nat.cast_nonneg l) cp np).mp
    rw [Real.rpow_natCast, Real.rpow_natCast]
    apply le_of_mul_le_mul_right _ (by positivity : (0:Real) < 2^i)
    rw [e]
    exact_mod_cast lo
  next =>
    apply (Real.rpow_le_rpow_iff cp (Nat.cast_nonneg u) np).mp
    rw [Real.rpow_natCast, Real.rpow_natCast]
    apply le_of_mul_le_mul_right _ (by positivity : (0:Real) < 2^i)
    rw [e]
    exact_mod_cast hi

theorem start (N : Nat) : Box S S (run N 0) := by simp [run, Box]
-- Each row bounds clock, weight, inverse power, weighted rate, then updated state.
-- Both stage and endpoint add their increments to the same starting value.
theorem enclosure2 : Box 1061323324 1061323330 (run 2 2) := by
  have y0 := start 2
  have x0 : Box 1000000000 1000000001 (clock 4 0) := clockBox (by decide) (by decide) (by decide)
  have w0 := product (a:=405465100) (b:=405465121) logBounds x0 (by decide) (by decide)
  have p0 := root (p:=1000000000) (q:=1000000001) y0 (by decide) (by decide) (by decide)
  have v0 := product (a:=405465100) (b:=405465122) w0 p0 (by decide) (by decide)
  have m0 := advance (a:=1012670784) (b:=1012670786) (d:=32) y0 v0 (by decide) (by decide) (by decide)
  have x1 : Box 1106681919 1106681920 (clock 4 1) := clockBox (by decide) (by decide) (by decide)
  have w1 := product (a:=448720894) (b:=448720918) logBounds x1 (by decide) (by decide)
  have p1 := root (p:=992473755) (q:=992473757) m0 (by decide) (by decide) (by decide)
  have v1 := product (a:=445343710) (b:=445343736) w1 p1 (by decide) (by decide)
  have y1 := advance (a:=1027833981) (b:=1027833984) (d:=16) y0 v1 (by decide) (by decide) (by decide)
  have x2 : Box 1224744871 1224744872 (clock 4 2) := clockBox (by decide) (by decide) (by decide)
  have w2 := product (a:=496591301) (b:=496591327) logBounds x2 (by decide) (by decide)
  have p2 := root (p:=983662728) (q:=983662731) y1 (by decide) (by decide) (by decide)
  have v2 := product (a:=488478353) (b:=488478381) w2 p2 (by decide) (by decide)
  have m1 := advance (a:=1043098929) (b:=1043098934) (d:=32) y1 v2 (by decide) (by decide) (by decide)
  have x3 : Box 1355403005 1355403006 (clock 4 3) := clockBox (by decide) (by decide) (by decide)
  have w3 := product (a:=549568614) (b:=549568643) logBounds x3 (by decide) (by decide)
  have p3 := root (p:=975000187) (q:=975000190) m1 (by decide) (by decide) (by decide)
  have v3 := product (a:=535829501) (b:=535829532) w3 p3 (by decide) (by decide)
  have y2 := advance (a:=1061323324) (b:=1061323330) (d:=16) y1 v3 (by decide) (by decide) (by decide)
  exact y2

theorem enclosure4 : Box 1061365208 1061365214 (run 4 4) := by
  have y0 := start 4
  have x0 : Box 1000000000 1000000001 (clock 8 0) := clockBox (by decide) (by decide) (by decide)
  have w0 := product (a:=405465100) (b:=405465121) logBounds x0 (by decide) (by decide)
  have p0 := root (p:=1000000000) (q:=1000000001) y0 (by decide) (by decide) (by decide)
  have v0 := product (a:=405465100) (b:=405465122) w0 p0 (by decide) (by decide)
  have m0 := advance (a:=1006335392) (b:=1006335393) (d:=64) y0 v0 (by decide) (by decide) (by decide)
  have x1 : Box 1051989505 1051989506 (clock 8 1) := clockBox (by decide) (by decide) (by decide)
  have w1 := product (a:=426545029) (b:=426545052) logBounds x1 (by decide) (by decide)
  have p1 := root (p:=996217924) (q:=996217926) m0 (by decide) (by decide) (by decide)
  have v1 := product (a:=424931803) (b:=424931828) w1 p1 (by decide) (by decide)
  have y1 := advance (a:=1013279118) (b:=1013279120) (d:=32) y0 v1 (by decide) (by decide) (by decide)
  have x2 : Box 1106681919 1106681920 (clock 8 2) := clockBox (by decide) (by decide) (by decide)
  have w2 := product (a:=448720894) (b:=448720918) logBounds x2 (by decide) (by decide)
  have p2 := root (p:=992116206) (q:=992116208) y1 (by decide) (by decide) (by decide)
  have v2 := product (a:=445183270) (b:=445183296) w2 p2 (by decide) (by decide)
  have m1 := advance (a:=1020235106) (b:=1020235109) (d:=64) y1 v2 (by decide) (by decide) (by decide)
  have x3 : Box 1164217765 1164217766 (clock 8 3) := clockBox (by decide) (by decide) (by decide)
  have w3 := product (a:=472049672) (b:=472049697) logBounds x3 (by decide) (by decide)
  have p3 := root (p:=988052090) (q:=988052092) m1 (by decide) (by decide) (by decide)
  have v3 := product (a:=466409665) (b:=466409691) w3 p3 (by decide) (by decide)
  have y2 := advance (a:=1027854420) (b:=1027854423) (d:=32) y1 v3 (by decide) (by decide) (by decide)
  have x4 : Box 1224744871 1224744872 (clock 8 4) := clockBox (by decide) (by decide) (by decide)
  have w4 := product (a:=496591301) (b:=496591327) logBounds x4 (by decide) (by decide)
  have p4 := root (p:=983650992) (q:=983650995) y2 (by decide) (by decide) (by decide)
  have v4 := product (a:=488472525) (b:=488472553) w4 p4 (by decide) (by decide)
  have m2 := advance (a:=1035486803) (b:=1035486807) (d:=64) y2 v4 (by decide) (by decide) (by decide)
  have x5 : Box 1288418751 1288418752 (clock 8 5) := clockBox (by decide) (by decide) (by decide)
  have w5 := product (a:=522408837) (b:=522408864) logBounds x5 (by decide) (by decide)
  have p5 := root (p:=979294370) (q:=979294373) m2 (by decide) (by decide) (by decide)
  have v5 := product (a:=511592032) (b:=511592061) w5 p5 (by decide) (by decide)
  have y3 := advance (a:=1043841671) (b:=1043841675) (d:=32) y2 v5 (by decide) (by decide) (by decide)
  have x6 : Box 1355403005 1355403006 (clock 8 6) := clockBox (by decide) (by decide) (by decide)
  have w6 := product (a:=549568614) (b:=549568643) logBounds x6 (by decide) (by decide)
  have p6 := root (p:=974583873) (q:=974583876) y3 (by decide) (by decide) (by decide)
  have v6 := product (a:=535600708) (b:=535600739) w6 p6 (by decide) (by decide)
  have m3 := advance (a:=1052210432) (b:=1052210437) (d:=64) y3 v6 (by decide) (by decide) (by decide)
  have x7 : Box 1425869737 1425869738 (clock 8 7) := clockBox (by decide) (by decide) (by decide)
  have w7 := product (a:=578140415) (b:=578140445) logBounds x7 (by decide) (by decide)
  have p7 := root (p:=969925632) (q:=969925636) m3 (by decide) (by decide) (by decide)
  have v7 := product (a:=560753207) (b:=560753239) w7 p7 (by decide) (by decide)
  have y4 := advance (a:=1061365208) (b:=1061365214) (d:=32) y3 v7 (by decide) (by decide) (by decide)
  exact y4

theorem enclosure8 : Box 1061375462 1061375474 (run 8 8) := by
  have y0 := start 8
  have x0 : Box 1000000000 1000000001 (clock 16 0) := clockBox (by decide) (by decide) (by decide)
  have w0 := product (a:=405465100) (b:=405465121) logBounds x0 (by decide) (by decide)
  have p0 := root (p:=1000000000) (q:=1000000001) y0 (by decide) (by decide) (by decide)
  have v0 := product (a:=405465100) (b:=405465122) w0 p0 (by decide) (by decide)
  have m0 := advance (a:=1003167696) (b:=1003167697) (d:=128) y0 v0 (by decide) (by decide) (by decide)
  have x1 : Box 1025665396 1025665397 (clock 16 1) := clockBox (by decide) (by decide) (by decide)
  have w1 := product (a:=415871522) (b:=415871544) logBounds x1 (by decide) (by decide)
  have p1 := root (p:=998104185) (q:=998104186) m0 (by decide) (by decide) (by decide)
  have v1 := product (a:=415083106) (b:=415083129) w1 p1 (by decide) (by decide)
  have y1 := advance (a:=1006485673) (b:=1006485674) (d:=64) y0 v1 (by decide) (by decide) (by decide)
  have x2 : Box 1051989505 1051989506 (clock 16 2) := clockBox (by decide) (by decide) (by decide)
  have w2 := product (a:=426545029) (b:=426545052) logBounds x2 (by decide) (by decide)
  have p2 := root (p:=996128673) (q:=996128675) y1 (by decide) (by decide) (by decide)
  have v2 := product (a:=424893733) (b:=424893758) w2 p2 (by decide) (by decide)
  have m1 := advance (a:=1009805155) (b:=1009805157) (d:=128) y1 v2 (by decide) (by decide) (by decide)
  have x3 : Box 1078989233 1078989234 (clock 16 3) := clockBox (by decide) (by decide) (by decide)
  have w3 := product (a:=437492477) (b:=437492500) logBounds x3 (by decide) (by decide)
  have p3 := root (p:=994162664) (q:=994162666) m1 (by decide) (by decide) (by decide)
  have v3 := product (a:=434938686) (b:=434938711) w3 p3 (by decide) (by decide)
  have y2 := advance (a:=1013281589) (b:=1013281592) (d:=64) y1 v3 (by decide) (by decide) (by decide)
  have x4 : Box 1106681919 1106681920 (clock 16 4) := clockBox (by decide) (by decide) (by decide)
  have w4 := product (a:=448720894) (b:=448720918) logBounds x4 (by decide) (by decide)
  have p4 := root (p:=992114754) (q:=992114756) y2 (by decide) (by decide) (by decide)
  have v4 := product (a:=445182619) (b:=445182645) w4 p4 (by decide) (by decide)
  have m2 := advance (a:=1016759578) (b:=1016759582) (d:=128) y2 v4 (by decide) (by decide) (by decide)
  have x5 : Box 1135085349 1135085350 (clock 16 5) := clockBox (by decide) (by decide) (by decide)
  have w5 := product (a:=460237494) (b:=460237518) logBounds x5 (by decide) (by decide)
  have p5 := root (p:=990077145) (q:=990077149) m2 (by decide) (by decide) (by decide)
  have v5 := product (a:=455670624) (b:=455670650) w5 p5 (by decide) (by decide)
  have y3 := advance (a:=1020401442) (b:=1020401446) (d:=64) y2 v5 (by decide) (by decide) (by decide)
  have x6 : Box 1164217765 1164217766 (clock 16 6) := clockBox (by decide) (by decide) (by decide)
  have w6 := product (a:=472049672) (b:=472049697) logBounds x6 (by decide) (by decide)
  have p6 := root (p:=987955448) (q:=987955452) y3 (by decide) (by decide) (by decide)
  have v6 := product (a:=466364045) (b:=466364072) w6 p6 (by decide) (by decide)
  have m3 := advance (a:=1024044911) (b:=1024044916) (d:=128) y3 v6 (by decide) (by decide) (by decide)
  have x7 : Box 1194097875 1194097876 (clock 16 7) := clockBox (by decide) (by decide) (by decide)
  have w7 := product (a:=484165014) (b:=484165039) logBounds x7 (by decide) (by decide)
  have p7 := root (p:=985844905) (q:=985844909) m3 (by decide) (by decide) (by decide)
  have v7 := product (a:=477311612) (b:=477311639) w7 p7 (by decide) (by decide)
  have y4 := advance (a:=1027859435) (b:=1027859441) (d:=64) y3 v7 (by decide) (by decide) (by decide)
  have x8 : Box 1224744871 1224744872 (clock 16 8) := clockBox (by decide) (by decide) (by decide)
  have w8 := product (a:=496591301) (b:=496591327) logBounds x8 (by decide) (by decide)
  have p8 := root (p:=983648111) (q:=983648115) y4 (by decide) (by decide) (by decide)
  have v8 := product (a:=488471095) (b:=488471123) w8 p8 (by decide) (by decide)
  have m4 := advance (a:=1031675615) (b:=1031675622) (d:=128) y4 v8 (by decide) (by decide) (by decide)
  have x9 : Box 1256178434 1256178435 (clock 16 9) := clockBox (by decide) (by decide) (by decide)
  have w9 := product (a:=509336514) (b:=509336540) logBounds x9 (by decide) (by decide)
  have p9 := root (p:=981463377) (q:=981463382) m4 (by decide) (by decide) (by decide)
  have v9 := product (a:=499895135) (b:=499895164) w9 p9 (by decide) (by decide)
  have y5 := advance (a:=1035670296) (b:=1035670303) (d:=64) y4 v9 (by decide) (by decide) (by decide)
  have x10 : Box 1288418751 1288418752 (clock 16 10) := clockBox (by decide) (by decide) (by decide)
  have w10 := product (a:=522408837) (b:=522408864) logBounds x10 (by decide) (by decide)
  have p10 := root (p:=979190262) (q:=979190267) y5 (by decide) (by decide) (by decide)
  have v10 := product (a:=511537645) (b:=511537676) w10 p10 (by decide) (by decide)
  have m5 := advance (a:=1039666683) (b:=1039666692) (d:=128) y5 v10 (by decide) (by decide) (by decide)
  have x11 : Box 1321486529 1321486530 (clock 16 11) := clockBox (by decide) (by decide) (by decide)
  have w11 := product (a:=535816667) (b:=535816695) logBounds x11 (by decide) (by decide)
  have p11 := root (p:=976930169) (q:=976930175) m5 (by decide) (by decide) (by decide)
  have v11 := product (a:=523455467) (b:=523455498) w11 p11 (by decide) (by decide)
  have y6 := advance (a:=1043849287) (b:=1043849296) (d:=64) y5 v11 (by decide) (by decide) (by decide)
  have x12 : Box 1355403005 1355403006 (clock 16 12) := clockBox (by decide) (by decide) (by decide)
  have w12 := product (a:=549568614) (b:=549568643) logBounds x12 (by decide) (by decide)
  have p12 := root (p:=974579604) (q:=974579610) y6 (by decide) (by decide) (by decide)
  have v12 := product (a:=535598362) (b:=535598394) w12 p12 (by decide) (by decide)
  have m6 := advance (a:=1048033649) (b:=1048033659) (d:=128) y6 v12 (by decide) (by decide) (by decide)
  have x13 : Box 1390189960 1390189961 (clock 16 13) := clockBox (by decide) (by decide) (by decide)
  have w13 := product (a:=563673511) (b:=563673540) logBounds x13 (by decide) (by decide)
  have p13 := root (p:=972243081) (q:=972243088) m6 (by decide) (by decide) (by decide)
  have v13 := product (a:=548027671) (b:=548027704) w13 p13 (by decide) (by decide)
  have y7 := advance (a:=1052412219) (b:=1052412229) (d:=64) y6 v13 (by decide) (by decide) (by decide)
  have x14 : Box 1425869737 1425869738 (clock 16 14) := clockBox (by decide) (by decide) (by decide)
  have w14 := product (a:=578140415) (b:=578140445) logBounds x14 (by decide) (by decide)
  have p14 := root (p:=969814042) (q:=969814049) y7 (by decide) (by decide) (by decide)
  have v14 := product (a:=560688692) (b:=560688726) w14 p14 (by decide) (by decide)
  have m7 := advance (a:=1056792599) (b:=1056792610) (d:=128) y7 v14 (by decide) (by decide) (by decide)
  have x15 : Box 1462465249 1462465250 (clock 16 15) := clockBox (by decide) (by decide) (by decide)
  have w15 := product (a:=592978618) (b:=592978649) logBounds x15 (by decide) (by decide)
  have p15 := root (p:=967400125) (q:=967400132) m7 (by decide) (by decide) (by decide)
  have v15 := product (a:=573647589) (b:=573647624) w15 p15 (by decide) (by decide)
  have y8 := advance (a:=1061375462) (b:=1061375474) (d:=64) y7 v15 (by decide) (by decide) (by decide)
  exact y8

private theorem miss {z : Real} (h : z * 1000000000 <= 1061376000) :
    TimePowers.exactY < 1000000 * |z - TimePowers.exactY| := by
  linarith only [h,TimePowers.target.1,neg_le_abs (z-TimePowers.exactY)]

theorem fail (i : Nat) (hi : Membership.mem [141,142,143] i) :
    TimePowers.exactY < 1000000 * |result i - TimePowers.exactY| := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  next =>
    have bound := enclosure2.2
    norm_num [S] at bound
    change TimePowers.exactY < 1000000 * |run 2 2 - TimePowers.exactY|
    apply miss
    linarith only [bound]
  next =>
    have bound := enclosure4.2
    norm_num [S] at bound
    change TimePowers.exactY < 1000000 * |run 4 4 - TimePowers.exactY|
    apply miss
    linarith only [bound]
  next =>
    have bound := enclosure8.2
    norm_num [S] at bound
    change TimePowers.exactY < 1000000 * |run 8 8 - TimePowers.exactY|
    apply miss
    linarith only [bound]
end
end RepeatedLogTime
#print axioms RepeatedLogTime.fail
