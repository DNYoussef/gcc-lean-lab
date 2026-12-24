import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Ordinary
noncomputable section

-- The physical slope is power y / 8. A time step of 1/(2*N)
-- therefore adds power(stage)/(16*N) to the starting value.
def power (y : Real) := y ^ ((-3:Real)/5)
def midpoint (N : Nat) (y : Real) :=
  y + power (y + power y / ((32*N:Nat):Real)) / ((16*N:Nat):Real)
def run (N : Nat) : Nat -> Real
  | 0 => 1
  | j+1 => midpoint N (run N j)
def endpoint (N : Nat) := run N N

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

-- One checked row contains bounds for the first power, stage,
-- second power and output. Its input is the previous output.
theorem step (p q a b r s L U : Nat) (h : Box l u (run N j))
    (cert : 0 < N /\ 0 < l /\ 0 < a /\
      p^5*u^3 <= S^8 /\ S^8 <= q^5*l^3 /\
      32*N*a <= 32*N*l+p /\ 32*N*u+q <= 32*N*b /\
      r^5*b^3 <= S^8 /\ S^8 <= s^5*a^3 /\
      16*N*L <= 16*N*l+r /\ 16*N*u+s <= 16*N*U) :
    Box L U (run N (j+1)) := by
  have hn := cert.1
  have hl := cert.2.1
  have ha := cert.2.2.1
  have f := cert.2.2.2
  have first := root h hl f.1 f.2.1
  have g := f.2.2
  have mid := advance h first (by positivity : 0 < 32*N) g.1 g.2.1
  have k := g.2.2
  have second := root mid ha k.1 k.2.1
  exact advance h second (by positivity : 0 < 16*N) k.2.2.1 k.2.2.2

theorem start (N : Nat) : Box S S (run N 0) := by simp [run, Box]

theorem enclosure1 : Box 1061356650 1061356651 (endpoint 1) := by
  have h0 := start 1
  have h1 := step 1000000000 1000000001 1031250000 1031250001
    981706401 981706402 1061356650 1061356651 h0 (by decide)
  exact h1

theorem enclosure2 : Box 1061373393 1061373395 (endpoint 2) := by
  have h0 := start 2
  have h1 := step 1000000000 1000000001 1015625000 1015625001
    990740622 990740623 1030960644 1030960645 h0 (by decide)
  have h2 := step 981871711 981871712 1046302389 1046302391
    973207997 973208000 1061373393 1061373395 h1 (by decide)
  exact h2

theorem enclosure4 : Box 1061377495 1061377499 (endpoint 4) := by
  have h0 := start 4
  have h1 := step 1000000000 1000000001 1007812500 1007812501
    995341599 995341600 1015552212 1015552213 h0 (by decide)
  have h2 := step 990783227 990783228 1023292705 1023292707
    986279650 986279652 1030962831 1030962833 h1 (by decide)
  have h3 := step 981870460 981870462 1038633693 1038633696
    977513029 977513032 1046236472 1046236475 h2 (by decide)
  have h4 := step 973244786 973244789 1053839946 1053839950
    969025498 969025501 1061377495 1061377499 h3 (by decide)
  exact h4

theorem enclosure8 : Box 1061378507 1061378515 (endpoint 8) := by
  have h0 := start 8
  have h1 := step 1000000000 1000000001 1003906250 1003906251
    997663548 997663550 1007794246 1007794247 h0 (by decide)
  have h2 := step 995352416 995352417 1011682341 1011682343
    993055446 993055449 1015552491 1015552493 h1 (by decide)
  have h3 := step 990783063 990783065 1019422737 1019422740
    988524436 988524439 1023275338 1023275341 h2 (by decide)
  have h4 := step 986289693 986289696 1027128032 1027128036
    984068317 984068320 1030963371 1030963375 h3 (by decide)
  have h5 := step 981870151 981870154 1034798801 1034798806
    979684977 979684981 1038617159 1038617164 h4 (by decide)
  have h6 := step 977522365 977522369 1042435605 1042435611
    975372387 975372391 1046237255 1046237261 h5 (by decide)
  have h7 := step 973244347 973244352 1050038990 1050038997
    971128596 971128601 1053824197 1053824204 h6 (by decide)
  have h8 := step 969034185 969034190 1057609486 1057609494
    966951731 966951737 1061378507 1061378515 h7 (by decide)
  exact h8

theorem legal {N j : Nat} (hN : 0 < N) :
    0 < run N j /\ 0 < run N j + power (run N j) / ((32*N:Nat):Real) := by
  have pos : 0 < run N j := by
    induction j with
    | zero => simp [run]
    | succ i ih =>
      rw [run, midpoint]
      unfold power
      positivity
  refine And.intro pos ?_
  unfold power
  positivity

theorem tableau (N : Nat) (hN : 0 < N) (y : Real) :
    let h := 1 / (2*(N:Real))
    let f := fun v => power v / 8
    midpoint N y = y + h * f (y + h/2 * f y) := by
  dsimp
  unfold midpoint
  push_cast
  rw [show 1 / (2*(N:Real)) / 2 * (power y / 8) = power y / (32*N) by field_simp; ring]
  field_simp
  ring

variable {E : Real}
variable (hE : 10613788475341354 / 10000000000000000 <= E)
  (hE' : E <= 10613788475341356 / 10000000000000000)
include hE hE'

theorem below : endpoint 1 < E /\ endpoint 2 < E /\ endpoint 4 < E /\ endpoint 8 < E /\ E - endpoint 8 < 1/1000000 := by
  have a := enclosure1
  have b := enclosure2
  have c := enclosure4
  have d := enclosure8
  norm_num [Box,S] at a b c d
  exact And.intro (by linarith) (And.intro (by linarith) (And.intro (by linarith) (And.intro (by linarith) (by linarith))))

theorem fail1 : E < 1000000 * |endpoint 1 - E| := by
  rw [abs_of_nonpos (sub_nonpos.mpr (below hE hE').1.le)]
  have h := enclosure1
  norm_num [Box,S] at h
  linarith

theorem fail2 : E < 1000000 * |endpoint 2 - E| := by
  rw [abs_of_nonpos (sub_nonpos.mpr (below hE hE').2.1.le)]
  have h := enclosure2
  norm_num [Box,S] at h
  linarith

theorem fail4 : E < 1000000 * |endpoint 4 - E| := by
  rw [abs_of_nonpos (sub_nonpos.mpr (below hE hE').2.2.1.le)]
  have h := enclosure4
  norm_num [Box,S] at h
  linarith

theorem pass8 : 1000000 * |endpoint 8 - E| <= E := by
  rw [abs_of_nonpos (sub_nonpos.mpr (below hE hE').2.2.2.1.le)]
  have h := enclosure8
  norm_num [Box,S] at h
  linarith

end
end Ordinary

#print axioms Ordinary.fifth
#print axioms Ordinary.root
#print axioms Ordinary.advance
#print axioms Ordinary.step
#print axioms Ordinary.start
#print axioms Ordinary.enclosure1
#print axioms Ordinary.enclosure2
#print axioms Ordinary.enclosure4
#print axioms Ordinary.enclosure8
#print axioms Ordinary.legal
#print axioms Ordinary.tableau
#print axioms Ordinary.below
#print axioms Ordinary.fail1
#print axioms Ordinary.fail2
#print axioms Ordinary.fail4
#print axioms Ordinary.pass8
