import TimePowers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace RepeatedLogState
noncomputable section

def rate (z : Real) : Real := Real.exp (-8*z/5)
def mid (n : Nat) (z : Real) : Real := z + rate z / (32*(n:Real))
def step (n : Nat) (z : Real) : Real := z + rate (mid n z) / (16*(n:Real))
def run (n : Nat) : Nat -> Real
  | 0 => 0
  | j+1 => step n (run n j)
def endpoint (n : Nat) : Real := Real.exp (run n n)
def result (i : Nat) : Real := endpoint (2^(i-212))

def poly (x : Real) : Real := 1+x+x^2/2+x^3/6+x^4/24

private theorem expPoly (x : Real) (h : |x| <= 1) :
    poly x - |x|^5/100 <= Real.exp x /\ Real.exp x <= poly x + |x|^5/100 := by
  have b := Real.exp_bound h (n:=5) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at b
  have hb := abs_le.mp b
  unfold poly
  constructor <;> linarith only [hb.1,hb.2]

private theorem expBounds {x a b l u : Real}
    (h : a <= x /\ x <= b) (da : |a| <= 1) (db : |b| <= 1)
    (low : l <= poly a - |a|^5/100) (high : poly b + |b|^5/100 <= u) :
    l <= Real.exp x /\ Real.exp x <= u := by
  exact And.intro ((low.trans (expPoly a da).1).trans (Real.exp_le_exp.mpr h.1))
    (((Real.exp_le_exp.mpr h.2).trans (expPoly b db).2).trans high)

private theorem rateBounds {x a b l u : Real}
    (h : a <= x /\ x <= b) (da : |(-8*b/5)| <= 1) (db : |(-8*a/5)| <= 1)
    (low : l <= poly (-8*b/5) - |(-8*b/5)|^5/100)
    (high : poly (-8*a/5) + |(-8*a/5)|^5/100 <= u) :
    l <= rate x /\ rate x <= u := by
  apply expBounds (a:=-8*b/5) (b:=-8*a/5) _ da db low high
  constructor <;> linarith only [h.1,h.2]

-- RATIONAL WITNESSES
private theorem cutoff2 : endpoint 2 <= 10613777/10000000 := by
  have z0 : (0:Real) <= run 2 0 /\ run 2 0 <= (0:Real) := by norm_num [run]
  have f0 : (1:Real) <= rate (run 2 0) /\ rate (run 2 0) <= (1:Real) := by
    apply rateBounds z0 <;> norm_num [poly]
  have m0 : (1/64:Real) <= mid 2 (run 2 0) /\ mid 2 (run 2 0) <= (1/64:Real) := by
    unfold mid
    constructor <;> linarith only [z0.1,z0.2,f0.1,f0.2]
  have g0 : (121913739/125000000:Real) <= rate (mid 2 (run 2 0)) /\ rate (mid 2 (run 2 0)) <= (975309913/1000000000:Real) := by
    apply rateBounds m0 <;> norm_num [poly]
  have z1 : (15239217/500000000:Real) <= run 2 1 /\ run 2 1 <= (6095687/200000000:Real) := by
    change (15239217/500000000:Real) <= (run 2 0 + rate (mid 2 (run 2 0)) / (16*(2:Real))) /\ (run 2 0 + rate (mid 2 (run 2 0)) / (16*(2:Real))) <= (6095687/200000000:Real)
    constructor <;> linarith only [z0.1,z0.2,g0.1,g0.2]
  have f1 : (190480889/200000000:Real) <= rate (run 2 1) /\ rate (run 2 1) <= (952404453/1000000000:Real) := by
    apply rateBounds z1 <;> norm_num [poly]
  have m1 : (45359753/1000000000:Real) <= mid 2 (run 2 1) /\ mid 2 (run 2 1) <= (9071951/200000000:Real) := by
    unfold mid
    constructor <;> linarith only [z1.1,z1.2,f1.1,f1.2]
  have g1 : (37199817/40000000:Real) <= rate (mid 2 (run 2 1)) /\ rate (mid 2 (run 2 1)) <= (929995469/1000000000:Real) := by
    apply rateBounds m1 <;> norm_num [poly]
  have z2 : (59540791/1000000000:Real) <= run 2 2 /\ run 2 2 <= (29770397/500000000:Real) := by
    change (59540791/1000000000:Real) <= (run 2 1 + rate (mid 2 (run 2 1)) / (16*(2:Real))) /\ (run 2 1 + rate (mid 2 (run 2 1)) / (16*(2:Real))) <= (29770397/500000000:Real)
    constructor <;> linarith only [z1.1,z1.2,g1.1,g1.2]
  have last : (1061349039/1000000000:Real) <= Real.exp (run 2 2) /\ Real.exp (run 2 2) <= (530674529/500000000:Real) := by
    apply expBounds z2 <;> norm_num [poly]
  unfold endpoint
  linarith only [last.2]

private theorem cutoff4 : endpoint 4 <= 10613777/10000000 := by
  have z0 : (0:Real) <= run 4 0 /\ run 4 0 <= (0:Real) := by norm_num [run]
  have f0 : (1:Real) <= rate (run 4 0) /\ rate (run 4 0) <= (1:Real) := by
    apply rateBounds z0 <;> norm_num [poly]
  have m0 : (1/128:Real) <= mid 4 (run 4 0) /\ mid 4 (run 4 0) <= (1/128:Real) := by
    unfold mid
    constructor <;> linarith only [z0.1,z0.2,f0.1,f0.2]
  have g0 : (4937889/5000000:Real) <= rate (mid 4 (run 4 0)) /\ rate (mid 4 (run 4 0)) <= (987577801/1000000000:Real) := by
    apply rateBounds m0 <;> norm_num [poly]
  have z1 : (15430903/1000000000:Real) <= run 4 1 /\ run 4 1 <= (1928863/125000000:Real) := by
    change (15430903/1000000000:Real) <= (run 4 0 + rate (mid 4 (run 4 0)) / (16*(4:Real))) /\ (run 4 0 + rate (mid 4 (run 4 0)) / (16*(4:Real))) <= (1928863/125000000:Real)
    constructor <;> linarith only [z0.1,z0.2,g0.1,g0.2]
  have f1 : (195122569/200000000:Real) <= rate (run 4 1) /\ rate (run 4 1) <= (975612847/1000000000:Real) := by
    apply rateBounds z1 <;> norm_num [poly]
  have m1 : (11526439/500000000:Real) <= mid 4 (run 4 1) /\ mid 4 (run 4 1) <= (288161/12500000:Real) := by
    unfold mid
    constructor <;> linarith only [z1.1,z1.2,f1.1,f1.2]
  have g1 : (481893671/500000000:Real) <= rate (mid 4 (run 4 1)) /\ rate (mid 4 (run 4 1)) <= (963787347/1000000000:Real) := by
    apply rateBounds m1 <;> norm_num [poly]
  have z2 : (190563/6250000:Real) <= run 4 2 /\ run 4 2 <= (15245041/500000000:Real) := by
    change (190563/6250000:Real) <= (run 4 1 + rate (mid 4 (run 4 1)) / (16*(4:Real))) /\ (run 4 1 + rate (mid 4 (run 4 1)) / (16*(4:Real))) <= (15245041/500000000:Real)
    constructor <;> linarith only [z1.1,z1.2,g1.1,g1.2]
  have f2 : (952386697/1000000000:Real) <= rate (run 4 2) /\ rate (run 4 2) <= (952386707/1000000000:Real) := by
    apply rateBounds z2 <;> norm_num [poly]
  have m2 : (37930601/1000000000:Real) <= mid 4 (run 4 2) /\ mid 4 (run 4 2) <= (9482651/250000000:Real) := by
    unfold mid
    constructor <;> linarith only [z2.1,z2.2,f2.1,f2.2]
  have g2 : (941115911/1000000000:Real) <= rate (mid 4 (run 4 2)) /\ rate (mid 4 (run 4 2)) <= (941115933/1000000000:Real) := by
    apply rateBounds m2 <;> norm_num [poly]
  have z3 : (5649377/125000000:Real) <= run 4 3 /\ run 4 3 <= (45195019/1000000000:Real) := by
    change (5649377/125000000:Real) <= (run 4 2 + rate (mid 4 (run 4 2)) / (16*(4:Real))) /\ (run 4 2 + rate (mid 4 (run 4 2)) / (16*(4:Real))) <= (45195019/1000000000:Real)
    constructor <;> linarith only [z2.1,z2.2,g2.1,g2.2]
  have f3 : (930240583/1000000000:Real) <= rate (run 4 3) /\ rate (run 4 3) <= (232560157/250000000:Real) := by
    apply rateBounds z3 <;> norm_num [poly]
  have m3 : (1311563/25000000:Real) <= mid 4 (run 4 3) /\ mid 4 (run 4 3) <= (13115631/250000000:Real) := by
    unfold mid
    constructor <;> linarith only [z3.1,z3.2,f3.1,f3.2]
  have g3 : (45974319/50000000:Real) <= rate (mid 4 (run 4 3)) /\ rate (mid 4 (run 4 3)) <= (919486471/1000000000:Real) := by
    apply rateBounds m3 <;> norm_num [poly]
  have z4 : (5956199/100000000:Real) <= run 4 4 /\ run 4 4 <= (14890499/250000000:Real) := by
    change (5956199/100000000:Real) <= (run 4 3 + rate (mid 4 (run 4 3)) / (16*(4:Real))) /\ (run 4 3 + rate (mid 4 (run 4 3)) / (16*(4:Real))) <= (14890499/250000000:Real)
    constructor <;> linarith only [z3.1,z3.2,g3.1,g3.2]
  have last : (1061371539/1000000000:Real) <= Real.exp (run 4 4) /\ Real.exp (run 4 4) <= (1061371561/1000000000:Real) := by
    apply expBounds z4 <;> norm_num [poly]
  unfold endpoint
  linarith only [last.2]

private theorem cutoff8 : endpoint 8 <= 10613777/10000000 := by
  have z0 : (0:Real) <= run 8 0 /\ run 8 0 <= (0:Real) := by norm_num [run]
  have f0 : (1:Real) <= rate (run 8 0) /\ rate (run 8 0) <= (1:Real) := by
    apply rateBounds z0 <;> norm_num [poly]
  have m0 : (1/256:Real) <= mid 8 (run 8 0) /\ mid 8 (run 8 0) <= (1/256:Real) := by
    unfold mid
    constructor <;> linarith only [z0.1,z0.2,f0.1,f0.2]
  have g0 : (99376949/100000000:Real) <= rate (mid 8 (run 8 0)) /\ rate (mid 8 (run 8 0)) <= (993769491/1000000000:Real) := by
    apply rateBounds m0 <;> norm_num [poly]
  have z1 : (485239/62500000:Real) <= run 8 1 /\ run 8 1 <= (310553/40000000:Real) := by
    change (485239/62500000:Real) <= (run 8 0 + rate (mid 8 (run 8 0)) / (16*(8:Real))) /\ (run 8 0 + rate (mid 8 (run 8 0)) / (16*(8:Real))) <= (310553/40000000:Real)
    constructor <;> linarith only [z0.1,z0.2,g0.1,g0.2]
  have f1 : (246913679/250000000:Real) <= rate (run 8 1) /\ rate (run 8 1) <= (493827359/500000000:Real) := by
    apply rateBounds z1 <;> norm_num [poly]
  have m1 : (232437/20000000:Real) <= mid 8 (run 8 1) /\ mid 8 (run 8 1) <= (2905463/250000000:Real) := by
    unfold mid
    constructor <;> linarith only [z1.1,z1.2,f1.1,f1.2]
  have g1 : (122697107/125000000:Real) <= rate (mid 8 (run 8 1)) /\ rate (mid 8 (run 8 1)) <= (49078843/50000000:Real) := by
    apply rateBounds m1 <;> norm_num [poly]
  have z2 : (15432393/1000000000:Real) <= run 8 2 /\ run 8 2 <= (3086479/200000000:Real) := by
    change (15432393/1000000000:Real) <= (run 8 1 + rate (mid 8 (run 8 1)) / (16*(8:Real))) /\ (run 8 1 + rate (mid 8 (run 8 1)) / (16*(8:Real))) <= (3086479/200000000:Real)
    constructor <;> linarith only [z1.1,z1.2,g1.1,g1.2]
  have f2 : (975610517/1000000000:Real) <= rate (run 8 2) /\ rate (run 8 2) <= (975610521/1000000000:Real) := by
    apply rateBounds z2 <;> norm_num [poly]
  have m2 : (19243371/1000000000:Real) <= mid 8 (run 8 2) /\ mid 8 (run 8 2) <= (9621687/500000000:Real) := by
    unfold mid
    constructor <;> linarith only [z2.1,z2.2,f2.1,f2.2]
  have g2 : (969679767/1000000000:Real) <= rate (mid 8 (run 8 2)) /\ rate (mid 8 (run 8 2)) <= (969679773/1000000000:Real) := by
    apply rateBounds m2 <;> norm_num [poly]
  have z3 : (1438001/62500000:Real) <= run 8 3 /\ run 8 3 <= (23008019/1000000000:Real) := by
    change (1438001/62500000:Real) <= (run 8 2 + rate (mid 8 (run 8 2)) / (16*(8:Real))) /\ (run 8 2 + rate (mid 8 (run 8 2)) / (16*(8:Real))) <= (23008019/1000000000:Real)
    constructor <;> linarith only [z2.1,z2.2,g2.1,g2.2]
  have f3 : (481928261/500000000:Real) <= rate (run 8 3) /\ rate (run 8 3) <= (963856529/1000000000:Real) := by
    apply rateBounds z3 <;> norm_num [poly]
  have m3 : (669327/25000000:Real) <= mid 8 (run 8 3) /\ mid 8 (run 8 3) <= (6693271/250000000:Real) := by
    unfold mid
    constructor <;> linarith only [z3.1,z3.2,f3.1,f3.2]
  have g3 : (239516901/250000000:Real) <= rate (mid 8 (run 8 3)) /\ rate (mid 8 (run 8 3)) <= (479033807/500000000:Real) := by
    apply rateBounds m3 <;> norm_num [poly]
  have z4 : (30492919/1000000000:Real) <= run 8 4 /\ run 8 4 <= (30492923/1000000000:Real) := by
    change (30492919/1000000000:Real) <= (run 8 3 + rate (mid 8 (run 8 3)) / (16*(8:Real))) /\ (run 8 3 + rate (mid 8 (run 8 3)) / (16*(8:Real))) <= (30492923/1000000000:Real)
    constructor <;> linarith only [z3.1,z3.2,g3.1,g3.2]
  have f4 : (29761949/31250000:Real) <= rate (run 8 4) /\ rate (run 8 4) <= (952382381/1000000000:Real) := by
    apply rateBounds z4 <;> norm_num [poly]
  have m4 : (17106581/500000000:Real) <= mid 8 (run 8 4) /\ mid 8 (run 8 4) <= (34213167/1000000000:Real) := by
    unfold mid
    constructor <;> linarith only [z4.1,z4.2,f4.1,f4.2]
  have g4 : (473365127/500000000:Real) <= rate (mid 8 (run 8 4)) /\ rate (mid 8 (run 8 4)) <= (946730273/1000000000:Real) := by
    apply rateBounds m4 <;> norm_num [poly]
  have z5 : (37889249/1000000000:Real) <= run 8 5 /\ run 8 5 <= (18944627/500000000:Real) := by
    change (37889249/1000000000:Real) <= (run 8 4 + rate (mid 8 (run 8 4)) / (16*(8:Real))) /\ (run 8 4 + rate (mid 8 (run 8 4)) / (16*(8:Real))) <= (18944627/500000000:Real)
    constructor <;> linarith only [z4.1,z4.2,g4.1,g4.2]
  have f5 : (941178177/1000000000:Real) <= rate (run 8 5) /\ rate (run 8 5) <= (470589101/500000000:Real) := by
    apply rateBounds z5 <;> norm_num [poly]
  have m5 : (20782863/500000000:Real) <= mid 8 (run 8 5) /\ mid 8 (run 8 5) <= (10391433/250000000:Real) := by
    unfold mid
    constructor <;> linarith only [z5.1,z5.2,f5.1,f5.2]
  have g5 : (37426323/40000000:Real) <= rate (mid 8 (run 8 5)) /\ rate (mid 8 (run 8 5)) <= (935658111/1000000000:Real) := by
    apply rateBounds m5 <;> norm_num [poly]
  have z6 : (45199077/1000000000:Real) <= run 8 6 /\ run 8 6 <= (45199083/1000000000:Real) := by
    change (45199077/1000000000:Real) <= (run 8 5 + rate (mid 8 (run 8 5)) / (16*(8:Real))) /\ (run 8 5 + rate (mid 8 (run 8 5)) / (16*(8:Real))) <= (45199083/1000000000:Real)
    constructor <;> linarith only [z5.1,z5.2,g5.1,g5.2]
  have f6 : (465117267/500000000:Real) <= rate (run 8 6) /\ rate (run 8 6) <= (116279323/125000000:Real) := by
    apply rateBounds z6 <;> norm_num [poly]
  have m6 : (9766561/200000000:Real) <= mid 8 (run 8 6) /\ mid 8 (run 8 6) <= (12208203/250000000:Real) := by
    unfold mid
    constructor <;> linarith only [z6.1,z6.2,f6.1,f6.2]
  have g6 : (57802617/62500000:Real) <= rate (mid 8 (run 8 6)) /\ rate (mid 8 (run 8 6)) <= (462420971/500000000:Real) := by
    apply rateBounds m6 <;> norm_num [poly]
  have z7 : (13106101/250000000:Real) <= run 8 7 /\ run 8 7 <= (52424411/1000000000:Real) := by
    change (13106101/250000000:Real) <= (run 8 6 + rate (mid 8 (run 8 6)) / (16*(8:Real))) /\ (run 8 6 + rate (mid 8 (run 8 6)) / (16*(8:Real))) <= (52424411/1000000000:Real)
    constructor <;> linarith only [z6.1,z6.2,g6.1,g6.2]
  have f7 : (919542453/1000000000:Real) <= rate (run 8 7) /\ rate (run 8 7) <= (919542547/1000000000:Real) := by
    apply rateBounds z7 <;> norm_num [poly]
  have m7 : (28008183/500000000:Real) <= mid 8 (run 8 7) /\ mid 8 (run 8 7) <= (448131/8000000:Real) := by
    unfold mid
    constructor <;> linarith only [z7.1,z7.2,f7.1,f7.2]
  have g7 : (457136433/500000000:Real) <= rate (mid 8 (run 8 7)) /\ rate (mid 8 (run 8 7)) <= (228568249/250000000:Real) := by
    apply rateBounds m7 <;> norm_num [poly]
  have z8 : (1489179/25000000:Real) <= run 8 8 /\ run 8 8 <= (59567169/1000000000:Real) := by
    change (1489179/25000000:Real) <= (run 8 7 + rate (mid 8 (run 8 7)) / (16*(8:Real))) /\ (run 8 7 + rate (mid 8 (run 8 7)) / (16*(8:Real))) <= (59567169/1000000000:Real)
    constructor <;> linarith only [z7.1,z7.2,g7.1,g7.2]
  have last : (530688513/500000000:Real) <= Real.exp (run 8 8) /\ Real.exp (run 8 8) <= (265344263/250000000:Real) := by
    apply expBounds z8 <;> norm_num [poly]
  unfold endpoint
  linarith only [last.2]

private theorem loses {v : Real} (cut : v <= 10613777/10000000) :
    TimePowers.exactY < 1000000 * |v - TimePowers.exactY| := by
  linarith only [cut,TimePowers.target.1, neg_le_abs (v-TimePowers.exactY)]

theorem fail (i : Nat) (hi : Membership.mem [213,214,215] i) :
    TimePowers.exactY < 1000000 * |result i - TimePowers.exactY| := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl
  all_goals apply loses
  case inl => exact cutoff2
  case inr.inl => exact cutoff4
  case inr.inr => exact cutoff8

end
end RepeatedLogState
#print axioms RepeatedLogState.fail
