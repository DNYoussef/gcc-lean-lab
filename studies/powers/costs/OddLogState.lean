import RepeatedLogState
import TimePowers

set_option autoImplicit false
namespace OddLogState
noncomputable section
open RepeatedLogState

-- These private bounds use the imported rate, midpoint, run and endpoint.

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


private theorem cutoff3 : RepeatedLogState.endpoint 3 <= 10613777/10000000 := by
  have z0 : (0:Real) <= run 3 0 /\ run 3 0 <= (0:Real) := by norm_num [run]
  have f0 : (1:Real) <= rate (run 3 0) /\ rate (run 3 0) <= (1:Real) := by
    apply rateBounds z0 <;> norm_num [poly]
  have m0 : (5208333/500000000:Real) <= mid 3 (run 3 0) /\ mid 3 (run 3 0) <= (10416667/1000000000:Real) := by
    unfold mid
    constructor <;> linarith only [z0.1,z0.2,f0.1,f0.2]
  have g0 : (983471453/1000000000:Real) <= rate (mid 3 (run 3 0)) /\ rate (mid 3 (run 3 0)) <= (196694291/200000000:Real) := by
    apply rateBounds m0 <;> norm_num [poly]
  have z1 : (5122247/250000000:Real) <= run 3 1 /\ run 3 1 <= (20488989/1000000000:Real) := by
    change (5122247/250000000:Real) <= (run 3 0 + rate (mid 3 (run 3 0)) / (16*(3:Real))) /\ (run 3 0 + rate (mid 3 (run 3 0)) / (16*(3:Real))) <= (20488989/1000000000:Real)
    constructor <;> linarith only [z0.1,z0.2,g0.1,g0.2]
  have f1 : (193549827/200000000:Real) <= rate (run 3 1) /\ rate (run 3 1) <= (967749139/1000000000:Real) := by
    apply rateBounds z1 <;> norm_num [poly]
  have m1 : (7642427/250000000:Real) <= mid 3 (run 3 1) /\ mid 3 (run 3 1) <= (3056971/100000000:Real) := by
    unfold mid
    constructor <;> linarith only [z1.1,z1.2,f1.1,f1.2]
  have g1 : (476132683/500000000:Real) <= rate (mid 3 (run 3 1)) /\ rate (mid 3 (run 3 1)) <= (29758293/31250000:Real) := by
    apply rateBounds m1 <;> norm_num [poly]
  have z2 : (40327849/1000000000:Real) <= run 3 2 /\ run 3 2 <= (40327851/1000000000:Real) := by
    change (40327849/1000000000:Real) <= (run 3 1 + rate (mid 3 (run 3 1)) / (16*(3:Real))) /\ (run 3 1 + rate (mid 3 (run 3 1)) / (16*(3:Real))) <= (40327851/1000000000:Real)
    constructor <;> linarith only [z1.1,z1.2,g1.1,g1.2]
  have f2 : (187502617/200000000:Real) <= rate (run 3 2) /\ rate (run 3 2) <= (937513111/1000000000:Real) := by
    apply rateBounds z2 <;> norm_num [poly]
  have m2 : (5009361/100000000:Real) <= mid 3 (run 3 2) /\ mid 3 (run 3 2) <= (50093613/1000000000:Real) := by
    unfold mid
    constructor <;> linarith only [z2.1,z2.2,f2.1,f2.2]
  have g2 : (184595617/200000000:Real) <= rate (mid 3 (run 3 2)) /\ rate (mid 3 (run 3 2)) <= (922978157/1000000000:Real) := by
    apply rateBounds m2 <;> norm_num [poly]
  have z3 : (59556559/1000000000:Real) <= run 3 3 /\ run 3 3 <= (59556563/1000000000:Real) := by
    change (59556559/1000000000:Real) <= (run 3 2 + rate (mid 3 (run 3 2)) / (16*(3:Real))) /\ (run 3 2 + rate (mid 3 (run 3 2)) / (16*(3:Real))) <= (59556563/1000000000:Real)
    constructor <;> linarith only [z2.1,z2.2,g2.1,g2.2]
  have physical : (42454631/40000000:Real) <= Real.exp (run 3 3) /\ Real.exp (run 3 3) <= (212273159/200000000:Real) := by
    apply expBounds z3 <;> norm_num [poly]
  unfold endpoint
  linarith only [physical.2]

theorem fail3 : TimePowers.exactY < 1000000 * |RepeatedLogState.endpoint 3 - TimePowers.exactY| := by
  linarith only [cutoff3, TimePowers.target.1, neg_le_abs (RepeatedLogState.endpoint 3-TimePowers.exactY)]

private theorem cutoff5 : RepeatedLogState.endpoint 5 <= 10613777/10000000 := by
  have z0 : (0:Real) <= run 5 0 /\ run 5 0 <= (0:Real) := by norm_num [run]
  have f0 : (1:Real) <= rate (run 5 0) /\ rate (run 5 0) <= (1:Real) := by
    apply rateBounds z0 <;> norm_num [poly]
  have m0 : (1/160:Real) <= mid 5 (run 5 0) /\ mid 5 (run 5 0) <= (1/160:Real) := by
    unfold mid
    constructor <;> linarith only [z0.1,z0.2,f0.1,f0.2]
  have g0 : (990049833/1000000000:Real) <= rate (mid 5 (run 5 0)) /\ rate (mid 5 (run 5 0)) <= (495024917/500000000:Real) := by
    apply rateBounds m0 <;> norm_num [poly]
  have z1 : (6187811/500000000:Real) <= run 5 1 /\ run 5 1 <= (12375623/1000000000:Real) := by
    change (6187811/500000000:Real) <= (run 5 0 + rate (mid 5 (run 5 0)) / (16*(5:Real))) /\ (run 5 0 + rate (mid 5 (run 5 0)) / (16*(5:Real))) <= (12375623/1000000000:Real)
    constructor <;> linarith only [z0.1,z0.2,g0.1,g0.2]
  have f1 : (196078751/200000000:Real) <= rate (run 5 1) /\ rate (run 5 1) <= (490196879/500000000:Real) := by
    apply rateBounds z1 <;> norm_num [poly]
  have m1 : (9251541/500000000:Real) <= mid 5 (run 5 1) /\ mid 5 (run 5 1) <= (4625771/250000000:Real) := by
    unfold mid
    constructor <;> linarith only [z1.1,z1.2,f1.1,f1.2]
  have g1 : (485414499/500000000:Real) <= rate (mid 5 (run 5 1)) /\ rate (mid 5 (run 5 1)) <= (970829003/1000000000:Real) := by
    apply rateBounds m1 <;> norm_num [poly]
  have z2 : (3063873/125000000:Real) <= run 5 2 /\ run 5 2 <= (12255493/500000000:Real) := by
    change (3063873/125000000:Real) <= (run 5 1 + rate (mid 5 (run 5 1)) / (16*(5:Real))) /\ (run 5 1 + rate (mid 5 (run 5 1)) / (16*(5:Real))) <= (12255493/500000000:Real)
    constructor <;> linarith only [z1.1,z1.2,g1.1,g1.2]
  have f2 : (240385369/250000000:Real) <= rate (run 5 2) /\ rate (run 5 2) <= (480770741/500000000:Real) := by
    apply rateBounds z2 <;> norm_num [poly]
  have m2 : (15260309/500000000:Real) <= mid 5 (run 5 2) /\ mid 5 (run 5 2) <= (30520621/1000000000:Real) := by
    unfold mid
    constructor <;> linarith only [z2.1,z2.2,f2.1,f2.2]
  have g2 : (476170081/500000000:Real) <= rate (mid 5 (run 5 2)) /\ rate (mid 5 (run 5 2)) <= (952340173/1000000000:Real) := by
    apply rateBounds m2 <;> norm_num [poly]
  have z3 : (9103809/250000000:Real) <= run 5 3 /\ run 5 3 <= (36415239/1000000000:Real) := by
    change (9103809/250000000:Real) <= (run 5 2 + rate (mid 5 (run 5 2)) / (16*(5:Real))) /\ (run 5 2 + rate (mid 5 (run 5 2)) / (16*(5:Real))) <= (36415239/1000000000:Real)
    constructor <;> linarith only [z2.1,z2.2,g2.1,g2.2]
  have f3 : (471700247/500000000:Real) <= rate (run 5 3) /\ rate (run 5 3) <= (943400513/1000000000:Real) := by
    apply rateBounds z3 <;> norm_num [poly]
  have m3 : (42311489/1000000000:Real) <= mid 5 (run 5 3) /\ mid 5 (run 5 3) <= (42311493/1000000000:Real) := by
    unfold mid
    constructor <;> linarith only [z3.1,z3.2,f3.1,f3.2]
  have g3 : (116817787/125000000:Real) <= rate (mid 5 (run 5 3)) /\ rate (mid 5 (run 5 3)) <= (233635583/250000000:Real) := by
    apply rateBounds m3 <;> norm_num [poly]
  have z4 : (24048507/500000000:Real) <= run 5 4 /\ run 5 4 <= (48097019/1000000000:Real) := by
    change (24048507/500000000:Real) <= (run 5 3 + rate (mid 5 (run 5 3)) / (16*(5:Real))) /\ (run 5 3 + rate (mid 5 (run 5 3)) / (16*(5:Real))) <= (48097019/1000000000:Real)
    constructor <;> linarith only [z3.1,z3.2,g3.1,g3.2]
  have f4 : (925931301/1000000000:Real) <= rate (run 5 4) /\ rate (run 5 4) <= (925931363/1000000000:Real) := by
    apply rateBounds z4 <;> norm_num [poly]
  have m4 : (13471021/250000000:Real) <= mid 5 (run 5 4) /\ mid 5 (run 5 4) <= (53884091/1000000000:Real) := by
    unfold mid
    constructor <;> linarith only [z4.1,z4.2,f4.1,f4.2]
  have g4 : (458698689/500000000:Real) <= rate (mid 5 (run 5 4)) /\ rate (mid 5 (run 5 4)) <= (229349371/250000000:Real) := by
    apply rateBounds m4 <;> norm_num [poly]
  have z5 : (59564481/1000000000:Real) <= run 5 5 /\ run 5 5 <= (7445561/125000000:Real) := by
    change (59564481/1000000000:Real) <= (run 5 4 + rate (mid 5 (run 5 4)) / (16*(5:Real))) /\ (run 5 4 + rate (mid 5 (run 5 4)) / (16*(5:Real))) <= (7445561/125000000:Real)
    constructor <;> linarith only [z4.1,z4.2,g4.1,g4.2]
  have physical : (1061374183/1000000000:Real) <= Real.exp (run 5 5) /\ Real.exp (run 5 5) <= (530687103/500000000:Real) := by
    apply expBounds z5 <;> norm_num [poly]
  unfold endpoint
  linarith only [physical.2]

theorem fail5 : TimePowers.exactY < 1000000 * |RepeatedLogState.endpoint 5 - TimePowers.exactY| := by
  linarith only [cutoff5, TimePowers.target.1, neg_le_abs (RepeatedLogState.endpoint 5-TimePowers.exactY)]

end
end OddLogState
#print axioms OddLogState.fail3
#print axioms OddLogState.fail5
