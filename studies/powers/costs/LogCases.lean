import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace LogCases
noncomputable section

def y140 : Real :=
  1 + Real.log (3/2) * Real.sqrt (3/2) *
    (1 + Real.log (3/2)/16)^((-3:Real)/5) / 8

def y212 : Real := Real.exp (Real.exp (-1/20) / 16)

private theorem logLo : 2/5 < Real.log (3/2) := by
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0:Real) < 3/2)).mpr
  refine lt_of_le_of_lt (Real.exp_bound' (by norm_num : (0:Real) <= 2/5)
      (by norm_num) (by decide : 0 < (4:Nat))) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem logHi : Real.log (3/2) < 507/1250 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0:Real) < 3/2)).mpr
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num :
      (0:Real) <= 507/1250) 5)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem stageHi {z : Real} (hz : 41/40 <= z) :
    z^((-3:Real)/5) <= 493/500 := by
  have pos : 0 < z := by linarith only [hz]
  have low : ((41:Real)/40)^3 <= z^3 :=
    (show Odd (3:Nat) from by decide).pow_le_pow.mpr hz
  apply (show Odd (5:Nat) from by decide).pow_le_pow.mp
  rw [<- Real.rpow_mul_natCast pos.le,
      show (-3:Real)/5 * ((5:Nat):Real) = -((3:Nat):Real) by norm_num,
      Real.rpow_neg pos.le, Real.rpow_natCast, <- one_div]
  field_simp
  linarith only [low]

theorem upper140 : y140 < 10613/10000 := by
  have h := logLo
  have lpos : 0 < Real.log (3/2) := by linarith only [h]
  have sq : Real.sqrt (3/2) <= 49/40 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:Real) <= 3/2)]
  have a := mul_le_mul logHi.le sq (Real.sqrt_nonneg _) (by norm_num)
  have st := stageHi (show 41/40 <= 1 + Real.log (3/2)/16 by linarith only [h])
  have b := mul_le_mul a st (by positivity) (by norm_num)
  unfold y140
  linarith only [b]

private theorem inner : Real.exp (-1/20) <= 20/21 := by
  rw [neg_div, Real.exp_neg, <- one_div]
  field_simp
  linarith only [Real.add_one_le_exp (1/20)]

theorem upper212 : y212 < 106134/100000 := by
  have hi : Real.exp (-1/20)/16 <= 5/84 := by linarith only [inner]
  unfold y212
  refine lt_of_le_of_lt (Real.exp_le_exp.mpr hi) ?_
  refine lt_of_le_of_lt (Real.exp_bound' (by norm_num : (0:Real) <= 5/84)
      (by norm_num) (by decide : 0 < (4:Nat))) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem fail140 (E : Real) (lo : 10613788475341354/10000000000000000 <= E) :
    E < 1000000 * |y140 - E| := by
  linarith only [lo, upper140, neg_le_abs (y140 - E)]

theorem fail212 (E : Real) (lo : 10613788475341354/10000000000000000 <= E) :
    E < 1000000 * |y212 - E| := by
  linarith only [lo, upper212, neg_le_abs (y212 - E)]

end
end LogCases
#print axioms LogCases.fail140
#print axioms LogCases.fail212
