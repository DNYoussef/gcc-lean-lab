import GKRelatives.Maslov
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/- Real tail areas only. At temperature d / log 2 the exponential in
   the tail is the base-two exponential of x / d. -/
namespace LogisticArea
open Real Filter MeasureTheory
noncomputable section

def tail (h x : Real) := 1 / (1 + exp (x / h))
def stop (h t : Real) := h * log (1 + exp (-t / h))

variable {h : Real}

theorem stop_derivative (hh : 0 < h) (x : Real) :
    HasDerivAt (stop h) (-tail h x) x := by
  have pos : 0 < 1 + exp (-x / h) := add_pos one_pos (exp_pos _)
  have hd := (((((hasDerivAt_id' x).neg.div_const h).exp).const_add 1).log pos.ne').const_mul h
  unfold stop tail
  convert hd using 1
  simp only [Pi.neg_apply, neg_div, exp_neg]
  have he := exp_pos (x / h)
  field_simp
  ring

theorem integral_tail (hh : 0 < h) (a b : Real) :
    intervalIntegral (tail h) a b volume = stop h a - stop h b := by
  have hc : Continuous (tail h) :=
    continuous_const.div (continuous_const.add (continuous_id.div_const h).rexp)
      (fun x => (add_pos one_pos (exp_pos _)).ne')
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => -stop h x) (f' := tail h)
    (fun x _ => by simpa using (stop_derivative hh x).neg)
    (hc.intervalIntegrable a b)
  rw [eq]
  ring

theorem tail_limit (hh : 0 < h) (a : Real) :
    Tendsto (fun b => intervalIntegral (tail h) a b volume) atTop (nhds (stop h a)) := by
  have div : Tendsto (fun b : Real => b / h) atTop atTop :=
    tendsto_id.atTop_div_const hh
  have e : Tendsto (fun b : Real => exp (-b / h)) atTop (nhds 0) := by
    simp only [neg_div]
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp div)
  have zero : Tendsto (stop h) atTop (nhds 0) := by
    simpa [stop] using (((e.const_add 1).log (by norm_num)).const_mul h)
  simp only [integral_tail hh]
  simpa using zero.const_sub (stop h a)

theorem plus_eq (hh : 0 < h) (x y : Real) :
    x + stop h (x-y) = GK.Maslov.plus h x y := by
  have pos : 0 < 1 + exp (-(x-y) / h) := add_pos one_pos (exp_pos _)
  have factor : exp (x/h) + exp (y/h) = exp (x/h) * (1 + exp (-(x-y)/h)) := by
    rw [mul_add, mul_one, <- exp_add]
    congr 2
    ring
  rw [GK.Maslov.plus, factor, log_mul (exp_pos _).ne' pos.ne', log_exp, mul_add, stop]
  have cancel : h * (x/h) = x := by field_simp
  rw [cancel]

end
end LogisticArea

#print axioms LogisticArea.stop_derivative
#print axioms LogisticArea.integral_tail
#print axioms LogisticArea.tail_limit
#print axioms LogisticArea.plus_eq
