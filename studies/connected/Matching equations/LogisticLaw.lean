import LogisticArea
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/- The strict tail is a hypothesis. No construction of a random variable is needed. -/
namespace LogisticLaw
open LogisticArea MeasureTheory Filter Set

variable {h : Real} {W : Type*} [MeasurableSpace W] {mu : Measure W}
  [IsProbabilityMeasure mu] {Z : W -> Real}

theorem positive_part (hh : 0 < h) (hz : Integrable Z mu)
    (law : forall t, mu.real {w | t < Z w} = tail h t) (t : Real) :
    integral mu (fun w => max 0 (Z w - t)) = stop h t := by
  have hi : Integrable (fun w => max 0 (Z w - t)) mu :=
    (integrable_const (0 : Real)).sup (hz.sub (integrable_const t))
  rw [hi.integral_eq_integral_meas_lt (Eventually.of_forall (fun w => le_max_left _ _))]
  trans integral (volume.restrict (Ioi (0 : Real))) (fun u => tail h (u+t))
  next =>
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp only
    rw [<- law]
    congr 1
    ext w
    simp only [mem_setOf_eq, lt_max_iff, not_lt.mpr (le_of_lt (mem_Ioi.mp hu)),
      false_or, lt_sub_iff_add_lt]
  have lim := (tail_limit hh t).comp (tendsto_atTop_add_const_right atTop t tendsto_id)
  simp only [Function.comp_def, integral_tail hh] at lim
  have hd : forall u : Real, HasDerivAt (fun x => stop h t - stop h (x+t))
      (tail h (u+t)) u := by
    intro u
    simpa using (((stop_derivative hh (u+t)).comp u
      ((hasDerivAt_id' u).add_const t)).const_sub (stop h t))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun u _ => hd u)
    (fun u _ => by unfold tail; positivity) lim]
  simp

theorem expected_max (hh : 0 < h) (hz : Integrable Z mu)
    (law : forall t, mu.real {w | t < Z w} = tail h t) (x y : Real) :
    integral mu (fun w => max x (y + Z w)) = GK.Maslov.plus h x y := by
  have hi : Integrable (fun w => max 0 (Z w - (x-y))) mu :=
    (integrable_const (0 : Real)).sup (hz.sub (integrable_const _))
  rw [<- plus_eq hh, <- positive_part hh hz law]
  have eq : (fun w => max x (y + Z w)) = fun w => x + max 0 (Z w - (x-y)) := by
    funext w
    rw [add_max, add_zero]
    congr 1
    ring
  rw [eq, integral_add (integrable_const x) hi]
  simp

theorem affine_max (hh : 0 < h) (hz : Integrable Z mu)
    (law : forall t, mu.real {w | t < Z w} = tail h t)
    (mean : integral mu Z = 0) (x y m d : Real) (hd : 0 < d) :
    integral mu (fun w => max (x + m * Z w) (y + (m+d) * Z w)) =
      GK.Maslov.plus (d*h) x y := by
  have scaled : forall t, mu.real {w | t < d * Z w} = tail (d*h) t := by
    intro t
    have sets : {w | t < d * Z w} = {w | t / d < Z w} := by
      ext w
      simp only [mem_setOf_eq]
      field_simp
    rw [sets, law, tail, tail, div_div]
  have hi := hz.const_mul d
  have hj : Integrable (fun w => max x (y + d * Z w)) mu :=
    (integrable_const x).sup ((integrable_const y).add hi)
  have eq : (fun w => max (x + m * Z w) (y + (m+d) * Z w)) =
      fun w => m * Z w + max x (y + d * Z w) := by
    funext w
    rw [add_max]
    congr 1 <;> ring
  rw [eq, integral_add (hz.const_mul m) hj, integral_const_mul, mean,
      mul_zero, zero_add, expected_max (mul_pos hd hh) hi scaled]

end LogisticLaw

#print axioms LogisticLaw.affine_max

#print axioms LogisticLaw.positive_part
#print axioms LogisticLaw.expected_max
