import SharedLaw

namespace ThreeScores
open ThirdLine MeasureTheory Real

noncomputable def lab (w t : Real) :=
  GK.Maslov.smoothMax w Finset.univ (fun i : Fin 3 => if i = 1 then t else 0)

theorem increasing {w : Real} (hw : 0 < w) : StrictMono (lab w) := by
  intro s t hst
  rw [lab, lab, in_lab, in_lab, pool, pool]
  exact mul_lt_mul_of_pos_left (log_lt_log (by positivity)
    (add_lt_add_right (exp_lt_exp.mpr (div_lt_div_of_pos_right hst hw)) 2)) hw

variable {W : Type*} [MeasurableSpace W] {mu : Measure W} {Z : W -> Real}

-- The duplicate uses the same draw, including the same slope.
theorem duplicate (t : Real) (score : Real -> Real)
    (copy : forall z, score z = -z \/ score z = z \/ score z = t) :
    integral mu (fun a => max (envelope t (Z a)) (score (Z a))) =
      integral mu (fun a => envelope t (Z a)) := by
  apply congrArg (integral mu)
  funext a
  apply max_eq_left
  unfold envelope
  rcases copy (Z a) with e | e | e <;> rw [e] <;> simp

theorem dominated {s t : Real} (hs : s <= 0) (ht : t <= 0) :
    integral mu (fun a => envelope s (Z a)) =
      integral mu (fun a => envelope t (Z a)) := by
  simp only [invisible hs, invisible ht]

-- No distributional assumptions. For integrable draws on probability spaces these are expectations.
theorem no_fit_below {w : Real} (hw : 0 < w) (offset : Real) :
    Not (forall t, t <= 0 ->
      integral mu (fun a => envelope t (Z a)) = lab w t + offset) := by
  intro fit
  have eq := dominated (mu := mu) (Z := Z) (show (-1 : Real) <= 0 by norm_num) le_rfl
  rw [fit _ (by norm_num), fit _ le_rfl] at eq
  exact (increasing hw (show (-1 : Real) < 0 by norm_num)).ne (add_right_cancel eq)

theorem no_fit_above [IsProbabilityMeasure mu] {h : Real} (hh : 0 < h)
    (hz : Integrable Z mu) (law : forall t, mu.real {a | t < Z a} = LogisticArea.tail h t)
    (mean : integral mu Z = 0) {w : Real} (hw : 0 < w) (offset : Real) :
    Not (forall t, 0 <= t ->
      integral mu (fun a => envelope t (Z a)) = lab w t + offset) := by
  simpa only [lab, in_lab] using SharedLaw.no_fit hh hz law mean hw offset

end ThreeScores

#print axioms ThreeScores.increasing
#print axioms ThreeScores.duplicate
#print axioms ThreeScores.dominated
#print axioms ThreeScores.no_fit_below
#print axioms ThreeScores.no_fit_above

