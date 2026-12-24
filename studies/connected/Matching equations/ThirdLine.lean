import LogisticArea

/- Volume I, Example 5.24. The shared real slope has tail as in LogisticArea.
   For nonnegative t the book gives shared h t in base two when h=1/log 2.
   The derivative proof below works for any positive scale and offset. -/
namespace ThirdLine
open Real LogisticArea Set

noncomputable section

def envelope (t z : Real) := max (max (-z) z) t

theorem invisible {t : Real} (ht : t <= 0) (z : Real) :
    envelope t z = abs z := by
  rw [envelope, max_comm (-z), <- abs_eq_max_neg, max_eq_left (ht.trans (abs_nonneg z))]

theorem hinges {t : Real} (ht : 0 <= t) (z : Real) :
    envelope t z = t + max 0 (z-t) + max 0 (-z-t) := by
  unfold envelope
  simp only [max_def]
  split_ifs <;> linarith

def shared (h t : Real) := t + 2 * stop h t
def pool (w t : Real) := w * log (2 + exp (t/w))

theorem in_lab (w t : Real) :
    GK.Maslov.smoothMax w Finset.univ (fun i : Fin 3 => if i = 1 then t else 0) = pool w t := by
  unfold GK.Maslov.smoothMax pool
  apply congrArg (fun z => w * log z)
  simp [Fin.sum_univ_succ]
  ring

theorem shared_slope {h : Real} (hh : 0 < h) :
    HasDerivAt (shared h) 0 0 := by
  have d := (hasDerivAt_id' (0:Real)).add ((stop_derivative hh 0).const_mul 2)
  convert d using 1
  norm_num [tail]

theorem pool_slope {w : Real} (hw : 0 < w) (offset : Real) :
    HasDerivAt (fun t => pool w t + offset) (1/3) 0 := by
  have d := ((((((hasDerivAt_id' (0:Real)).div_const w).exp).const_add 2).log
    (by norm_num)).const_mul w).add_const offset
  convert d using 1
  rw [zero_div, exp_zero]
  field_simp
  ring

/-- Even matching at zero by hand cannot make these two continuations agree. -/
theorem no_fit {h w : Real} (hh : 0 < h) (hw : 0 < w) (offset : Real) :
    Not (forall t, 0 <= t -> shared h t = pool w t + offset) := by
  intro fit
  have agree : HasDerivWithinAt (shared h) (1/3) (Ici 0) 0 :=
    (pool_slope hw offset).hasDerivWithinAt.congr (fun x hx => fit x hx) (fit 0 le_rfl)
  have eq := ((shared_slope hh).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (agree.derivWithin (uniqueDiffWithinAt_Ici 0))
  norm_num at eq

end
#print axioms invisible
#print axioms hinges
#print axioms in_lab
#print axioms shared_slope
#print axioms pool_slope
#print axioms no_fit
end ThirdLine
