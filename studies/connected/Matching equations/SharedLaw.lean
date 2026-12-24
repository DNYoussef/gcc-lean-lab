import LogisticLaw
import ThirdLine

namespace SharedLaw
open MeasureTheory LogisticArea LogisticLaw ThirdLine

variable {h : Real} {W : Type*} [MeasurableSpace W] {mu : Measure W}
  [IsProbabilityMeasure mu] {Z : W -> Real}

theorem expected_envelope (hh : 0 < h) (hz : Integrable Z mu)
    (law : forall t, mu.real {w | t < Z w} = tail h t)
    (mean : integral mu Z = 0) {t : Real} (ht : 0 <= t) :
    integral mu (fun w => envelope t (Z w)) = shared h t := by
  have symm : stop h (-t) = t + stop h t := by
    have eq : GK.Maslov.plus h 0 t = GK.Maslov.plus h t 0 := by
      unfold GK.Maslov.plus
      rw [add_comm]
    simpa only [<- plus_eq hh, zero_sub, zero_add, sub_zero] using eq
  have pos (r : Real) : Integrable (fun w => max 0 (Z w - r)) mu :=
    (integrable_const (0 : Real)).sup (hz.sub (integrable_const r))
  have flip (z : Real) : max 0 (-z-t) = max 0 (z - -t) - (z - -t) := by
    simp only [max_def]
    split_ifs <;> linarith
  have hc : Integrable (fun _ => t) mu := integrable_const t
  have hn : Integrable (fun _ => -t) mu := integrable_const (-t)
  simp only [hinges ht, flip]
  erw [integral_add (hc.add (pos t)) ((pos (-t)).sub (hz.sub hn)),
    integral_add hc (pos t), integral_sub (pos (-t)) (hz.sub hn),
    integral_sub hz hn, positive_part hh hz law, positive_part hh hz law, mean, symm]
  simp [shared]
  ring

theorem no_fit (hh : 0 < h) (hz : Integrable Z mu)
    (law : forall t, mu.real {w | t < Z w} = tail h t)
    (mean : integral mu Z = 0) {width : Real} (hw : 0 < width) (offset : Real) :
    Not (forall t, 0 <= t ->
      integral mu (fun w => envelope t (Z w)) = pool width t + offset) := by
  intro fit
  exact ThirdLine.no_fit hh hw offset fun t ht =>
    (expected_envelope hh hz law mean ht).symm.trans (fit t ht)

end SharedLaw

#print axioms SharedLaw.expected_envelope
#print axioms SharedLaw.no_fit
