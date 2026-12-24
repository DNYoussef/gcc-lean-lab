import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

namespace Carse.Politics

open Set

-- Apply IVT to the displacement; antitonicity rules out two fixed points.
theorem uniqueFixed (f : Real -> Real)
    (hc : ContinuousOn f (Icc 0 1))
    (hs : MapsTo f (Icc 0 1) (Icc 0 1))
    (ha : AntitoneOn f (Icc 0 1)) :
    ExistsUnique (fun r => Icc (0 : Real) 1 r /\ f r = r) := by
  have h0 : Icc (0 : Real) 1 0 := And.intro le_rfl zero_le_one
  have h1 : Icc (0 : Real) 1 1 := And.intro zero_le_one le_rfl
  have hdisp : ContinuousOn (fun r => f r - r) (Icc 0 1) :=
    hc.sub continuousOn_id
  have h := intermediate_value_Icc' zero_le_one hdisp
    (show Icc (f 1 - 1) (f 0 - 0) 0 from
      And.intro (sub_nonpos.mpr (hs h1).2) (by simpa using (hs h0).1))
  let r := Classical.choose h
  have hr := (Classical.choose_spec h).1
  have fixed : f r = r := sub_eq_zero.mp (Classical.choose_spec h).2
  refine Exists.intro r (And.intro (And.intro hr fixed) ?_)
  intro t ht
  rcases le_total t r with h | h
  . have back := ha ht.1 hr h
    rw [fixed, ht.2] at back
    exact le_antisymm h back
  . have back := ha hr ht.1 h
    rw [fixed, ht.2] at back
    exact le_antisymm back h

noncomputable def belief (p r : Real) := p / (p + (1 - p) * r)

noncomputable def response (p S beta V k gamma r : Real) :=
  max 0 (min 1 ((V * min 1 (S / beta * belief p r) - gamma) / k))

theorem uniqueRate (p S beta V k gamma : Real) (hp : 0 < p) (hp1 : p < 1)
    (hS : 0 < S) (hb : 0 < beta) (hV : 0 < V) (hk : 0 < k) (_hg : 0 <= gamma) :
    ExistsUnique (fun r => Icc (0 : Real) 1 r /\ response p S beta V k gamma r = r) := by
  have pos (r : Real) (hr : Icc (0 : Real) 1 r) : 0 < p + (1-p)*r :=
    add_pos_of_pos_of_nonneg hp (mul_nonneg (sub_nonneg.mpr hp1.le) hr.1)
  apply uniqueFixed
  . have den : ContinuousOn (fun r : Real => p + (1-p)*r) (Icc 0 1) :=
      continuousOn_const.add (continuousOn_const.mul continuousOn_id)
    have post : ContinuousOn (belief p) (Icc 0 1) :=
      continuousOn_const.div den (fun r hr => ne_of_gt (pos r hr))
    unfold response
    exact continuousOn_const.sup (continuousOn_const.inf
      (((continuousOn_const.mul (continuousOn_const.inf (continuousOn_const.mul post))).sub
        continuousOn_const).div_const k))
  . intro r _
    exact And.intro (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))
  . intro r hr t ht h
    have den := add_le_add_left (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp1.le)) p
    have post : belief p t <= belief p r :=
      div_le_div_of_nonneg_left hp.le (pos r hr) (by simpa only [add_comm p] using den)
    exact max_le_max_left _ (min_le_min_left _
      (div_le_div_of_nonneg_right (sub_le_sub_right (mul_le_mul_of_nonneg_left
        (min_le_min_left _ (mul_le_mul_of_nonneg_left post (div_nonneg hS.le hb.le)))
          hV.le) gamma) hk.le))

end Carse.Politics
