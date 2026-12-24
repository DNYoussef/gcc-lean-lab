import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- A lower supporting function at each point suffices for endpoint comparison.
   The active function may change infinitely often. -/
noncomputable section
namespace Warp.Transfer
open Set
set_option autoImplicit false

theorem supported {F : Real -> Real} {a b : Real}
    (hab : a <= b) (hf : ContinuousOn F (Icc a b))
    (support : forall x, Membership.mem (Icc a b) x ->
       Exists fun g : Real -> Real => Exists fun d : Real =>
         And (HasDerivAt g d x) (And (0 <= d)
           (And (g x = F x) (forall z, g z <= F z)))) :
    F a <= F b := by
  apply le_of_neg_le_neg
  apply image_le_of_liminf_slope_right_le_deriv_boundary (f := -F)
    (B := fun _ => - F a) (B' := fun _ => 0) hf.neg (le_refl _)
    continuousOn_const (fun x _ => (hasDerivAt_const x _).hasDerivWithinAt)
    _ (right_mem_Icc.mpr hab)
  intro x hx r hr
  have hh := support x (Ico_subset_Icc_self hx)
  apply Exists.elim hh
  intro g hgg
  apply Exists.elim hgg
  intro d htop
  have hd := htop.1
  have hz := htop.2.1
  have he := htop.2.2.1
  have hbelow := htop.2.2.2
  have h := (hd.neg.hasDerivWithinAt (s := Ici x)).liminf_right_slope_le
    (show -d < r from lt_of_le_of_lt (neg_nonpos.mpr hz) hr)
  have right : Filter.Eventually (fun z => x < z) (nhdsWithin x (Ioi x)) := self_mem_nhdsWithin
  refine (h.and_eventually right).mono ?_
  intro z hz'
  refine lt_of_le_of_lt ?_ hz'.1
  simp only [slope_def_field, Pi.neg_apply, he]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (neg_le_neg (hbelow z)) _)
    (sub_nonneg.mpr hz'.2.le)

end Warp.Transfer
#print axioms Warp.Transfer.supported
