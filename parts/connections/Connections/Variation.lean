import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Connections.Variation
open Set
set_option autoImplicit false

/-- A pointwise bound on the derivative of f by B times that of m
    integrates to a bound on the increments over the interval. -/
theorem compare_variation {a b B : Real} {f m df dm : Real -> Real}
    (ab : a <= b)
    (hf : forall x, Membership.mem (Icc a b) x -> HasDerivAt f (df x) x)
    (hm : forall x, Membership.mem (Icc a b) x -> HasDerivAt m (dm x) x)
    (bound : forall x, Membership.mem (Icc a b) x ->
      abs (df x) <= B * dm x) :
    abs (f b - f a) <= B * (m b - m a) := by
  have side : forall k : Real, abs k <= 1 ->
      k * (f b - f a) <= B * (m b - m a) := by
    intro k hk
    have d : forall x, Membership.mem (Icc a b) x ->
        HasDerivAt (fun y => k * f y - B * m y) (k * df x - B * dm x) x :=
      fun x hx => ((hf x hx).const_mul k).fun_sub ((hm x hx).const_mul B)
    have mono : AntitoneOn (fun y => k * f y - B * m y) (Icc a b) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
        (fun x hx => (d x hx).continuousAt.continuousWithinAt)
        (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt)
      intro x hx
      have cap := bound x (interior_subset hx)
      have low : k * df x <= abs (df x) := by
        apply le_trans (le_abs_self _)
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hk
      change k * df x - B * dm x <= 0
      linarith only [cap, low]
    have e := mono (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
    change k * f b - B * m b <= k * f a - B * m a at e
    linarith only [e]
  have up := side 1 (by norm_num)
  have down := side (-1) (by norm_num)
  exact abs_le.mpr (And.intro (by linarith only [down])
    (by linarith only [up]))

/-- If f vanishes at both ends, its size at a cut is controlled by the
    variation of m on either side of the cut. -/
theorem both_faces {a b r B : Real} {f m df dm : Real -> Real}
    (hr : Membership.mem (Icc a b) r)
    (hf : forall x, Membership.mem (Icc a b) x -> HasDerivAt f (df x) x)
    (hm : forall x, Membership.mem (Icc a b) x -> HasDerivAt m (dm x) x)
    (bound : forall x, Membership.mem (Icc a b) x ->
      abs (df x) <= B * dm x)
    (left : f a = 0) (right : f b = 0) :
    abs (f r) <= min (B * (m r - m a)) (B * (m b - m r)) := by
  have inner : Icc a r <= Icc a b := Icc_subset_Icc_right hr.2
  have outer : Icc r b <= Icc a b := Icc_subset_Icc_left hr.1
  have u := compare_variation hr.1 (fun x hx => hf x (inner hx))
    (fun x hx => hm x (inner hx)) (fun x hx => bound x (inner hx))
  have v := compare_variation hr.2 (fun x hx => hf x (outer hx))
    (fun x hx => hm x (outer hx)) (fun x hx => bound x (outer hx))
  rw [left, sub_zero] at u
  rw [right, zero_sub, abs_neg] at v
  exact le_min u v

end Connections.Variation
#print axioms Connections.Variation.compare_variation
#print axioms Connections.Variation.both_faces
