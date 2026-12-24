import GrossmanKatz.Meta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace GK.Meta
open Set intervalIntegral

variable {a b e L delta : Real} {v : Weight} {f g : Real -> Real}
    (hab : a < b) (hv : SmoothOn v (uIcc a b))
    (rise : forall x, Membership.mem (uIcc a b) x -> 0 <= deriv v x)
    (hf : SmoothOn f (uIcc a b)) (hg : SmoothOn g (uIcc a b))
    (ha : f a = g a) (hb : f b = g b)

include hab hv rise hf hg ha hb

/-- Integration by parts cancels both boundary terms. -/
theorem change_bound (near : forall x, Membership.mem (uIcc a b) x -> abs (f x - g x) <= e) :
    abs (change v f a b - change v g a b) <= e * (v b - v a) := by
  have dv := fun x hx => (hv.1 x hx).hasDerivAt
  have iv : IntervalIntegrable (deriv v) MeasureTheory.volume a b := hv.2.intervalIntegrable
  have cf : ContinuousOn f (uIcc a b) := fun x hx => (hf.1 x hx).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (uIcc a b) := fun x hx => (hg.1 x hx).continuousAt.continuousWithinAt
  unfold change Weight.integral
  rw [integral_mul_deriv_eq_deriv_mul dv (fun x hx => (hf.1 x hx).hasDerivAt) iv
        hf.2.intervalIntegrable,
      integral_mul_deriv_eq_deriv_mul dv (fun x hx => (hg.1 x hx).hasDerivAt) iv
        hg.2.intervalIntegrable, ha, hb, sub_sub_sub_cancel_left,
      <- integral_sub (f := fun x => deriv v x * g x) (g := fun x => deriv v x * f x)
        (hv.2.mul cg).intervalIntegrable (hv.2.mul cf).intervalIntegrable,
      <- Real.norm_eq_abs,
      <- integral_eq_sub_of_hasDerivAt dv iv, <- integral_const_mul]
  apply (norm_integral_le_integral_norm hab.le).trans
  refine integral_mono_on hab.le
    ((hv.2.mul cg).sub (hv.2.mul cf)).norm.intervalIntegrable
    (continuousOn_const.mul hv.2).intervalIntegrable ?_
  intro x hx
  have mem := Icc_subset_uIcc hx
  rw [Real.norm_eq_abs, <- mul_sub, abs_mul, abs_of_nonneg (rise x mem), abs_sub_comm, mul_comm]
  exact mul_le_mul_of_nonneg_right (near x mem) (rise x mem)

/-- A finite net gives a quantitative guarantee with a common slope bound. -/
theorem sampled_change_bound (S : Finset Real) (hL : 0 <= L)
    (net : forall x, Membership.mem (uIcc a b) x -> exists y,
      Membership.mem S y /\ Membership.mem (uIcc a b) y /\ abs (x-y) <= delta)
    (agree : forall y, Membership.mem S y -> f y = g y)
    (lf : forall x y, Membership.mem (uIcc a b) x -> Membership.mem (uIcc a b) y ->
      abs (f x - f y) <= L * abs (x-y))
    (lg : forall x y, Membership.mem (uIcc a b) x -> Membership.mem (uIcc a b) y ->
      abs (g x - g y) <= L * abs (x-y)) :
    abs (change v f a b - change v g a b) <= (2*L*delta) * (v b - v a) := by
  apply change_bound hab hv rise hf hg ha hb
  intro x hx
  cases net x hx; rename_i y hy
  have triangle := abs_sub_le (f x) (f y) (g x)
  rw [abs_sub_comm (f y), agree y hy.1] at triangle
  have left := lf x y hx hy.2.1
  rw [agree y hy.1] at left
  linarith only [triangle, left, lg x y hx hy.2.1, mul_le_mul_of_nonneg_left hy.2.2 hL]

theorem gradient_bound (u : Weight)
    (near : forall x, Membership.mem (uIcc a b) x -> abs (f x - g x) <= e) :
    abs (gradient u v f a b - gradient u v g a b) <= e * (v b - v a) / u.mass a b := by
  have pos : 0 < u.mass a b :=
    intervalIntegral.integral_pos hab u.cont.continuousOn (fun x _ => (u.pos x).le)
      (Exists.intro a (And.intro (left_mem_Icc.mpr hab.le) (u.pos a)))
  rw [gradient, gradient, <- sub_div, abs_div, abs_of_pos pos]
  exact div_le_div_of_nonneg_right (change_bound hab hv rise hf hg ha hb near) pos.le

#print axioms change_bound
#print axioms sampled_change_bound
#print axioms gradient_bound
end GK.Meta
