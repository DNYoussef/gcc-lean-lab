import GrossmanKatz.Meta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.Chebyshev

namespace GK.Meta
open Set intervalIntegral

variable {a b c L : Real} {v : Weight} {f g : Real -> Real}

private theorem tent {r : Real -> Real} {K : Real} (hab : a <= b)
    (hr : ContinuousOn r (Icc a b))
    (left : forall x, Membership.mem (Icc a b) x -> r x <= K * (x-a))
    (right : forall x, Membership.mem (Icc a b) x -> r x <= K * (b-x)) :
    intervalIntegral r a b MeasureTheory.volume <= K / 4 * (b-a)^2 := by
  let m := (a+b)/2
  have am : a <= m := by unfold m; linarith
  have mb : m <= b := by unfold m; linarith
  have l : IntervalIntegrable r MeasureTheory.volume a m :=
    (hr.mono (uIcc_subset_Icc (left_mem_Icc.mpr hab) (And.intro am mb))).intervalIntegrable
  have u : IntervalIntegrable r MeasureTheory.volume m b :=
    (hr.mono (uIcc_subset_Icc (And.intro am mb) (right_mem_Icc.mpr hab))).intervalIntegrable
  rw [<- integral_add_adjacent_intervals l u]
  have hl := integral_mono_on (g := fun x => K * (x-a)) am l
    ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
    (fun x hx => left x (And.intro hx.1 (hx.2.trans mb)))
  have hu := integral_mono_on (g := fun x => K * (b-x)) mb u
    ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
    (fun x hx => right x (And.intro (am.trans hx.1) hx.2))
  apply (add_le_add hl hu).trans
  rw [integral_const_mul, integral_const_mul,
    integral_sub (f := fun x => x) (continuous_id.intervalIntegrable _ _) intervalIntegral.intervalIntegrable_const,
    integral_sub (g := fun x => x) intervalIntegral.intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    integral_const, integral_const, integral_id, integral_id, smul_eq_mul, smul_eq_mul]
  unfold m
  exact le_of_eq (by ring)

def GridSlope (u : Real -> Real) (s : Set Real) (L : Real) : Prop :=
  forall x y, Membership.mem s x -> Membership.mem s y -> abs (u x - u y) <= L * abs (x-y)

theorem cell_bound (hab : a <= b) (hc : 0 <= c)
    (hv : SmoothOn v (uIcc a b))
    (slope : forall x, Membership.mem (uIcc a b) x -> deriv v x = c)
    (hf : SmoothOn f (uIcc a b)) (hg : SmoothOn g (uIcc a b))
    (lf : GridSlope f (uIcc a b) L) (lg : GridSlope g (uIcc a b) L)
    (ha : f a = g a) (hb : f b = g b) :
    abs (change v f a b - change v g a b) <= c*L/2 * (b-a)^2 := by
  have dv := fun x hx => (hv.1 x hx).hasDerivAt
  have iv : IntervalIntegrable (deriv v) MeasureTheory.volume a b := hv.2.intervalIntegrable
  have cf : ContinuousOn f (uIcc a b) := fun x hx => (hf.1 x hx).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (uIcc a b) := fun x hx => (hg.1 x hx).continuousAt.continuousWithinAt
  have bound (x y : Real) (hx : Membership.mem (Icc a b) x)
      (hy : Membership.mem (Icc a b) y) (same : f y = g y) :
      abs (deriv v x * g x - deriv v x * f x) <= (2*c*L) * abs (x-y) := by
    have hx' := Icc_subset_uIcc hx
    have hy' := Icc_subset_uIcc hy
    rw [<- mul_sub, abs_mul, slope x hx', abs_of_nonneg hc]
    have step := abs_sub_le (g x) (f y) (f x)
    rw [abs_sub_comm (f y), same] at step
    have h := lf x y hx' hy'
    rw [same] at h
    have pair := step.trans (add_le_add (lg x y hx' hy') h)
    exact (mul_le_mul_of_nonneg_left pair hc).trans (le_of_eq (by ring))
  unfold change Weight.integral
  rw [integral_mul_deriv_eq_deriv_mul dv (fun x hx => (hf.1 x hx).hasDerivAt) iv
        hf.2.intervalIntegrable,
      integral_mul_deriv_eq_deriv_mul dv (fun x hx => (hg.1 x hx).hasDerivAt) iv
        hg.2.intervalIntegrable, ha, hb, sub_sub_sub_cancel_left,
      <- integral_sub (f := fun x => deriv v x * g x) (g := fun x => deriv v x * f x)
        (hv.2.mul cg).intervalIntegrable (hv.2.mul cf).intervalIntegrable,
      <- Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm hab).trans
  rw [show c*L/2 = 2*c*L/4 by ring]
  refine tent hab (((hv.2.mul cg).sub (hv.2.mul cf)).norm.mono Icc_subset_uIcc) ?_ ?_
  . intro x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] using
      bound x a hx (left_mem_Icc.mpr hab) ha
  intro x hx
  simpa only [Real.norm_eq_abs, abs_sub_comm x b, abs_of_nonneg (sub_nonneg.mpr hx.2)] using
    bound x b hx (right_mem_Icc.mpr hab) hb

theorem grid_bound (p : Nat -> Real) (n : Nat) (inc : MonotoneOn p (Icc 0 n))
    (hc : 0 <= c) (hv : SmoothOn v (Icc (p 0) (p n)))
    (slope : forall x, Membership.mem (Icc (p 0) (p n)) x -> deriv v x = c)
    (hf : SmoothOn f (Icc (p 0) (p n))) (hg : SmoothOn g (Icc (p 0) (p n)))
    (lf : GridSlope f (Icc (p 0) (p n)) L) (lg : GridSlope g (Icc (p 0) (p n)) L)
    (agree : forall i, i <= n -> f (p i) = g (p i)) :
    abs (change v f (p 0) (p n) - change v g (p 0) (p n)) <=
      c*L/2 * (Finset.range n).sum (fun i => (p (i+1) - p i)^2) := by
  have node (i : Nat) (hi : i <= n) : Membership.mem (Icc 0 n) i := And.intro (Nat.zero_le _) hi
  have inner (i : Nat) (hi : i <= n) : Membership.mem (Icc (p 0) (p n)) (p i) :=
    And.intro (inc (node 0 (Nat.zero_le _)) (node i hi) (Nat.zero_le _))
      (inc (node i hi) (node n le_rfl) hi)
  have sub (i : Nat) (hi : i < n) := uIcc_subset_Icc (inner i hi.le) (inner (i+1) hi)
  have total (u : Real -> Real) (hu : SmoothOn u (Icc (p 0) (p n))) :
      (Finset.range n).sum (fun i => change v u (p i) (p (i+1))) = change v u (p 0) (p n) := by
    apply sum_integral_adjacent_intervals
    intro i hi
    exact (v.cont.continuousOn.mul (hu.2.mono (sub i hi))).intervalIntegrable
  rw [<- total f hf, <- total g hg, <- Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.mem_range.mp hi
  have restrict {u : Real -> Real} (hu : SmoothOn u (Icc (p 0) (p n))) :
      SmoothOn u (uIcc (p i) (p (i+1))) :=
    And.intro (fun x hx => hu.1 x (sub i h hx)) (hu.2.mono (sub i h))
  exact cell_bound (inc (node i h.le) (node (i+1) h) (Nat.le_succ i)) hc (restrict hv)
    (fun x hx => slope x (sub i h hx)) (restrict hf) (restrict hg)
    (fun x y hx hy => lf x y (sub i h hx) (sub i h hy))
    (fun x y hx hy => lg x y (sub i h hx) (sub i h hy)) (agree i h.le) (agree (i+1) h)

/-- Equal gaps minimize the sum in the bound for the same endpoints.
    This makes no assertion that two paths attain the diameter bound. -/
theorem equal_grid_min (p q : Nat -> Real) (n : Nat) (hn : 0 < n)
    (start : q 0 = p 0) (finish : q n = p n)
    (step : Real) (equal : forall i, i < n -> q (i+1) - q i = step) :
    (Finset.range n).sum (fun i => (q (i+1) - q i)^2) <=
      (Finset.range n).sum (fun i => (p (i+1) - p i)^2) := by
  have lower : ((Finset.range n).sum (fun i => p (i+1) - p i))^2 <=
      ((Finset.range n).card : Real) * (Finset.range n).sum (fun i => (p (i+1) - p i)^2) :=
    sq_sum_le_card_mul_sum_sq
  have size := Finset.sum_range_sub q n
  rw [finish, start] at size
  rw [Finset.sum_range_sub, <- size, Finset.card_range] at lower
  have eq (i : Nat) (hi : Membership.mem (Finset.range n) i) := equal i (Finset.mem_range.mp hi)
  rw [Finset.sum_congr rfl eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at lower
  rw [Finset.sum_congr rfl (fun i hi => congrArg (fun t : Real => t^2) (eq i hi)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ (show 0 < (n : Real) from Nat.cast_pos.mpr hn)
  exact (le_of_eq (by ring)).trans lower

#print axioms equal_grid_min
#print axioms cell_bound
#print axioms grid_bound
end GK.Meta
