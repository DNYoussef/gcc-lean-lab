import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A finite physical error budget for a nearly exact scalar chart

The speed defect is measured against unit speed. The physical field
bound is needed on the interval between the true and proposed answers.
The defect along the solution and on this interval play different roles.
-/

set_option autoImplicit false
namespace Connections.Conditioning

variable {z g f y : Real -> Real} {p q s t M e : Real}

/-- A usable lower bound on absolute chart slope, without assuming its sign. -/
theorem localBound {v w : Real} (hw : |w| <= M) (he : |v*w-1| <= e) :
    1-e <= M * |v| := by
  have h := (abs_le.mp he).1
  calc
    1-e <= v*w := by linarith
    _ <= |v*w| := le_abs_self _
    _ = |w| * |v| := by rw [abs_mul, mul_comm]
    _ <= M * |v| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)

private theorem ordered (hp : p < q)
    (hz : forall x, p <= x -> x <= q -> HasDerivAt z (g x) x)
    (hg : forall x, p <= x -> x <= q -> 1-e <= M * |g x|) :
    (1-e)*|q-p| <= M * |z q-z p| := by
  have cont : ContinuousOn z (Set.Icc p q) := fun x h =>
    (hz x h.1 h.2).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope (f := z) (f' := g) hp cont
    (fun x h => hz x h.1.le h.2.le) with step
  cases step
  rename_i x pair
  have hx := pair.1
  have eq := pair.2
  have sec := (eq_div_iff (sub_pos.mpr hp).ne').mp eq
  rw [<- sec, abs_mul, <- mul_assoc]
  exact mul_le_mul_of_nonneg_right (hg x hx.1.le hx.2.le) (abs_nonneg _)

/-- A small chart residual controls physical separation on one connected branch. -/
theorem transfer
    (hz : forall x, min p q <= x -> x <= max p q -> HasDerivAt z (g x) x)
    (bound : forall x, min p q <= x -> x <= max p q -> |f x| <= M)
    (defect : forall x, min p q <= x -> x <= max p q -> |g x*f x-1| <= e) :
    (1-e)*|q-p| <= M * |z q-z p| := by
  have hg := fun x h k => localBound (bound x h k) (defect x h k)
  rcases lt_trichotomy p q with h | h | h
  . rw [min_eq_left h.le, max_eq_right h.le] at hz hg
    exact ordered h hz hg
  . subst q
    simp
  . rw [min_eq_right h.le, max_eq_left h.le] at hz hg
    rw [abs_sub_comm q p, abs_sub_comm (z q) (z p)]
    exact ordered h hz hg

/-- On the actual trajectory the speed defect accumulates at most linearly. -/
theorem drift (hst : s <= t)
    (solution : forall r, s <= r -> r <= t -> HasDerivAt y (f (y r)) r)
    (chart : forall r, s <= r -> r <= t -> HasDerivAt z (g (y r)) (y r))
    (speed : forall r, s <= r -> r <= t -> |g (y r)*f (y r)-1| <= e) :
    |z (y t) - (z (y s) + (t-s))| <= e*(t-s) := by
  rcases eq_or_lt_of_le hst with h | h
  . subst t
    simp
  let v (r : Real) := z (y r) - r
  let d (r : Real) := g (y r)*f (y r)-1
  have dv (r : Real) (l : s <= r) (u : r <= t) : HasDerivAt v (d r) r :=
    ((chart r l u).comp r (solution r l u)).sub (hasDerivAt_id' r)
  have cont : ContinuousOn v (Set.Icc s t) := fun r a =>
    (dv r a.1 a.2).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope (f := v) (f' := d) h cont
    (fun r a => dv r a.1.le a.2.le) with step
  cases step
  rename_i r pair
  have hr := pair.1
  have eq := pair.2
  have sec := (eq_div_iff (sub_pos.mpr h).ne').mp eq
  have sub : z (y t) - (z (y s) + (t-s)) = v t - v s := by unfold v; ring
  rw [sub, <- sec, abs_mul, abs_of_pos (sub_pos.mpr h)]
  exact mul_le_mul_of_nonneg_right (speed r hr.1.le hr.2.le) (sub_pos.mpr h).le



/-- Compare a candidate q with the true solution at t. The observed
residual includes the effect of encoding and decoding, in chart units.
The two defects need not have the same bound. -/
theorem endpoint {d r : Real} (hst : s <= t) (hM : 0 <= M) (he : e < 1)
    (solution : forall u, s <= u -> u <= t -> HasDerivAt y (f (y u)) u)
    (chart : forall u, s <= u -> u <= t -> HasDerivAt z (g (y u)) (y u))
    (speed : forall u, s <= u -> u <= t -> |g (y u)*f (y u)-1| <= d)
    (hz : forall x, min (y t) q <= x -> x <= max (y t) q -> HasDerivAt z (g x) x)
    (bound : forall x, min (y t) q <= x -> x <= max (y t) q -> |f x| <= M)
    (defect : forall x, min (y t) q <= x -> x <= max (y t) q -> |g x*f x-1| <= e)
    (residual : |z q - (z (y s) + (t-s))| <= r) :
    |q - y t| <= M * (r + d*(t-s)) / (1-e) := by
  have hp := sub_pos.mpr he
  apply le_of_mul_le_mul_left _ hp
  have cancel : (1-e) * (M * (r + d*(t-s)) / (1-e)) = M * (r + d*(t-s)) := by
    field_simp
  rw [cancel]
  apply (transfer hz bound defect).trans
  apply mul_le_mul_of_nonneg_left _ hM
  apply (abs_sub_le (z q) (z (y s) + (t-s)) (z (y t))).trans
  rw [abs_sub_comm _ (z (y t))]
  exact add_le_add residual (drift hst solution chart speed)

/-- Squaring is an exact chart for the positive reciprocal field below. -/
theorem squareChart (x : Real) (hx : 0 < x) :
    HasDerivAt (fun u : Real => u^2) (2*x) x /\ (2*x)*(1/(2*x)) = 1 := by
  constructor
  . simpa using hasDerivAt_pow 2 x
  . field_simp

/-- Yet the positive branch has no single finite absolute error multiplier.
The ratio of physical to chart distances at p and 2p is 1/(3p). -/
theorem noUniform (C : Real) (hc : 0 <= C) :
    exists x : Real, 0 < x /\ C * |(2*x)^2 - x^2| < |2*x-x| := by
  have pos : 0 < 3*C+1 := by linarith
  let x := 1/(3*C+1)
  have hx : 0 < x := one_div_pos.mpr pos
  have hxid : (3*C+1)*x = 1 := by
    unfold x
    exact mul_one_div_cancel (ne_of_gt pos)
  refine Exists.intro x (And.intro hx ?_)
  rw [abs_of_pos (show 0 < (2*x)^2-x^2 by nlinarith [sq_pos_of_pos hx]),
      abs_of_pos (show 0 < 2*x-x by linarith)]
  nlinarith [congrArg (fun r : Real => r*x) hxid, sq_pos_of_pos hx]

end Connections.Conditioning
