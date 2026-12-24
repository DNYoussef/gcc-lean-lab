import State
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace D07
open Set

-- Continuous at the endpoints suffices. No derivative there is needed.
structure Branch (f : Real -> Real) (b : Real) : Prop where
  forward : 1 <= b
  initial : f 1 = 1
  cont : ContinuousOn f (Icc 1 b)
  pos : forall x, Membership.mem (Icc 1 b) x -> 0 < f x
  ode : forall x, Membership.mem (Ioo 1 b) x -> HasDerivAt f (2 * f x ^ 2) x

theorem cutoff {f : Real -> Real} {b : Real} (h : Branch f b) : b < 3/2 := by
  by_contra! hb
  have stop : (3/2 : Real) <= b := hb
  have inside : Set.Icc (1 : Real) (3/2) <= Icc 1 b := Icc_subset_Icc le_rfl stop
  have cont : ContinuousOn (fun x => (f x) ^ (-1 : Real)) (Icc 1 (3/2)) := by
    simp only [Real.rpow_neg_one]
    have q : ContinuousOn (fun x => 1 / f x) (Icc 1 (3/2)) :=
      continuousOn_const.div (h.cont.mono inside) (fun x hx => (h.pos x (inside hx)).ne')
    simpa only [one_div] using q
  have d : forall x, Membership.mem (Ioo (1 : Real) (3/2)) x ->
      HasDerivAt (fun z => (f z) ^ (-1 : Real)) (-2) x := by
    intro x hx
    have op : Membership.mem (Ioo 1 b) x := And.intro hx.1 (lt_of_lt_of_le hx.2 stop)
    have p := h.pos x (inside (Ioo_subset_Icc_self hx))
    have ode : HasDerivAt f (2 * x ^ (0 : Real) * (f x) ^ (2 : Real)) x := by
      norm_num
      exact h.ode x op
    have derivative := (PowerGuide.powerState p (by norm_num) ode).1
    norm_num at derivative
    simpa only [Real.rpow_neg_one] using derivative
  have mv := exists_hasDerivAt_eq_slope _ (fun _ => -2) (by norm_num : (1 : Real) < 3/2) cont d
  apply mv.elim
  intro x hit
  have slope := hit.2
  have pos := inv_pos.mpr (h.pos (3/2) (And.intro (by norm_num) stop))
  norm_num [h.initial, Real.rpow_neg_one] at slope
  linarith

theorem invalid : Not (exists f, Branch f 2) := by
  intro h
  exact h.elim fun _ branch => (by norm_num : Not ((2 : Real) < 3/2)) (cutoff branch)

noncomputable def classicalSolution (x : Real) := 1 / (3 - 2*x)

theorem before {b : Real} (ha : 1 <= b) (hb : b < 3/2) : Branch classicalSolution b := by
  have positive : forall x, Membership.mem (Icc 1 b) x -> 0 < 3 - 2*x :=
    fun _ hx => by linarith [hx.2]
  constructor
  { exact ha }
  { norm_num [classicalSolution] }
  { exact continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      (fun x hx => (positive x hx).ne') }
  { exact fun x hx => one_div_pos.mpr (positive x hx) }
  { intro x hx
    have p := positive x (Ioo_subset_Icc_self hx)
    have d := ((hasDerivAt_const x (3 : Real)).sub ((hasDerivAt_id' x).const_mul 2)).inv p.ne'
    unfold classicalSolution
    simp only [one_div]
    convert d using 1
    simp only [Pi.sub_apply, inv_pow]
    ring }

theorem shorter : Branch classicalSolution (5/4) := before (by norm_num) (by norm_num)

#print axioms cutoff
#print axioms invalid
#print axioms before
#print axioms shorter
end D07
