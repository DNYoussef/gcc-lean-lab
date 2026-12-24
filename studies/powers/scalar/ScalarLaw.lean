import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ScalarLaw
noncomputable section

-- Exact minus explicit midpoint, coefficient of the unscaled cubic term.
def cubic (f : Real -> Real) (x : Real) :=
  f x * (f x * deriv (deriv f) x + 4 * (deriv f x)^2) / 24

def fifth (f : Real -> Real) (x : Real) := (f x)^5

variable {f : Real -> Real} {I : Set Real} {x : Real}
variable (op : IsOpen I) (hf : DifferentiableOn Real f I)
  (hd : DifferentiableOn Real (deriv f) I)
include op hf hd

theorem fifth_hasSecond (hx : Membership.mem I x) :
    HasDerivAt (deriv (fifth f)) (120 * (f x)^2 * cubic f x) x := by
  have near : Filter.EventuallyEq (nhds x) (deriv (fifth f))
      (fun y => 5 * (f y)^4 * deriv f y) := by
    apply Filter.eventually_of_mem (op.mem_nhds hx)
    intro y hy
    simpa [fifth] using ((hf.differentiableAt (op.mem_nhds hy)).hasDerivAt.fun_pow 5).deriv
  have a := (hf.differentiableAt (op.mem_nhds hx)).hasDerivAt
  have b := (hd.differentiableAt (op.mem_nhds hx)).hasDerivAt
  apply HasDerivAt.congr_of_eventuallyEq _ near
  convert (((a.fun_pow 4).const_mul 5).fun_mul b) using 1
  unfold cubic
  norm_num
  ring

theorem fifth_second (hx : Membership.mem I x) :
    deriv (deriv (fifth f)) x = 120 * (f x)^2 * cubic f x :=
  (fifth_hasSecond op hf hd hx).deriv

theorem zero_iff_affine (conn : IsPreconnected I) :
    Set.EqOn (cubic f) 0 I <->
      Exists fun a : Real => Exists fun b : Real =>
        Set.EqOn (fifth f) (fun x => a*x+b) I := by
  constructor
  next =>
    intro h
    have d : DifferentiableOn Real (deriv (fifth f)) I :=
      fun _ hx => (fifth_hasSecond op hf hd hx).differentiableAt.differentiableWithinAt
    have z : Set.EqOn (deriv (deriv (fifth f))) 0 I := by
      intro y hy
      rw [fifth_second op hf hd hy, h hy, Pi.zero_apply, mul_zero]
    have exa := op.exists_is_const_of_deriv_eq_zero conn d z
    let a := exa.choose
    have ha := exa.choose_spec
    have lin (y : Real) (hy : Membership.mem I y) :
        HasDerivAt (fun x => fifth f x - a*x) 0 y := by
      have dy : DifferentiableAt Real (fifth f) y :=
        (hf.differentiableAt (op.mem_nhds hy)).pow 5
      simpa only [ha y hy, mul_one, a, sub_self] using
        dy.hasDerivAt.fun_sub ((hasDerivAt_id' y).const_mul a)
    have exb := op.exists_is_const_of_deriv_eq_zero conn
      (f := fun x => fifth f x - a*x)
      (fun y hy => (lin y hy).differentiableAt.differentiableWithinAt)
      (fun {y} hy => (lin y hy).deriv)
    let b := exb.choose
    have hb := exb.choose_spec
    refine Exists.intro a (Exists.intro b ?_)
    intro y hy
    change fifth f y = a*y+b
    unfold b
    rw [<- hb y hy]
    ring
  next =>
    intro hh y hy
    let a := hh.choose
    have intercept := hh.choose_spec
    let b := intercept.choose
    have e := intercept.choose_spec
    by_cases zero : f y = 0
    next => simp [cubic, zero]
    have loc : Filter.EventuallyEq (nhds y) (deriv (fifth f)) (fun _ => a) := by
      apply Filter.eventually_of_mem (op.mem_nhds hy)
      intro t ht
      have ne : Filter.EventuallyEq (nhds t) (fifth f) (fun x => a*x+b) :=
        Filter.eventually_of_mem (op.mem_nhds ht) (fun _ hu => e hu)
      rw [ne.deriv_eq]
      simpa using (((hasDerivAt_id' t).const_mul a).add_const b).deriv
    have z := loc.deriv_eq.trans (hasDerivAt_const y a).deriv
    rw [fifth_second op hf hd hy] at z
    exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 zero))

end
end ScalarLaw

#print axioms ScalarLaw.fifth_hasSecond
#print axioms ScalarLaw.fifth_second
#print axioms ScalarLaw.zero_iff_affine
