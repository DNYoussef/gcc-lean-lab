import ScalarLaw
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace ScalarConsequences
open ScalarLaw
noncomputable section

def quartic (f : Real -> Real) (x : Real) :=
  (f x)^3 * deriv (deriv (deriv f)) x / 48 +
  (f x)^2 * deriv f x * deriv (deriv f) x / 6 +
  f x * (deriv f x)^3 / 24

variable {I : Set Real} {f : Real -> Real} {a b x : Real}
variable (op : IsOpen I) (hf : DifferentiableOn Real f I)
  (aff : Set.EqOn (fifth f) (fun y => a*y+b) I)
include op hf aff

theorem slope (hx : Membership.mem I x) : 5*(f x)^4*deriv f x = a := by
  have near : Filter.EventuallyEq (nhds x) (fifth f) (fun y => a*y+b) :=
    Filter.eventually_of_mem (op.mem_nhds hx) (fun _ hu => aff hu)
  have d := ((hf.differentiableAt (op.mem_nhds hx)).hasDerivAt.fun_pow 5)
  simpa [fifth] using d.unique ((((hasDerivAt_id' x).const_mul a).add_const b).congr_of_eventuallyEq near)

theorem interior_zero (hx : Membership.mem I x) (z : f x = 0) :
    Set.EqOn f 0 I := by
  have ha : a = 0 := by simpa [z] using (slope op hf aff hx).symm
  have hb : b = 0 := by simpa [fifth, z, ha] using (aff hx).symm
  intro y hy
  have e : (f y)^5 = 0 := by simpa [fifth, ha, hb] using aff hy
  exact eq_zero_of_pow_eq_zero e

variable (conn : IsPreconnected I) (hd : DifferentiableOn Real (deriv f) I)
include conn hd

theorem quartic_eq (hx : Membership.mem I x)
    (h3 : DifferentiableAt Real (deriv (deriv f)) x) :
    quartic f x = f x * (deriv f x)^3 / 8 := by
  by_cases zero : f x = 0
  next => simp [quartic, zero]
  have zeros := (zero_iff_affine op hf hd conn).mpr (Exists.intro a (Exists.intro b aff))
  let g := fun y => f y * deriv (deriv f) y + 4*(deriv f y)^2
  have balance (y : Real) (hy : Membership.mem I y) : g y = 0 := by
    have yn : Ne (f y) 0 := fun e => zero (interior_zero op hf aff hy e hx)
    have v : f y * g y / 24 = 0 := zeros hy
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp v).resolve_right (by norm_num))).resolve_left yn
  have near : Filter.EventuallyEq (nhds x) g (fun _ => 0) :=
    Filter.eventually_of_mem (op.mem_nhds hx) balance
  have df := (hf.differentiableAt (op.mem_nhds hx)).hasDerivAt
  have dd := (hd.differentiableAt (op.mem_nhds hx)).hasDerivAt
  have e := ((df.fun_mul h3.hasDerivAt).fun_add ((dd.fun_pow 2).const_mul 4)).unique
    ((hasDerivAt_const x (0:Real)).congr_of_eventuallyEq near)
  norm_num at e
  have c := balance x hx
  unfold g at c
  unfold quartic
  linear_combination (f x)^2/48 * e - f x * deriv f x/48 * c

theorem quartic_sign (hx : Membership.mem I x)
    (h3 : DifferentiableAt Real (deriv (deriv f)) x) (ha : Ne a 0) :
    0 < quartic f x * (f x * a) := by
  have s := slope op hf aff hx
  have nz : Ne (f x) 0 := by
    intro v
    exact ha (by simpa [v] using s.symm)
  have dn : Ne (deriv f x) 0 := by
    intro v
    exact ha (by simpa [v] using s.symm)
  rw [quartic_eq op hf aff conn hd hx h3, <- s]
  rw [show f x*(deriv f x)^3/8*(f x*(5*f x^4*deriv f x)) =
    5/8*(f x)^6*(deriv f x)^4 by ring]
  positivity

end
end ScalarConsequences

#print axioms ScalarConsequences.slope
#print axioms ScalarConsequences.interior_zero
#print axioms ScalarConsequences.quartic_eq
#print axioms ScalarConsequences.quartic_sign
