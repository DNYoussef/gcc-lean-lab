import ScalarLaw
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option autoImplicit false

namespace Coefficient
noncomputable section
open Filter

-- A local solution through y(0). No existence assertion is needed here.
def Solves (f y : Real -> Real) : Prop :=
  Filter.Eventually (fun t => HasDerivAt y (f (y t)) t) (nhds 0)

def step (f : Real -> Real) (x h : Real) :=
  x + h * f (x + h * (f x / 2))

def third (u : Real -> Real) : Real := deriv (deriv (deriv u)) 0

-- Continuity of the second derivative suffices at the expansion point.
private theorem atZero {g : Real -> Real} (hc : ContinuousAt g 0) :
    HasDerivAt (fun t => t * g t) (g 0) 0 := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply (hc.mono_left nhdsWithin_le_nhds).congr'
  apply Filter.mem_of_superset self_mem_nhdsWithin
  intro t ht
  have nz : Ne t 0 := ht
  simp only [Set.mem_setOf_eq, zero_add, zero_mul, sub_zero, smul_eq_mul]
  field_simp

variable {I : Set Real} {f y : Real -> Real}
variable (op : IsOpen I) (hf : DifferentiableOn Real f I)
  (hd : DifferentiableOn Real (deriv f) I)
include op hf hd

theorem flow (hx : Membership.mem I (y 0)) (sol : Solves f y) :
    deriv y 0 = f (y 0) /\
    deriv (deriv y) 0 = deriv f (y 0) * f (y 0) /\
    third y = deriv (deriv f) (y 0) * (f (y 0))^2 +
      (deriv f (y 0))^2 * f (y 0) := by
  unfold Solves at sol
  have y0 := sol.self_of_nhds
  have first : Filter.EventuallyEq (nhds 0) (deriv y) (fun t => f (y t)) :=
    sol.mono (fun _ h => h.deriv)
  have second : Filter.EventuallyEq (nhds 0) (deriv (deriv y))
      (fun t => deriv f (y t) * f (y t)) := by
    apply first.deriv.trans
    apply (sol.and (y0.continuousAt (op.mem_nhds hx))).mono
    intro t ht
    exact ((hf.differentiableAt (op.mem_nhds ht.2)).hasDerivAt.comp t ht.1).deriv
  refine And.intro first.eq_of_nhds (And.intro second.eq_of_nhds ?_)
  have h1 := (hf.differentiableAt (op.mem_nhds hx)).hasDerivAt.comp 0 y0
  have h2 := (hd.differentiableAt (op.mem_nhds hx)).hasDerivAt.comp 0 y0
  unfold third
  rw [second.deriv_eq]
  exact ((h2.fun_mul h1).deriv).trans (by simp only [Function.comp_apply]; ring)

theorem midpoint {x : Real} (hx : Membership.mem I x)
    (hs : ContinuousAt (deriv (deriv f)) x) :
    deriv (step f x) 0 = f x /\
    deriv (deriv (step f x)) 0 = deriv f x * f x /\
    third (step f x) = 3 / 4 * deriv (deriv f) x * (f x)^2 := by
  let c := f x / 2
  let z := fun t : Real => x + t * c
  have dz (t : Real) : HasDerivAt z c t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const c).const_add x)
  have z0 : z 0 = x := by simp [z]
  have near : Filter.Eventually (fun t => Membership.mem I (z t)) (nhds 0) :=
    (dz 0).continuousAt (op.mem_nhds (show Membership.mem I (z 0) by rwa [z0]))
  have first : Filter.EventuallyEq (nhds 0) (deriv (step f x))
      (fun t => f (z t) + t * (deriv f (z t) * c)) := by
    apply near.mono
    intro t ht
    have a := (hf.differentiableAt (op.mem_nhds ht)).hasDerivAt.comp t (dz t)
    simpa only [Function.comp_apply, one_mul] using
      (((hasDerivAt_id' t).fun_mul a).const_add x).deriv
  have second : Filter.EventuallyEq (nhds 0) (deriv (deriv (step f x)))
      (fun t => deriv f (z t) * c +
        (deriv f (z t) * c + t * (deriv (deriv f) (z t) * c * c))) := by
    apply first.deriv.trans
    apply near.mono
    intro t ht
    have a := (hf.differentiableAt (op.mem_nhds ht)).hasDerivAt.comp t (dz t)
    have b := (hd.differentiableAt (op.mem_nhds ht)).hasDerivAt.comp t (dz t)
    simpa only [Function.comp_apply, one_mul] using
      (a.fun_add ((hasDerivAt_id' t).fun_mul (b.mul_const c))).deriv
  have b := ((hd.differentiableAt (op.mem_nhds near.self_of_nhds)).hasDerivAt.comp 0
    (dz 0)).mul_const c
  refine And.intro (first.eq_of_nhds.trans (by simp [z0]))
    (And.intro (second.eq_of_nhds.trans (by simp only [z0,c]; ring)) ?_)
  have hsz : ContinuousAt (deriv (deriv f)) (z 0) := by rwa [z0]
  have j := ((hsz.comp (dz 0).continuousAt).mul continuousAt_const :
    ContinuousAt (fun t => deriv (deriv f) (z t) * c) 0)
  have k := atZero (j.mul (continuousAt_const (y := c)))
  unfold third
  rw [second.deriv_eq]
  exact ((b.fun_add (b.fun_add k)).deriv).trans
    (by simp only [Pi.mul_apply, Function.comp_apply, z0, c]; ring)

-- The first two derivatives match. Divide the third derivative gap by 3!.
theorem localCoefficient (hx : Membership.mem I (y 0)) (sol : Solves f y)
    (hs : ContinuousAt (deriv (deriv f)) (y 0)) :
    step f (y 0) 0 = y 0 /\
    deriv (step f (y 0)) 0 = deriv y 0 /\
    deriv (deriv (step f (y 0))) 0 = deriv (deriv y) 0 /\
    (third y - third (step f (y 0))) / 6 = ScalarLaw.cubic f (y 0) := by
  have h := flow op hf hd hx sol
  have k := midpoint op hf hd hx hs
  refine And.intro (by simp [step]) (And.intro (k.1.trans h.1.symm)
    (And.intro (k.2.1.trans h.2.1.symm) ?_))
  rw [h.2.2, k.2.2]
  unfold ScalarLaw.cubic
  ring

end
end Coefficient
#print axioms Coefficient.flow
#print axioms Coefficient.midpoint
#print axioms Coefficient.localCoefficient
