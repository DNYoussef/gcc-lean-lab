import GKRelatives.Volterra
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Removing a time-dependent linear term

Let A(t) be bounded linear maps on a complete real normed space, continuous in t on [a, b],
and let P(t) be the product integral of A from a, so P(a) = 1, P' = A P, and each P(t) is
invertible (both facts are proved in GKRelatives.Volterra). If y = P z, the product rule
gives y' = A P z + P z'; the first term is the whole linear part, so y' = A y + r(t, y)
holds exactly when z' = P^-1 r(t, P z). The order of products is kept throughout: we never
assume that the A(t) commute.
Assumed: A continuous on [a, b]; the time t lies strictly between a and b. No assumption on r.
Not proved: existence or uniqueness for the nonlinear equation, one-sided derivatives at
a or b, numerical error bounds.
This is variation of constants (standard; no source cited here).
-/

noncomputable section
namespace Connections.Knobs
open Set GK.Volterra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [CompleteSpace E]

/-- Let P be the product integral of A from a and z = P^-1 y. At each time strictly
between a and b, y solves y' = A y + r(t, y) exactly when z solves z' = P^-1 r(t, P z).
The operators A(t) need not commute. -/
theorem linear_part {A : Real -> ContinuousLinearMap (RingHom.id Real) E E}
    {a b t : Real} (hA : ContinuousOn A (Icc a b)) (ht : Membership.mem (Ioo a b) t)
    (r : Real -> E -> E) (y : Real -> E) :
    let P := productIntegral A a
    let z := fun s => Ring.inverse (P s) (y s)
    Iff (HasDerivAt y (A t (y t) + r t (y t)) t)
      (HasDerivAt z (Ring.inverse (P t) (r t (P t (z t)))) t) := by
  intro P z
  have dp : HasDerivAt P (A t * P t) t := (solves (ht.1.trans ht.2).le hA).deriv t ht
  have unit (s : Real) (hs : Membership.mem (Icc a b) s) : IsUnit (P s) :=
    isUnit_productIntegral hs.1 (hA.mono (Icc_subset_Icc_right hs.2))
  have u := unit t (Ioo_subset_Icc_self ht)
  -- Cancellation holds all around t, so it also identifies derivatives.
  have cancel (s : Real) (hs : Membership.mem (Icc a b) s) (x : E) :
      P s (Ring.inverse (P s) x) = x := by
    change (P s * Ring.inverse (P s)) x = x
    rw [Ring.mul_inverse_cancel _ (unit s hs)]
    rfl
  have eq : Filter.EventuallyEq (nhds t) y (fun s => P s (z s)) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using (cancel s hs (y s)).symm
  have reconstruct : P t (z t) = y t := eq.eq_of_nhds.symm
  rw [reconstruct]
  constructor
  . intro hy
    -- Inversion is differentiable at units. Find z' by differentiating P z = y.
    have dinv : DifferentiableAt Real Ring.inverse (P t) := differentiableAt_inverse u
    have di := dinv.comp t dp.differentiableAt
    have dz : DifferentiableAt Real z t := di.clm_apply hy.differentiableAt
    have h := ((dp.clm_apply dz.hasDerivAt).congr_of_eventuallyEq eq).unique hy
    change A t (P t (z t)) + P t (deriv z t) = _ at h
    rw [reconstruct] at h
    have e := add_left_cancel h
    rw [<- e]
    change HasDerivAt z ((Ring.inverse (P t) * P t) (deriv z t)) t
    rw [Ring.inverse_mul_cancel _ u]
    exact dz.hasDerivAt
  . intro hz
    -- Multiply back on the left, keeping A to the left of P.
    have h := (dp.clm_apply hz).congr_of_eventuallyEq eq
    change HasDerivAt y (A t (P t (z t)) + P t (Ring.inverse (P t) (r t (y t)))) t at h
    rwa [reconstruct, cancel t (Ioo_subset_Icc_self ht)] at h

end Connections.Knobs
