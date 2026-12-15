import GrossmanKatz.Integral
import Connections.ExactChart

/-!
# Exact charts as generated calculi

A GK scale `sigma` re-encodes the real line onto a realm. A GK derivative with
classical input and `sigma` output is an ordinary derivative read in the coordinate
`sigma.symm`. When `sigma.symm` is an exact chart for a field `f`, every solution of
`y' = f y` has the constant GK derivative `sigma 1`, and a global solution is a
uniform (generated-linear) function of time. This is a statement about derivatives
in coordinates. It is not a statement about numerical accuracy.
-/

noncomputable section

namespace Connections

variable {A : Type*} {f z : Real -> Real} {D : Real -> Prop}

/-- If the inverse of the GK scale `sigma`, read through the realm value `v`, is an
exact chart for `f`, then a solution of `y' = f y` has GK derivative `sigma 1`. -/
theorem hasD_of_isExactChart (h : IsExactChart f z D) (sigma : GK.Scale A) (v : A -> Real)
    (hz : forall a, sigma.symm a = z (v a)) {y : Real -> A} {t : Real} (hD : D (v (y t)))
    (hy : HasDerivAt (fun s => v (y s)) (f (v (y t))) t) :
    GK.HasD GK.classical sigma y (sigma 1) t := by
  have k := h.hasDerivAt_comp (y := fun s => v (y s)) hD hy
  rw [GK.HasD, Equiv.symm_apply_apply, GK.classical_symm, GK.coord_def]
  simpa only [GK.classical_apply, hz] using k

/-- A global solution that stays in the domain is a GK-uniform function:
`y t = sigma (t + c)` for one constant `c`. -/
theorem eq_uniform_of_isExactChart (h : IsExactChart f z D) (sigma : GK.Scale A)
    (v : A -> Real) (hz : forall a, sigma.symm a = z (v a)) {y : Real -> A}
    (hD : forall t, D (v (y t)))
    (hy : forall t, HasDerivAt (fun s => v (y s)) (f (v (y t))) t) :
    exists c : Real, y = GK.uniform GK.classical sigma 1 c :=
  (GK.const_derivative_iff GK.classical sigma y 1).mp
    (fun t => hasD_of_isExactChart h sigma v hz (hD t) (hy t))

end Connections
