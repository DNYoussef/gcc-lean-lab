import GrossmanKatz.Integral
import Connections.ExactChart

/-!
# Exact charts as generated calculi

A GK scale `sigma` re-encodes the real line onto a realm. A GK derivative with
classical input and `sigma` output is an ordinary derivative read in the coordinate
`sigma.symm`. Suppose `sigma.symm a = z (v a)`, where `z` is an exact chart for a field `f`
on a domain `D`. At each time when the real-valued function `v o y` solves `y' = f y` and
lies in `D`, the solution `y` has the constant GK derivative `sigma 1`; if this holds at
every real time, `y t = sigma (t + c)` is a uniform (generated-linear) function of time. This is a
statement about derivatives
in coordinates. It is not a statement about numerical accuracy.

What is proved, in plain words. The realm `A` is the type of values taken by the solution.
The scale `sigma` is a bijection from the reals onto `A`, and `v : A -> Real` supplies the real
value used in the differential equation. Suppose the inverse scale is the chart
`z` composed with `v`. At a specified time t, `hasD_of_isExactChart` requires
`v (y t)` to belong to D and the differential equation to hold in this
coordinate at t. It gives GK derivative `sigma 1` at that time.
When both conditions hold at every real time, `eq_uniform_of_isExactChart`
gives `y t = sigma (t + c)` for a single constant c.

Idea of the argument. A GK derivative with classical input and output scale `sigma` is
defined by differentiating `t -> sigma.symm (y t)` in ordinary real coordinates. When
`sigma.symm` is the chart `z` composed with `v`, that function is `z (v (y t))`, whose
derivative is one by the chain rule (`IsExactChart.hasDerivAt_comp`). The GK derivative is
the realm value whose decoded value is that one, namely `sigma 1`, because
`sigma.symm (sigma 1) = 1`. The
second statement is the library theorem that a constant GK derivative everywhere means a
uniform function (`GK.const_derivative_iff`).

Background on generated derivatives. Grossman and Katz present each calculus as the classical
calculus of a function seen through generating functions, with the derivative of the general
calculus given by transporting the classical one ([GrossmanKatz1972], Sect. 6.8, section
read). Our statements apply that transport principle to exact charts. We did not find the
combination "the inverse of a GK scale reads off an exact chart, and solutions in that scale
have constant GK derivative" stated in the sources consulted, and we read no published proof
of these two theorems.

References.

* [GrossmanKatz1972] Michael Grossman and Robert Katz, "Non-Newtonian Calculus",
  Lee Press, 1972, fourth printing July 1978, ISBN 0912938013.
  Section 6.8, pp. 44-45, transports the derivative of `beta^-1 f alpha`.
-/

noncomputable section

namespace Connections

variable {A : Type*} {f z : Real -> Real} {D : Real -> Prop}

/-- If the inverse of the GK scale `sigma`, read through the realm value `v`, is an
exact chart for `f`, then a solution of `y' = f y` has GK derivative `sigma 1`. Here `y`
takes values in the realm `A`, `v` reads off the real coordinate, and the solution equation
is `(v (y t))' = f (v (y t))` with `v (y t)` in the domain `D`. -/
theorem hasD_of_isExactChart (h : IsExactChart f z D) (sigma : GK.Scale A) (v : A -> Real)
    (hz : forall a, sigma.symm a = z (v a)) {y : Real -> A} {t : Real} (hD : D (v (y t)))
    (hy : HasDerivAt (fun s => v (y s)) (f (v (y t))) t) :
    GK.HasD GK.classical sigma y (sigma 1) t := by
  -- At time `t`, the chain rule gives derivative one for `s -> z (v (y s))`.
  have k := h.hasDerivAt_comp (y := fun s => v (y s)) hD hy
  -- Unfold the GK derivative: the target derivative is `sigma.symm (sigma 1) = 1`, and the
  -- function differentiated is `t -> sigma.symm (y t)`, which equals `z (v (y t))` by `hz`.
  rw [GK.HasD, Equiv.symm_apply_apply, GK.classical_symm, GK.coord_def]
  simpa only [GK.classical_apply, hz] using k

/-- A global solution that stays in the domain is a GK-uniform function:
`y t = sigma (t + c)` for one constant `c`. The hypotheses say the coordinate solves the
equation at every real time and stays in the domain. The previous theorem gives constant GK
derivative `sigma 1` at every time, and a function whose GK derivative is constant
everywhere is uniform. -/
theorem eq_uniform_of_isExactChart (h : IsExactChart f z D) (sigma : GK.Scale A)
    (v : A -> Real) (hz : forall a, sigma.symm a = z (v a)) {y : Real -> A}
    (hD : forall t, D (v (y t)))
    (hy : forall t, HasDerivAt (fun s => v (y s)) (f (v (y t))) t) :
    exists c : Real, y = GK.uniform GK.classical sigma 1 c :=
  (GK.const_derivative_iff GK.classical sigma y 1).mp
    (fun t => hasD_of_isExactChart h sigma v hz (hD t) (hy t))

end Connections
