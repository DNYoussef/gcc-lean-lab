import GrossmanKatz.Integral
import GrossmanKatz.Weighted
import GrossmanKatz.Meta

/-! # Further tools for using the calculi together
These are corollaries for applications. They expose the hypotheses of
Mathlib's real integration theorems through the generated operators.

## What this file proves

Four tools for working with generated derivatives and integrals. (1) `by_parts`: for `f`, `g` with
generated derivatives `f'`, `g'` at every point of the closed interval, endpoints included, and
`f'`, `g'` integrable there, the generated integral of `f g'` equals `f b g b - f a g a - (integral
of f' g)`, all operations taken in the output arithmetic. (2) `substitution`: for `f` with a
generated derivative `f'` continuous on the interval and `v` continuous in coordinates on the image
of `f`, the integral of `v(f x) * f'(x)` from `a` to `b` equals the integral of `v` from `f a` to `f
b`, in that order, where the Jacobian factor `f' x` is first converted to the arithmetic of the
integrand (`convert`). (3) Initial value problems: for a continuous prescribed derivative `g`, the
function `solution` (the starting value plus the generated integral of `g`) has derivative `g`
(`solution_hasD`) and takes the given value at the start (`solution_initial`), and it is the only
function with these two properties (`solution_unique`). (4) A continuous field is determined by its
integrals from a fixed point (`ext_of_integrals_eq`). The unit weight recovers the
unweighted extent and derivative (`Weighted.mass_unit`, `Weighted.hasD_unit`).
For two densities the derivative formula is the one-weight formula with weight u/v.
The two-density predicate also requires local smoothness (`Meta.D_ratioWeight`,
`Meta.hasD_ratioWeight`).

## Idea of the argument

For integration by parts and substitution, the real theorem is applied to the coordinate functions
and both sides are encoded with the output scale. The identity `HasDOn.real` converts a generated
derivative at every point of the interval into an ordinary derivative of the coordinate function.
Integration by parts and the change of variables formula are Mathlib's
`intervalIntegral.integral_mul_deriv_eq_deriv_mul` and `intervalIntegral.integral_comp_mul_deriv'`,
and `simp` unfolds the generated operations to the real ones. For the initial value problem, the
first fundamental theorem gives the derivative of the integral function, a constant contributes
zero, and uniqueness is the second fundamental theorem (`reconstruct`): a function with derivative
`g` is its starting value plus the integral of `g`.

## How the route compares with the published one

Statements. The real integration by parts formula (for continuously differentiable `u`, `v`, proved
from the product rule and the fundamental theorem; the page has a separate section on less smooth
functions) is [WikiIntegrationByParts2026] (section Theorem; section Validity for less smooth
functions); the Lean theorem assumes derivatives on the closed interval and integrability of `f'`,
`g'`; the substitution rule for definite integrals (inner function with continuous derivative,
continuous outer function, proved from the chain rule and the fundamental theorem) is
[WikiSubstitution2026] (sections Statement for definite integrals and Proof); the fundamental
theorems are [WikiFTC2026] (reused from earlier files). Their generated versions are obtained here
by applying the real theorems to coordinate functions. The book [GrossmanKatz1972] defines the
general coordinate construction in Sections 6.1 and 6.8, pp. 38 and 44-45.
The Basic Problem on p. 43 recovers a function value from a starting value and
the derivative. Section 6.7, p. 44, states the two fundamental theorems. The
authors omit proofs (preface, p. vi). We did not compare published proofs
of `by_parts`, `substitution` or `solution_unique` in these coordinates. The integration by
parts page uses the product rule and the fundamental theorem; the substitution page uses an
antiderivative, the chain rule and the fundamental theorem; here Lean applies
the corresponding real theorems to coordinate functions, and the initial value proof uses the first
fundamental theorem for existence and the second for uniqueness.

## References

* [GrossmanKatz1972] M. Grossman and R. Katz, "Non-Newtonian Calculus", Lee Press, 1972
  (fourth printing, July 1978), ISBN 0912938013.
* [WikiIntegrationByParts2026] Wikipedia, "Integration by parts", product of two functions.
  https://en.wikipedia.org/wiki/Special:PermanentLink/1370001209#Product_of_two_functions
* [WikiSubstitution2026] Wikipedia, "Integration by substitution", definite integrals and proof.
  https://en.wikipedia.org/wiki/Special:PermanentLink/1385091377
* [WikiFTC2026] Wikipedia, "Fundamental theorem of calculus", first and second parts.
  https://en.wikipedia.org/wiki/Special:PermanentLink/1390899126
-/
noncomputable section
open Set MeasureTheory
namespace GK
variable {A B C : Type*} {α : Scale A} {β : Scale B} {γ : Scale C}
  {a b : A} {f g f' g' : A → B}

/-- A generated derivative at every point between `a` and `b` gives an ordinary derivative of the
coordinate function at every coordinate between them, equal to the coordinate of the
derivative function. This is the bridge to Mathlib's real integration theorems. -/
theorem HasDOn.real (h : HasDOn α β f g a b) (t : ℝ)
    (ht : t ∈ uIcc (α.symm a) (α.symm b)) :
    HasDerivAt (coord α β f) (coord α β g t) t := by
  simpa only [HasD, Equiv.symm_apply_apply] using h t ht

/-- The generated integration by parts formula. Hypotheses: `f` and `g` have generated
derivatives `f'`, `g'` at every point of the closed interval between `a` and `b`, endpoints
included (two-sided derivatives of the coordinate functions), and `f'`, `g'` are integrable
there.
Conclusion: the integral of `f * g'` is `(f b * g b) - (f a * g a)` minus the integral of
`f' * g`, with `*` and `-` the generated product and difference of the output arithmetic. In
coordinates this is the real formula `integral f g' = [f g] - integral f' g`; the output scale
is applied to both sides. -/
theorem by_parts (hf : HasDOn α β f f' a b) (hg : HasDOn α β g g' a b)
    (hi : IntegrableOnScale α β f' a b) (hj : IntegrableOnScale α β g' a b) :
    integral α β (fun x => mul β (f x) (g' x)) a b =
    sub β (sub β (mul β (f b) (g b)) (mul β (f a) (g a)))
      (integral α β (fun x => mul β (f' x) (g x)) a b) := by
  -- the real integration by parts formula for the coordinate functions, whose derivatives are
  -- the coordinates of `f'`, `g'` (`HasDOn.real`)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf.real hg.real hi hj
  -- apply the output scale to both sides and unfold the generated operations
  simpa [coord, integral, sub, mul] using congrArg β h

/-- The Jacobian factor changes arithmetic before multiplying the integrand. Hypotheses: `f` has
generated derivative `f'` at every point of the closed interval between `a` and `b`, endpoints
included, `f'` is continuous there in coordinates, and `v`
is continuous in coordinates on the image of the interval under `f`. Conclusion: the integral
from `a` to `b` of `v (f x) * (f' x)`, where `f' x` is first converted from the arithmetic of
`beta` to that of `gamma` (same coordinate), equals the integral of `v` from `f a` to `f b`. In coordinates
this is `integral (v o f) f' = integral from f a to f b of v`, the real substitution rule. -/
theorem substitution (hf : HasDOn α β f f' a b) (hc : ContOn α β f' a b)
    {v : B → C} (hv : ContinuousOn (coord β γ v)
      (coord α β f '' uIcc (α.symm a) (α.symm b))) :
    integral α γ (fun x => mul γ (v (f x)) (convert β γ (f' x))) a b =
      integral β γ v (f a) (f b) := by
  -- real substitution for the coordinate function of `f`, whose derivative is continuous,
  -- and the coordinate function of `v`, continuous on the image interval
  have h := intervalIntegral.integral_comp_mul_deriv' hf.real hc hv
  -- apply the scale `gamma` to both sides and unfold the generated operations
  simpa [coord, Function.comp_def, integral, mul, convert] using congrArg γ h

/-- Integrate a continuous prescribed derivative, starting at (a,y). The value at `x` is the
generated sum of the start value `y` and the generated integral of `g` from `a` to `x`. -/
def solution (α : Scale A) (β : Scale B) (g : A → B) (a : A) (y : B) (x : A) :=
  add β y (integral α β g a x)

/-- The solution takes the prescribed value at the start: the integral over an empty interval
is the zero of the arithmetic, which adds nothing. -/
@[simp] theorem solution_initial (α : Scale A) (β : Scale B) (g : A → B) (a : A) (y : B) :
    solution α β g a y a = y := by simp [solution, add]

/-- If `g` is continuous in coordinates, the solution has generated derivative `g x` at every
point `x`. The constant `y` has derivative zero, the integral has derivative `g x` by the
first fundamental theorem (`firstFTC`), and derivatives add. -/
theorem solution_hasD (h : Continuous (coord α β g)) (a : A) (y : B) (x : A) :
    HasD α β (solution α β g a y) (g x) x := by
  -- sum rule: the constant start value contributes the zero derivative of its arithmetic
  have he := (hasD_const α β y x).add (firstFTC h a x)
  have hd : add β (β 0) (g x) = g x := by simp [add]
  rw [hd] at he
  exact he

/-- Existence and uniqueness: if `g` is continuous in coordinates, there is exactly one function `u`
with `u a = y` and generated derivative `g x` at every `x` (`HasD` certifies existence; the total
`D` returns the generated zero `beta 0` when the derivative does not exist). The solution is
`solution`, and any other such function agrees with it. Uniqueness is the second fundamental theorem
(`reconstruct`): such a `u` equals its start value plus the integral of its derivative. -/
theorem solution_unique (h : Continuous (coord α β g)) (a : A) (y : B) :
    ∃! u : A → B, u a = y ∧ ∀ x, HasD α β u (g x) x := by
  refine ⟨solution α β g a y, ⟨solution_initial _ _ _ _ _, solution_hasD h a y⟩, ?_⟩
  -- for any competing solution `u`, evaluate at an arbitrary point `b` and rewrite `u b` as
  -- the start value plus the integral of its derivative (`reconstruct`)
  rintro u ⟨hu, hdu⟩
  funext b
  have hd : HasDOn α β u g a b := fun t _ => hdu (α t)
  rw [solution, ← hu]
  exact reconstruct hd (h.intervalIntegrable _ _)

/-- Every derivative field, not only a constant one, is uniquely
determined by its generated integrals on all intervals if continuous. Hypotheses: `f` and `g`
continuous in coordinates, and `integral f a x = integral g a x` for all `x` (one fixed starting
point `a`). Differentiating
both integrals at `x` by the first fundamental theorem returns `f x` and `g x`, and a
generated derivative is unique. -/
theorem ext_of_integrals_eq (hf : Continuous (coord α β f)) (hg : Continuous (coord α β g))
    (a : A) (he : ∀ x, integral α β f a x = integral α β g a x) : f = g := by
  funext x
  -- the integral of `f` from `a` has derivative `f x` at `x`; replacing it by the integral of
  -- `g` (same function by hypothesis) gives derivative `g x` too, so the two agree
  have hh := firstFTC hf a x
  rw [show integral α β f a = integral α β g a from funext he] at hh
  exact hh.unique (firstFTC hg a x)

namespace Weighted
/-- With the unit weight the weighted mass from `a` to `b` is the extent: the output encoding of
the final input coordinate minus the initial input coordinate (a signed quantity). -/
@[simp] theorem mass_unit (α : Scale A) (β : Scale B) (a b : A) :
    mass α β Weight.unit a b = extent α β a b := by
  simp [mass, Weight.unit, Weight.mass, smul_eq_mul, extent]

/-- With the unit weight the weighted derivative is the generated derivative. -/
@[simp] theorem hasD_unit (α : Scale A) (β : Scale B) (f : A → B) (d : B) (x : A) :
    HasD α β Weight.unit f d x ↔ GK.HasD α β f d x := by
  simp [HasD, Weight.HasD, Weight.unit, GK.HasD]

end Weighted

namespace Meta
/-- In meta-calculus, v acts on the derivative while u still determines
the integral. This identity only identifies the differential operator. The weight `u / v`: the
quotient of two positive continuous weights is positive and continuous, hence a weight. -/
def ratioWeight (u v : Weight) : Weight where
  w x := u x / v x
  cont := continuous_ratio u v
  pos x := div_pos (u.pos x) (v.pos x)

/-- The meta-derivative formula `v f' / u` equals the one-weight derivative formula `f' / w` for
the ratio weight `w = u / v`: dividing by `u / v` is multiplying by `v / u`. -/
theorem D_ratioWeight (u v : Weight) (f : ℝ → ℝ) (x : ℝ) :
    D u v f x = (ratioWeight u v).D f x := by
  simp [D, Weight.D, ratioWeight, div_div_eq_mul_div, mul_comm]

/-- The meta-derivative with weights `u`, `v` exists and equals `d` exactly when `f` is smooth at
`x` (continuously differentiable on an open neighbourhood) and the one-weight derivative for `u / v`
exists at x with value d. Smoothness supplies an ordinary
derivative at `x`; the one-weight derivative for `w = u/v` equals `d` iff `f'(x) = w(x) d`, and
since `w(x) > 0` that is `v(x) f'(x) / u(x) = d`, the value condition (`D_ratioWeight`). -/
theorem hasD_ratioWeight (u v : Weight) (f : ℝ → ℝ) (x d : ℝ) :
    HasD u v f d x ↔ SmoothAt f x ∧ (ratioWeight u v).HasD f d x := by
  rw [hasD_iff, D_ratioWeight]
  constructor
  · rintro ⟨hs, hd⟩
    rw [← hd]
    exact ⟨hs, (ratioWeight u v).hasD_D hs.diff⟩
  · rintro ⟨hs, hd⟩; exact ⟨hs, hd.value⟩
end Meta
end GK
