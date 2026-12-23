import GrossmanKatz.Differential

/-!
# Generated arithmetics as real Banach spaces

Non-Newtonian Calculus §10.6. The norm of an encoded point is the absolute
value of its coordinate, and real scalar multiplication is multiplication
by the encoded scalar. This is the intrinsic topology of the generated
arithmetic, even when its generator is discontinuous in the usual topology.

## What this file proves

* `Number alpha` is a real normed space with `||x|| = |alpha.symm x.val|`, and it is complete
  (`CompleteSpace`), so it is a real Banach space. `isometry` and `coordinates` identify it with
  the reals, as a linear isometric equivalence and as a continuous linear equivalence.
* `smul_val`: scalar multiplication by a real `r` is generated multiplication by the encoded
  scalar `alpha r`.
* `hasD_iff_hasFDerivAt` identifies `HasD` with value d with the assertion that `onNumbers`
  has Frechet derivative `differential d`. The operator norm is `|beta.symm d|`.
  `D_eq_fderiv_one` evaluates the total Frechet derivative at the generated unit to recover D.
* `integral_eq_bochner` and `average_eq_bochner` assume coordinate interval integrability.
  The generated integral is the value of a Bochner interval integral in `Number beta`.
  The average scales this integral by the inverse signed length in input coordinates.

## Idea of the argument

Everything is transport along the bijection `decode`. The norm, module structure and norm
topology of `Number alpha` are pulled back from the reals along the bijection (Mathlib's
`NormedAddCommGroup.induced`, `NormedSpace.induced`), so the decoding map is an isometry by
construction and completeness is inherited from the reals. The derivative statements then follow
by composing the coordinate function with these continuous linear equivalences (Mathlib's
`comp_hasFDerivAt_iff'` and relatives), and the integral statements from the fact that a
continuous linear map commutes with the interval integral.

## How the route compares with the literature

Statements. For the complex case, [Degirmen2021] (Section 1, as read) defines the generated
complex field by pairs and gives the norm `beta(sqrt(a^2 + b^2))` with values in the output
arithmetic. That is the same recipe as here on the complex plane (see `ComplexPlane`), but we did
not find the real Banach-space statement for a single generated arithmetic stated in the sources
consulted, and we did not open Sect. 10.6 of [GrossmanKatz1972]. A continuous linear map
commutes with the Bochner integral: section "Properties", subsection on linear operators, of
[WikiBochner2026]. The chain rule for Frechet derivatives is in the section "Properties" of
[WikiFrechet2026]; we use it only through Mathlib's equivalence lemmas.

Route. We read no published proof of the Banach structure. The route is Mathlib transport
rather than a hand proof: pull the norm back, show the decoding is an isometry, and read off
completeness. [WikiBochner2026] states the integral commutation for a continuous linear operator between
Banach spaces; we use the same fact, in Mathlib's form for continuous linear maps.

Scope. Decoding induces the topology of `Number alpha`. Agreement with a given topology
on A depends on the generator. The derivative equivalences use only bijectivity of the generators.

## References

* [GrossmanKatz1972] M. Grossman and R. Katz, "Non-Newtonian Calculus", Lee Press, Pigeon Cove,
  Massachusetts, 1972 (original publication year), isbn:0912938013 (the authors' web site was
  read; the book was not opened for this file).
* [Degirmen2021] N. Degirmen, "Non-Newtonian Approach to C*-Algebras", arXiv, 2021,
  arXiv:2107.07010 (Section 1, definitions of the complex field and its norm, read in the HTML
  version).
* [WikiFrechet2026] Wikipedia contributors, "Frechet derivative", Wikipedia, 2026 (section
  "Properties", chain rule, read).
* [WikiBochner2026] Wikipedia contributors, "Bochner integral", Wikipedia, 2026 (section
  "Properties", linear operators, read).
-/

noncomputable section
namespace GK
variable {A B : Type*}

namespace Number
variable (α : Scale A)

-- The norm of a point is the absolute value of its decoded coordinate: the norm of the reals,
-- pulled back along the ring isomorphism `ringIso`, which is injective.
instance : NormedAddCommGroup (Number α) :=
  NormedAddCommGroup.induced _ ℝ (ringIso α) (ringIso α).injective

-- The real scalars act through the decoding bijection: `r * x` is computed on coordinates.
instance : Module ℝ (Number α) := (decode α).module ℝ

-- The pulled-back norm is compatible with the scalar action, because the decoding is linear.
instance : NormedSpace ℝ (Number α) :=
  NormedSpace.induced ℝ _ ℝ ((decode α).linearEquiv ℝ)

/-- The decoding is a linear isometric equivalence between `Number alpha` and the reals: the
norm was defined to make this true, so `norm_map'` holds by `rfl`. -/
def isometry : Number α ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (decode α).linearEquiv ℝ
  norm_map' _ := rfl

-- An isometric image of the complete space of reals is complete.
instance : CompleteSpace (Number α) := (isometry α).toIsometryEquiv.completeSpace

/-- The decoding as a continuous linear equivalence between `Number alpha` and the reals. -/
def coordinates : Number α ≃L[ℝ] ℝ := (isometry α).toContinuousLinearEquiv

/-- `coordinates` sends a number to the coordinate `alpha.symm x.val`. -/
@[simp] theorem coordinates_apply (x : Number α) : coordinates α x = α.symm x.val := rfl

/-- The inverse of `coordinates` encodes a real `t` as the number `alpha t`. -/
@[simp] theorem coordinates_symm_apply (t : ℝ) :
    (coordinates α).symm t = ⟨α t⟩ := rfl

/-- The norm of a number is the absolute value of its coordinate. -/
theorem norm_eq (x : Number α) : ‖x‖ = |α.symm x.val| := Real.norm_eq_abs _

/-- A real scalar `r` acts as generated multiplication by `alpha r`: the coordinate of `r * x` is
`r` times the coordinate of `x`. -/
theorem smul_val (r : ℝ) (x : Number α) :
    (r • x).val = mul α (α r) x.val := by
  -- Unfold the scalar action: it multiplies the coordinate by `r` and encodes. The generated
  -- product with `alpha r` does the same, since the coordinate of `alpha r` is `r`.
  change α (r * α.symm x.val) = _
  simp [mul]

end Number

open Number
variable (α : Scale A) (β : Scale B)

/-- Put a realm-valued function between the corresponding real Banach spaces. -/
def onNumbers (f : A → B) (x : Number α) : Number β := ⟨f x.val⟩

/-- The continuous real-linear map `Number alpha -> Number beta` represented by an output number
`d`: decode the input, multiply by the decoded `d`, and encode. It is the derivative map of a
function whose generated derivative is `d`. -/
def differential (d : B) : Number α →L[ℝ] Number β :=
  (((coordinates β).symm : ℝ →L[ℝ] Number β).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight (β.symm d))).comp
    (coordinates α : Number α →L[ℝ] ℝ)

/-- The formula for `differential`: the output is `beta (alpha.symm v.val * beta.symm d)`. -/
theorem differential_apply (d : B) (v : Number α) :
    (differential α β d v).val = β (α.symm v.val * β.symm d) := rfl

/-- The differential at the generated unit `1` of the input arithmetic recovers `d`: the decoded
unit is `1`, so the coordinate of the output is `beta.symm d`. -/
@[simp] theorem differential_one (d : B) : (differential α β d 1).val = d := by
  simp [differential_apply]

/-- A generated derivative with value `d` at `a` is the same as a Frechet derivative, with
derivative map `differential d`, of the function `onNumbers f` at the point `a`. In coordinates
both say the real function `coord f` has real derivative `beta.symm d`. -/
theorem hasD_iff_hasFDerivAt (f : A → B) (d : B) (a : A) :
    HasD α β f d a ↔ HasFDerivAt (onNumbers α β f) (differential α β d) ⟨a⟩ := by
  -- Unfold `HasD` and use Mathlib's equivalence between `HasDerivAt` and `HasFDerivAt` for a
  -- function of one real variable (the Frechet derivative is multiplication by the number).
  rw [HasD, hasDerivAt_iff_hasFDerivAt]
  -- Encode the input with the inverse of `coordinates alpha`, apply `onNumbers f`, then
  -- decode the output with `coordinates beta`.
  change HasFDerivAt (coordinates β ∘ (onNumbers α β f ∘ (coordinates α).symm))
    ((1 : ℝ →L[ℝ] ℝ).smulRight (β.symm d)) (α.symm a) ↔ _
  -- Composing on either side with a continuous linear equivalence does not change whether the
  -- Frechet derivative exists, nor (up to the same composition) its value. Strip both
  -- equivalences; what remains is the statement about `onNumbers f`.
  rw [(coordinates β).comp_hasFDerivAt_iff', (coordinates α).symm.comp_right_hasFDerivAt_iff',
    coordinates_symm_apply, Equiv.apply_symm_apply]
  rfl

/-- Differentiable at `a` in the generated sense iff `onNumbers f` is Frechet differentiable at
the point `a`, by the same transport argument as `hasD_iff_hasFDerivAt`. -/
theorem diffAt_iff_differentiableAt (f : A → B) (a : A) :
    DiffAt α β f a ↔ DifferentiableAt ℝ (onNumbers α β f) ⟨a⟩ := by
  -- As above, write the coordinate function as `coordinates beta` after `onNumbers f` after the
  -- inverse of `coordinates alpha`, then strip the two equivalences.
  change DifferentiableAt ℝ (coordinates β ∘ (onNumbers α β f ∘ (coordinates α).symm))
    (α.symm a) ↔ _
  rw [(coordinates β).comp_differentiableAt_iff,
    (coordinates α).symm.comp_right_differentiableAt_iff,
    coordinates_symm_apply, Equiv.apply_symm_apply]

/-- The stored value of the Frechet derivative of `onNumbers f` evaluated at the unit is `D f a`.
Where the derivative does not exist, both sides have coordinate zero and stored value `beta 0`
(one for the geometric scale). Use `hasD_iff_hasFDerivAt` to assert existence. -/
theorem D_eq_fderiv_one (f : A → B) (a : A) :
    D α β f a = (fderiv ℝ (onNumbers α β f) ⟨a⟩ 1).val := by
  -- Write the coordinate function as the composite and apply `comp_fderiv` on both sides; this
  -- holds without any differentiability assumption, in Mathlib's total convention.
  change β (fderiv ℝ (coordinates β ∘ (onNumbers α β f ∘ (coordinates α).symm))
    (α.symm a) 1) = _
  rw [(coordinates β).comp_fderiv, (coordinates α).symm.comp_right_fderiv,
    coordinates_symm_apply, Equiv.apply_symm_apply]
  -- Decoding then encoding the same output number is the identity.
  exact β.apply_symm_apply _

/-- The operator norm of `differential d` is `|beta.symm d|`: multiplication by a real number
`k` on the reals has operator norm `|k|`. -/
theorem norm_differential (d : B) : ‖differential α β d‖ = |β.symm d| := by
  -- Two inequalities. Upper bound: every input `v` has output norm `|k| * |v|`, `k = beta.symm d`,
  -- by `abs_mul`, so `|k|` is a valid bound for the operator norm.
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
    intro v
    rw [Number.norm_eq, Number.norm_eq, differential_apply, Equiv.symm_apply_apply,
      abs_mul, mul_comm]
  -- Lower bound: evaluate at the unit `1`, whose norm is `1` and whose output is `d`, so the
  -- operator norm is at least `|beta.symm d|`.
  · have h := (differential α β d).le_opNorm 1
    simpa only [Number.norm_eq, differential_one, one_val, Equiv.symm_apply_apply,
      abs_one, mul_one] using h

/-- The generated integral as an ordinary Banach-valued interval integral in the decoded input
parameter: the value of the Bochner integral, in `Number beta`, of `t |-> f (alpha t)` over the
coordinate interval. The hypothesis is that the coordinate function is interval integrable. -/
theorem integral_eq_bochner {f : A → B} {a b : A}
    (hf : IntervalIntegrable (coord α β f) MeasureTheory.volume (α.symm a) (α.symm b)) :
    integral α β f a b =
      (∫ t in α.symm a..α.symm b, (⟨f (α t)⟩ : Number β)).val := by
  -- The continuous linear map `(coordinates beta).symm` (encoding reals as numbers) commutes with
  -- the interval integral, so encoding the real integral equals integrating the encoded values.
  have h := ((coordinates β).symm : ℝ →L[ℝ] Number β).intervalIntegral_comp_comm hf
  simpa only [ContinuousLinearEquiv.coe_coe, coordinates_symm_apply, coord,
    Equiv.apply_symm_apply, integral] using (congrArg Number.val h.symm)

/-- The generated average as the inverse interval length times the vector integral: scalar
multiplication by `(b' - a')^-1` (with `a', b'` the coordinates) of the Bochner integral in
`Number beta`. It also holds at equal endpoints, since both sides use the same total
convention (`0^-1 = 0`). The hypothesis is interval integrability of the coordinate function. -/
theorem average_eq_bochner {f : A → B} {a b : A}
    (hf : IntervalIntegrable (coord α β f) MeasureTheory.volume (α.symm a) (α.symm b)) :
    average α β f a b =
      ((α.symm b - α.symm a)⁻¹ • (∫ t in α.symm a..α.symm b,
        (⟨f (α t)⟩ : Number β))).val := by
  -- Replace the scalar multiple by generated multiplication (`smul_val`), then the vector integral
  -- by `integral`, and cancel the encodings; what is left is the definition of `average`:
  -- the real integral times the inverse of the length.
  rw [smul_val, ← integral_eq_bochner α β hf, mul, integral, average,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, div_eq_mul_inv, mul_comm]

end GK
