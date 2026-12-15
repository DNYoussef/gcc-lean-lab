import GrossmanKatz.Differential

/-!
# Generated arithmetics as real Banach spaces

Non-Newtonian Calculus §10.6. The norm of an encoded point is the absolute
value of its coordinate, and real scalar multiplication is multiplication
by the encoded scalar. This is the intrinsic topology of the generated
arithmetic, even when its generator is discontinuous in the usual topology.
-/

noncomputable section
namespace GK
variable {A B : Type*}

namespace Number
variable (α : Scale A)

instance : NormedAddCommGroup (Number α) :=
  NormedAddCommGroup.induced _ ℝ (ringIso α) (ringIso α).injective

instance : Module ℝ (Number α) := (decode α).module ℝ

instance : NormedSpace ℝ (Number α) :=
  NormedSpace.induced ℝ _ ℝ ((decode α).linearEquiv ℝ)

def isometry : Number α ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (decode α).linearEquiv ℝ
  norm_map' _ := rfl

instance : CompleteSpace (Number α) := (isometry α).toIsometryEquiv.completeSpace

def coordinates : Number α ≃L[ℝ] ℝ := (isometry α).toContinuousLinearEquiv

@[simp] theorem coordinates_apply (x : Number α) : coordinates α x = α.symm x.val := rfl

@[simp] theorem coordinates_symm_apply (t : ℝ) :
    (coordinates α).symm t = ⟨α t⟩ := rfl

theorem norm_eq (x : Number α) : ‖x‖ = |α.symm x.val| := Real.norm_eq_abs _

theorem smul_val (r : ℝ) (x : Number α) :
    (r • x).val = mul α (α r) x.val := by
  change α (r * α.symm x.val) = _
  simp [mul]

end Number

open Number
variable (α : Scale A) (β : Scale B)

/-- Put a realm-valued function between the corresponding real Banach spaces. -/
def onNumbers (f : A → B) (x : Number α) : Number β := ⟨f x.val⟩

/-- The continuous real-linear map represented by an output number d. -/
def differential (d : B) : Number α →L[ℝ] Number β :=
  (((coordinates β).symm : ℝ →L[ℝ] Number β).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight (β.symm d))).comp
    (coordinates α : Number α →L[ℝ] ℝ)

theorem differential_apply (d : B) (v : Number α) :
    (differential α β d v).val = β (α.symm v.val * β.symm d) := rfl

/-- The differential at the generated unit increment recovers the derivative. -/
@[simp] theorem differential_one (d : B) : (differential α β d 1).val = d := by
  simp [differential_apply]

theorem hasD_iff_hasFDerivAt (f : A → B) (d : B) (a : A) :
    HasD α β f d a ↔ HasFDerivAt (onNumbers α β f) (differential α β d) ⟨a⟩ := by
  rw [HasD, hasDerivAt_iff_hasFDerivAt]
  change HasFDerivAt (coordinates β ∘ (onNumbers α β f ∘ (coordinates α).symm))
    ((1 : ℝ →L[ℝ] ℝ).smulRight (β.symm d)) (α.symm a) ↔ _
  rw [(coordinates β).comp_hasFDerivAt_iff', (coordinates α).symm.comp_right_hasFDerivAt_iff',
    coordinates_symm_apply, Equiv.apply_symm_apply]
  rfl

theorem diffAt_iff_differentiableAt (f : A → B) (a : A) :
    DiffAt α β f a ↔ DifferentiableAt ℝ (onNumbers α β f) ⟨a⟩ := by
  change DifferentiableAt ℝ (coordinates β ∘ (onNumbers α β f ∘ (coordinates α).symm))
    (α.symm a) ↔ _
  rw [(coordinates β).comp_differentiableAt_iff,
    (coordinates α).symm.comp_right_differentiableAt_iff,
    coordinates_symm_apply, Equiv.apply_symm_apply]

/-- Evaluation at the generated unit. Both sides use Mathlib's total derivative
convention. Use `hasD_iff_hasFDerivAt` for an existence certificate. -/
theorem D_eq_fderiv_one (f : A → B) (a : A) :
    D α β f a = (fderiv ℝ (onNumbers α β f) ⟨a⟩ 1).val := by
  change β (fderiv ℝ (coordinates β ∘ (onNumbers α β f ∘ (coordinates α).symm))
    (α.symm a) 1) = _
  rw [(coordinates β).comp_fderiv, (coordinates α).symm.comp_right_fderiv,
    coordinates_symm_apply, Equiv.apply_symm_apply]
  exact β.apply_symm_apply _

theorem norm_differential (d : B) : ‖differential α β d‖ = |β.symm d| := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
    intro v
    rw [Number.norm_eq, Number.norm_eq, differential_apply, Equiv.symm_apply_apply,
      abs_mul, mul_comm]
  · have h := (differential α β d).le_opNorm 1
    simpa only [Number.norm_eq, differential_one, one_val, Equiv.symm_apply_apply,
      abs_one, mul_one] using h

/-- The generated integral as an ordinary Banach-valued interval integral
in the decoded input parameter. -/
theorem integral_eq_bochner {f : A → B} {a b : A}
    (hf : IntervalIntegrable (coord α β f) MeasureTheory.volume (α.symm a) (α.symm b)) :
    integral α β f a b =
      (∫ t in α.symm a..α.symm b, (⟨f (α t)⟩ : Number β)).val := by
  have h := ((coordinates β).symm : ℝ →L[ℝ] Number β).intervalIntegral_comp_comm hf
  simpa only [ContinuousLinearEquiv.coe_coe, coordinates_symm_apply, coord,
    Equiv.apply_symm_apply, integral] using (congrArg Number.val h.symm)

/-- The corresponding normalized vector integral on a nondegenerate interval,
also valid with the same total division convention at equal endpoints. -/
theorem average_eq_bochner {f : A → B} {a b : A}
    (hf : IntervalIntegrable (coord α β f) MeasureTheory.volume (α.symm a) (α.symm b)) :
    average α β f a b =
      ((α.symm b - α.symm a)⁻¹ • (∫ t in α.symm a..α.symm b,
        (⟨f (α t)⟩ : Number β))).val := by
  rw [smul_val, ← integral_eq_bochner α β hf, mul, integral, average,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, div_eq_mul_inv, mul_comm]

end GK
