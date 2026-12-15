import GrossmanKatz.Integral
import GrossmanKatz.Weighted
import GrossmanKatz.Meta

/-! # Further tools for using the calculi together
These are corollaries for applications. They expose the hypotheses of
Mathlib's real integration theorems through the generated operators.
-/
noncomputable section
open Set MeasureTheory
namespace GK
variable {A B C : Type*} {α : Scale A} {β : Scale B} {γ : Scale C}
  {a b : A} {f g f' g' : A → B}

theorem HasDOn.real (h : HasDOn α β f g a b) (t : ℝ)
    (ht : t ∈ uIcc (α.symm a) (α.symm b)) :
    HasDerivAt (coord α β f) (coord α β g t) t := by
  simpa only [HasD, Equiv.symm_apply_apply] using h t ht

/-- The generated integration by parts formula. -/
theorem by_parts (hf : HasDOn α β f f' a b) (hg : HasDOn α β g g' a b)
    (hi : IntegrableOnScale α β f' a b) (hj : IntegrableOnScale α β g' a b) :
    integral α β (fun x => mul β (f x) (g' x)) a b =
    sub β (sub β (mul β (f b) (g b)) (mul β (f a) (g a)))
      (integral α β (fun x => mul β (f' x) (g x)) a b) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf.real hg.real hi hj
  simpa [coord, integral, sub, mul] using congrArg β h

/-- The Jacobian factor changes arithmetic before multiplying the integrand. -/
theorem substitution (hf : HasDOn α β f f' a b) (hc : ContOn α β f' a b)
    {v : B → C} (hv : ContinuousOn (coord β γ v)
      (coord α β f '' uIcc (α.symm a) (α.symm b))) :
    integral α γ (fun x => mul γ (v (f x)) (convert β γ (f' x))) a b =
      integral β γ v (f a) (f b) := by
  have h := intervalIntegral.integral_comp_mul_deriv' hf.real hc hv
  simpa [coord, Function.comp_def, integral, mul, convert] using congrArg γ h

/-- Integrate a continuous prescribed derivative, starting at (a,y). -/
def solution (α : Scale A) (β : Scale B) (g : A → B) (a : A) (y : B) (x : A) :=
  add β y (integral α β g a x)

@[simp] theorem solution_initial (α : Scale A) (β : Scale B) (g : A → B) (a : A) (y : B) :
    solution α β g a y a = y := by simp [solution, add]

theorem solution_hasD (h : Continuous (coord α β g)) (a : A) (y : B) (x : A) :
    HasD α β (solution α β g a y) (g x) x := by
  have he := (hasD_const α β y x).add (firstFTC h a x)
  have hd : add β (β 0) (g x) = g x := by simp [add]
  rw [hd] at he
  exact he

theorem solution_unique (h : Continuous (coord α β g)) (a : A) (y : B) :
    ∃! u : A → B, u a = y ∧ ∀ x, HasD α β u (g x) x := by
  refine ⟨solution α β g a y, ⟨solution_initial _ _ _ _ _, solution_hasD h a y⟩, ?_⟩
  rintro u ⟨hu, hdu⟩
  funext b
  have hd : HasDOn α β u g a b := fun t _ => hdu (α t)
  rw [solution, ← hu]
  exact reconstruct hd (h.intervalIntegrable _ _)

/-- Every derivative field, not only a constant one, is uniquely
determined by its generated integrals on all intervals if continuous. -/
theorem ext_of_integrals_eq (hf : Continuous (coord α β f)) (hg : Continuous (coord α β g))
    (a : A) (he : ∀ x, integral α β f a x = integral α β g a x) : f = g := by
  funext x
  have hh := firstFTC hf a x
  rw [show integral α β f a = integral α β g a from funext he] at hh
  exact hh.unique (firstFTC hg a x)

namespace Weighted
@[simp] theorem mass_unit (α : Scale A) (β : Scale B) (a b : A) :
    mass α β Weight.unit a b = extent α β a b := by
  simp [mass, Weight.unit, Weight.mass, smul_eq_mul, extent]

@[simp] theorem hasD_unit (α : Scale A) (β : Scale B) (f : A → B) (d : B) (x : A) :
    HasD α β Weight.unit f d x ↔ GK.HasD α β f d x := by
  simp [HasD, Weight.HasD, Weight.unit, GK.HasD]

end Weighted

namespace Meta
/-- In meta-calculus, v acts on the derivative while u still determines
the integral. This identity only identifies the differential operator. -/
def ratioWeight (u v : Weight) : Weight where
  w x := u x / v x
  cont := continuous_ratio u v
  pos x := div_pos (u.pos x) (v.pos x)

theorem D_ratioWeight (u v : Weight) (f : ℝ → ℝ) (x : ℝ) :
    D u v f x = (ratioWeight u v).D f x := by
  simp [D, Weight.D, ratioWeight, div_div_eq_mul_div, mul_comm]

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
