import Synergetics.FoamAreaOverlap
import Synergetics.RationalSpace

/-!
# A six-edge rigidity test for equality

The six squared lengths of the project's FCC reference tetrahedron suffice
to certify optimality of an affine image at its prescribed volume. These
directions come in the three pairs of sums and differences of axis vectors.
-/

set_option autoImplicit false
namespace Synergetics.Kelvin.Area
open MeasureTheory Set RationalTrig
noncomputable section

theorem Facet.injective (i : Facet) : Function.Injective i.chart.param := by
  cases i with
  | axis a b => exact square_injective a b
  | diag a b c => exact hex_injective a b c

theorem Facet.transformed_injective (p : Point) (f : Point →ₗ[ℝ] Point)
    (hf : LinearMap.det f ≠ 0) (i : Facet) :
    Function.Injective (i.chart.transform p f).param := by
  intro x y e
  apply i.injective
  apply (affineHomeo p f hf).injective
  rw [affineHomeo_apply,affineHomeo_apply]
  simpa only [Chart.transform,Chart.param,map_add,map_smul,add_assoc] using e

theorem Frame.preserves {f : Point →ₗ[ℝ] Point} (h : Frame (f v) (f w) (f z))
    (x : Point) : q (f x) = q x := by
  have hx : f x = x 0 • f v + x 1 • f w + x 2 • f z := by
    have e := deform_apply (f v) (f w) (f z) x
    rw [of_columns] at e
    exact e
  obtain ⟨a,b,c,d,e,g⟩ := h
  unfold q at a b c
  rw [hx,q]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (f w) (f v),dotProduct_comm (f z) (f w),dotProduct_comm (f v) (f z),
    a,b,c,d,e,g]
  simp [q,dotProduct,Fin.sum_univ_three]

private theorem norm_edge (p : Point) (f : Point →ₗ[ℝ] Point) {r : ℝ} (_hr : 0 < r)
    (x y : Point) :
    q ((r⁻¹ • f) (y-x)) = 2 * edgeSq (p + f x) (p + f y) / r^2 := by
  have h := quadrance_edge (p + f x) (p + f y)
  rw [quadrance, add_sub_add_left_eq_sub] at h
  rw [LinearMap.smul_apply, map_sub, q_smul, h, inv_pow, div_eq_inv_mul]

def RegularImage (p : Point) (f : Point →ₗ[ℝ] Point) (r : ℝ) : Prop :=
  let t := fun x => p + f x
  edgeSq (t v) (t w) = r^2 ∧ edgeSq (t v) (t z) = r^2 ∧
  edgeSq (t v) (t apex) = r^2 ∧ edgeSq (t w) (t z) = r^2 ∧
  edgeSq (t w) (t apex) = r^2 ∧ edgeSq (t z) (t apex) = r^2

private theorem sums_diffs {x y : Point} (a : q (y-x) = 2) (b : q (x+y) = 2) :
    q x + q y = 2 ∧ x ⬝ᵥ y = 0 := by
  have e : q (x+y) = q x + q y + 2*(x ⬝ᵥ y) := by
    simp only [q,add_dotProduct,dotProduct_add,dotProduct_comm y x]
    ring
  rw [e] at b
  rw [q_sub,dotProduct_comm y x] at a
  exact ⟨by linarith,by linarith⟩

theorem regular_frame (p : Point) (f : Point →ₗ[ℝ] Point) {r : ℝ} (hr : 0 < r)
    (h : RegularImage p f r) : Frame (r⁻¹ • f v) (r⁻¹ • f w) (r⁻¹ • f z) := by
  let g := r⁻¹ • f
  have aux (x y : Point) (he : edgeSq (p + f x) (p + f y) = r^2) : q (g (y-x)) = 2 := by
    unfold g
    rw [norm_edge p f hr,he]
    field_simp
  obtain ⟨a,b,c,d,e,k⟩ := h
  have h₁ := aux v w a
  have h₂ := aux v z b
  have h₃ := aux v apex c
  have h₄ := aux w z d
  have h₅ := aux w apex e
  have h₆ := aux z apex k
  rw [show apex-v = w+z by funext i; fin_cases i <;> norm_num [apex,v,w,z,Matrix.cons_val_two]] at h₃
  rw [show apex-w = v+z by funext i; fin_cases i <;> norm_num [apex,v,w,z,Matrix.cons_val_two]] at h₅
  rw [show apex-z = v+w by funext i; fin_cases i <;> norm_num [apex,v,w,z,Matrix.cons_val_two]] at h₆
  simp only [map_sub,map_add] at h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨u,uv⟩ := sums_diffs h₁ h₆
  obtain ⟨t,ut⟩ := sums_diffs h₂ h₅
  obtain ⟨l,vt⟩ := sums_diffs h₄ h₃
  change Frame (g v) (g w) (g z)
  exact ⟨by linarith,by linarith,by linarith,uv,vt,(dotProduct_comm _ _).trans ut⟩

/-- Equality of surface area is equivalent to similarity on all of space. -/
theorem equality_iff_similarity (p : Point) (f : Point →ₗ[ℝ] Point) {r : ℝ} (hr : 0 < r)
    (h : volume.real (imageCell p f) = 32 * r^3) :
    surface p f = r^2 * minimum ↔
    ∀ x y, edgeSq (p + f x) (p + f y) = r^2 * edgeSq x y := by
  rw [(scaled_sharp p f hr h).2.2.2]
  constructor
  · intro hf x y
    have e := Frame.preserves (f := r⁻¹ • f) hf (y-x)
    rw [norm_edge p f hr, ← quadrance,quadrance_edge, div_eq_iff (pow_ne_zero 2 hr.ne')] at e
    linarith
  · intro he
    apply regular_frame p f hr
    obtain ⟨a,b,c,d,e,k⟩ := reference_regular
    simp only [RegularImage,he,a,b,c,d,e,k,mul_one,and_self]

/-- The same equality can be tested on only six bars, the edges of the
regular FCC tetrahedron. -/
theorem equality_iff_six_edges (p : Point) (f : Point →ₗ[ℝ] Point) {r : ℝ} (hr : 0 < r)
    (h : volume.real (imageCell p f) = 32 * r^3) :
    surface p f = r^2 * minimum ↔ RegularImage p f r := by
  refine ⟨fun e => ?_,fun a => (scaled_sharp p f hr h).2.2.2.mpr (regular_frame p f hr a)⟩
  have he := (equality_iff_similarity p f hr h).mp e
  obtain ⟨a,b,c,d,t,k⟩ := reference_regular
  simp only [RegularImage,he,a,b,c,d,t,k,mul_one,and_self]

end
end Synergetics.Kelvin.Area

