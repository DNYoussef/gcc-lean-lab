import Synergetics.FoamAreaComparison

/-!
# Distinct boundary charts overlap only on null subsets

Each face has a center strictly off every other supporting plane.
Pulling another plane back along its affine chart therefore gives an
empty set or a line. Both have zero planar Lebesgue measure, also after
any common nonsingular affine transformation.

Pull the supporting equation of one face back through
another chart. It fails at the second chart's center, so
its solution set in the parameter plane is empty or a line.
See [Lee2013], Corollary 6.4, and [MathlibNull2026],
lines 175-210, for the measure-zero step.

The statement `overlap_null` uses the whole parameter
plane. It allows faces to share an edge. The proof of
`transformed_overlap_null` uses the nonzero determinant
to cancel a common affine map.

References
[MathlibNull2026] The mathlib community.
Mathlib, MeasureTheory/Measure/Lebesgue/EqHaar.lean.
Version 4.28.0, revision 8f9d9cff6bd7, 2026.

[Lee2013] John M. Lee.
Introduction to Smooth Manifolds.
Springer, Graduate Texts in Mathematics 218, second edition, 2013.
doi:10.1007/978-1-4419-9982-5
-/

set_option autoImplicit false
namespace Synergetics.Kelvin.Area
open MeasureTheory Set
noncomputable section

/-- Index the six axial squares and eight diagonal hexagons by their signed directions. -/
inductive Facet where
  | axis (i : Fin 3) (b : Bool)
  | diag (b c d : Bool)

namespace Facet

/-- Choose the corresponding square or hexagon parametrization. -/
def chart : Facet → Chart
  | axis i b => squareChart i b
  | diag b c d => hexChart b c d

/-- The axial support level is two and the diagonal support level is three. -/
def level : Facet → ℝ
  | axis .. => 2
  | diag .. => 3

/-- Take the signed coordinate or signed sum defining the face plane. -/
def functional : Facet → Point →ₗ[ℝ] ℝ
  | axis i b => sign b • (LinearMap.proj i : Point →ₗ[ℝ] ℝ)
  | diag b c d => {
    toFun := height b c d
    map_add' := by intros; simp [height]; ring
    map_smul' := by intros; simp [height]; ring }

/-- Every point on the charted face satisfies its supporting equation. -/
theorem supported (i : Facet) {p : Point} (hp : p ∈ i.chart.face) :
    i.functional p = i.level := by
  cases i with
  | axis j b =>
    rw [chart,square_chart_exact,squareFace_iff] at hp
    change sign b * p j = 2
    rw [hp.1,mul_comm 2,sign_mul]
  | diag b c d =>
    rw [chart,hex_chart_exact,hexFace_iff] at hp
    exact hp.1

/-- A parameter for the center of each square or hexagon. -/
def middle : Facet → Plane
  | axis .. => ![1/2,1/2]
  | diag .. => ![1,1]

/-- A square center has one nonzero coordinate, twice the sign of its normal. -/
private theorem axis_point (i : Fin 3) (b : Bool) (j : Fin 3) :
    (axis i b).chart.param (axis i b).middle j = if j = i then 2*sign b else 0 := by
  have ha := square_param i b ![1/2,1/2]
  have he : j = i ∨ j = i+1 ∨ j = i+2 := by fin_cases i <;> fin_cases j <;> decide
  change (squareChart i b).param ![1/2,1/2] j = _
  rcases he with rfl|rfl|rfl
  · rw [ha.1,if_pos rfl]
  · rw [ha.2.1,if_neg (show i+1 ≠ i by fin_cases i <;> decide)]
    norm_num
  · rw [ha.2.2,if_neg (show i+2 ≠ i by fin_cases i <;> decide)]
    norm_num

/-- A hexagon center has the coordinates of its sign triple. -/
private theorem diag_point (b c d : Bool) : (diag b c d).chart.param (diag b c d).middle =
    ![sign b,sign c,sign d] := by
  rw [chart,middle,hex_param]
  norm_num

/-- The product of two signs is at most one. -/
private theorem signs_le (a b : Bool) : sign a * sign b ≤ 1 := by
  cases a <;> cases b <;> norm_num [sign]

/-- A product of one forces the two signs to agree. -/
private theorem signs_eq {a b : Bool} (h : sign a * sign b = 1) : a = b := by
  cases a <;> cases b <;> first | rfl | norm_num [sign] at h

/-- The center of one face misses the supporting plane of every other face. -/
theorem separate (i j : Facet) (h : i ≠ j) :
    j.functional (i.chart.param i.middle) ≠ j.level := by
  cases i with
  | axis a b =>
    cases j with
    | axis k c =>
      change sign c * (axis a b).chart.param (axis a b).middle k ≠ 2
      rw [axis_point]
      split
      · rename_i he
        intro e
        have h' : b = c := signs_eq (by linarith)
        exact h (by rw [he,h'])
      · norm_num
    | diag c d e =>
      change height c d e ((axis a b).chart.param (axis a b).middle) ≠ 3
      -- A signed sum at an axial center has absolute value two.
      have aux (v : Bool) : sign v * (2*sign b) ≠ 3 := by
        intro hv
        linarith [signs_le v b]
      unfold height
      rw [axis_point,axis_point,axis_point]
      fin_cases a <;> norm_num [show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide] <;> apply aux
  | diag a b c =>
    rw [diag_point]
    cases j with
    | axis k d =>
      change sign d * ![sign a,sign b,sign c] k ≠ 2
      have aux (v : Bool) := ne_of_lt ((signs_le d v).trans_lt (by norm_num : (1:ℝ)<2))
      fin_cases k
      · exact aux a
      · exact aux b
      · exact aux c
    | diag d e f =>
      change sign d * sign a + sign e * sign b + sign f * sign c ≠ 3
      -- Reaching three would require agreement of all three signs.
      intro eq
      have u := signs_le d a
      have v := signs_le e b
      have w := signs_le f c
      have x : d = a := signs_eq (by linarith)
      have y : e = b := signs_eq (by linarith)
      have z : f = c := signs_eq (by linarith)
      exact h (by rw [x,y,z])

/-- A linear level set missing even one point has zero planar measure. -/
private theorem level_null (g : Plane →ₗ[ℝ] ℝ) (k : ℝ) (x : Plane) (hx : g x ≠ k) :
    volume {y | g y = k} = 0 := by
  rcases Set.eq_empty_or_nonempty {y | g y = k} with h|⟨a,ha⟩
  · rw [h,measure_empty]
  change g a = k at ha
  -- A point off the nonempty level set shows that the kernel is proper.
  have hker : LinearMap.ker g ≠ ⊤ := by
    intro he
    have h := LinearMap.ker_eq_top.mp he
    exact hx (by rw [← ha,h]; rfl)
  have hz := Measure.addHaar_submodule volume (LinearMap.ker g) hker
  rw [← measure_preimage_add volume (-a)] at hz
  apply measure_mono_null _ hz
  intro y hy
  change g (-a + y) = 0
  rw [map_add,map_neg,ha,show g y = k from hy,neg_add_cancel]

/-- The parameters that land on a second distinct face have zero planar measure. -/
theorem overlap_null (i j : Facet) (h : i ≠ j) :
    volume (i.chart.param ⁻¹' j.chart.face) = 0 := by
  let g : Plane →ₗ[ℝ] ℝ := {
    toFun := fun t => t 0 * j.functional i.chart.u + t 1 * j.functional i.chart.v
    map_add' := by intros; simp; ring
    map_smul' := by intros; simp; ring }
  -- Move the constant term to the other side of the supporting equation.
  have eq (t : Plane) :
      g t = j.level - j.functional i.chart.base ↔
      j.functional (i.chart.param t) = j.level := by
    simp only [g,Chart.param,map_add,map_smul,smul_eq_mul,LinearMap.coe_mk,AddHom.coe_mk]
    constructor <;> intro e <;> linarith
  apply measure_mono_null _ (level_null g _ i.middle
    (mt (eq i.middle).mp (separate i j h)))
  intro x hx
  exact (eq x).mpr (supported j hx)

/-- Applying a common invertible affine map preserves the null overlap in parameter space. -/
theorem transformed_overlap_null (p : Point) (f : Point →ₗ[ℝ] Point)
    (hf : LinearMap.det f ≠ 0) (i j : Facet) (h : i ≠ j) :
    volume ((i.chart.transform p f).param ⁻¹' (j.chart.transform p f).face) = 0 := by
  rw [Chart.transformed_face]
  apply measure_mono_null _ (overlap_null i j h)
  rintro x ⟨y,hy,he⟩
  -- Cancel the affine map before applying the original null-set result.
  have e : y = i.chart.param x := by
    apply (affineHomeo p f hf).injective
    rw [affineHomeo_apply,affineHomeo_apply]
    simpa only [Chart.transform,Chart.param,map_add,map_smul,add_assoc] using he
  change i.chart.param x ∈ j.chart.face
  exact e ▸ hy

end Facet
end
end Synergetics.Kelvin.Area

