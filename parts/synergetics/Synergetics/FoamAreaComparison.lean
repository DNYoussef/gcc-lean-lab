import Synergetics.FoamAreaBoundary

/-!
# All volumes and affine cubes

Scaling makes the sharp bound dimensionless. It also allows a comparison
with the competing family of all parallelepipeds, including skew cells.

Volume scales with the cube of the length factor and
each face area with its square. At positive volume
`scaled_sharp` recovers both face bounds by returning to
volume 32. See the affine criterion in
[ArtsteinAvidanEtAl2015], Theorem 2.3.1.

A parallelepiped comes from the same linear map applied to
the unit cube. Even for a singular map, `paraSurface` sums
its six parametrized face areas with multiplicity. This
sum is half the axial sum of the corresponding Kelvin cell.
Both `para_sharp` and `beats_parallelepiped` require positive
volume, which rules out singular maps. The former recovers
the bound in [HalesSong2026], Proposition 6.5(i). Theorem
1.1 there and Theorem 1.1 of [CesaroniNovaga2026] compare
all three-dimensional parallelohedra. Here the strict
comparison in `beats_parallelepiped` fixes the regular
cell and varies the parallelepiped at equal volume.

References
[ArtsteinAvidanEtAl2015] Shiri Artstein-Avidan, Apostolos Giannopoulos and Vitali Milman.
Asymptotic Geometric Analysis, Part I.
American Mathematical Society, Mathematical Surveys and Monographs 202, 2015.
doi:10.1090/surv/202

[HalesSong2026] Thomas Hales and Lark Song.
The Truncated Octahedral Conjecture.
Preprint, version 3, 2026. arxiv:2609.00997

[CesaroniNovaga2026] Annalisa Cesaroni and Matteo Novaga.
The truncated octahedron minimizes surface area among parallelohedra of equal volume.
Preprint, version 3, 2026. arxiv:2609.02384
-/

set_option autoImplicit false
namespace Synergetics.Kelvin.Area
open MeasureTheory Set RationalTrig
noncomputable section

/-- Scaling both vectors multiplies the cross product by the square of the factor. -/
theorem cross_smul (r : ℝ) (x y : Point) :
    cross (r • x) (r • y) = r^2 • cross x y := by
  funext i
  fin_cases i <;> simp [cross,Matrix.cons_val_two] <;> ring

/-- Scaling all three columns multiplies the signed triple product by the cube of the factor. -/
theorem triple_smul (r : ℝ) (x y z : Point) :
    triple (r • x) (r • y) (r • z) = r^3 * triple x y z := by
  rw [← cross_dot,cross_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,cross_dot]
  ring

/-- The translated cell volume scales by the absolute cube of the linear factor. -/
theorem volume_scale (r : ℝ) (p : Point) (f : Point →ₗ[ℝ] Point) :
    volume.real (imageCell p (r • f)) = |r|^3 * volume.real (imageCell p f) := by
  rw [volume_formula,volume_formula]
  simp only [LinearMap.smul_apply,triple_smul,abs_mul,abs_pow,mul_assoc]

/-- Each transformed chart area scales by the square of the linear factor. -/
theorem chart_scale (r : ℝ) (p : Point) (f : Point →ₗ[ℝ] Point) (c : Chart) :
    (c.transform p (r • f)).area = r^2 * (c.transform p f).area := by
  rw [Chart.area_cross,Chart.area_cross]
  simp only [Chart.transform,LinearMap.smul_apply,cross_smul,len_smul,abs_of_nonneg (sq_nonneg r)]
  ring

/-- The sum over the six axial faces inherits the area scaling law. -/
theorem square_scale (r : ℝ) (p : Point) (f : Point →ₗ[ℝ] Point) :
    squareTotal p (r • f) = r^2 * squareTotal p f := by
  simp only [squareTotal,chart_scale,Finset.mul_sum]

/-- The sum over the eight diagonal faces inherits the area scaling law. -/
theorem hex_scale (r : ℝ) (p : Point) (f : Point →ₗ[ℝ] Point) :
    hexTotal p (r • f) = r^2 * hexTotal p f := by
  simp only [hexTotal,chart_scale,Finset.mul_sum]

/-- The same factor scales both parts of the total surface. -/
theorem surface_scale (r : ℝ) (p : Point) (f : Point →ₗ[ℝ] Point) :
    surface p (r • f) = r^2 * surface p f := by
  rw [surface,surface,square_scale,hex_scale,mul_add]

/-- Equality at arbitrary positive prescribed volume forces the three
rescaled columns to be an orthonormal basis. -/
theorem scaled_sharp (p : Point) (f : Point →ₗ[ℝ] Point) {r : ℝ} (hr : 0 < r)
    (h : volume.real (imageCell p f) = 32 * r^3) :
    r^2 * 12 ≤ squareTotal p f ∧
    r^2 * (24*Real.sqrt 3) ≤ hexTotal p f ∧
    r^2 * minimum ≤ surface p f ∧
    (surface p f = r^2 * minimum ↔
      Frame (r⁻¹ • f v) (r⁻¹ • f w) (r⁻¹ • f z)) := by
  -- Divide the linear map by the length factor to apply the fixed-volume theorem.
  let g := r⁻¹ • f
  have hg : volume.real (imageCell p g) = volume.real unitCell := by
    rw [unitCell_measure, show g = _ from rfl, volume_scale, h, abs_of_pos (inv_pos.mpr hr)]
    field_simp
  have hf : r • g = f := smul_inv_smul₀ hr.ne' f
  obtain ⟨a,b,c,d⟩ := sharp p g hg
  have ha := mul_le_mul_of_nonneg_left a (sq_nonneg r)
  have hb := mul_le_mul_of_nonneg_left b (sq_nonneg r)
  have hc := mul_le_mul_of_nonneg_left c (sq_nonneg r)
  rw [← square_scale, hf] at ha
  rw [← hex_scale, hf] at hb
  rw [← surface_scale, hf] at hc
  -- A positive factor lets us cancel its square in the equality case.
  have hd : surface p f = r^2 * minimum ↔ Frame (g v) (g w) (g z) := by
    have hscale : surface p f = r^2 * surface p g := by rw [← surface_scale,hf]
    rw [← d,hscale,mul_right_inj' (pow_ne_zero 2 hr.ne')]
  exact ⟨ha,hb,hc,hd⟩

/-- A uniform positive dilation realizes both the prescribed volume and the least area. -/
theorem scaled_attained (p : Point) {r : ℝ} (hr : 0 < r) :
    volume.real (imageCell p (r • LinearMap.id)) = 32 * r^3 ∧
    surface p (r • LinearMap.id) = r^2 * minimum := by
  rw [volume_scale, abs_of_pos hr,surface_scale, volume_formula]
  have he : surface p LinearMap.id = minimum := by
    rw [← attained,surface,surface,square_formula,hex_formula,square_formula,hex_formula]
  rw [he]
  norm_num [triple, v, w, z, Matrix.cons_val_two]
  ring

/-- A positive real has a positive real cube root. -/
private theorem root3 {a : ℝ} (h : 0 < a) : ∃ r : ℝ, 0 < r ∧ r^3 = a :=
  ⟨a ^ ((3:ℝ)⁻¹),Real.rpow_pos_of_pos h _,
    by simpa using Real.rpow_inv_natCast_pow h.le (show (3:ℕ) ≠ 0 by decide)⟩

/-- A scale-free bound in terms of area cubed and volume squared. -/
theorem area_volume (p : Point) (f : Point →ₗ[ℝ] Point)
    (h : 0 < volume.real (imageCell p f)) :
    minimum^3 * volume.real (imageCell p f)^2 ≤ 32^2 * surface p f ^ 3 := by
  obtain ⟨r,hr,he⟩ := root3 (show 0 < volume.real (imageCell p f) / 32 by positivity)
  have hv : volume.real (imageCell p f) = 32*r^3 := by linarith
  have ha := (scaled_sharp p f hr hv).2.2.1
  rw [hv]
  calc
    _ = 32^2 * (r^2 * minimum)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold minimum; positivity) ha 3) (by norm_num)

/-- Affine image of the unit cube. -/
def parallelepiped (p : Point) (f : Point →ₗ[ℝ] Point) : Set Point :=
  (fun x => p + f x) '' Icc (0:Point) (fun _ => 1)

/-- Each of the three edge pairs spans two equal parallelogram faces. -/
def paraSurface (f : Point →ₗ[ℝ] Point) : ℝ :=
  2 * (⟨box 1,0,f w,f z⟩ : Chart).area +
  2 * (⟨box 1,0,f z,f v⟩ : Chart).area +
  2 * (⟨box 1,0,f v,f w⟩ : Chart).area

/-- The image of the unit cube has volume equal to the absolute triple product. -/
theorem para_volume (p : Point) (f : Point →ₗ[ℝ] Point) :
    volume.real (parallelepiped p f) = |triple (f v) (f w) (f z)| := by
  let u := Icc (0:Point) (fun _ => 1)
  have h : (0:Point) ≤ (fun _ => 1) := fun _ => zero_le_one
  have hv : (volume u).toReal = 1 := by
    rw [show u = _ from rfl,Real.volume_Icc_pi_toReal h]
    simp
  have e : parallelepiped p f = (fun b => p+b) '' (f '' u) := (image_image _ _ _).symm
  rw [measureReal_def, e, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    det_columns, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),hv,mul_one]

/-- With the same linear part, the axial sum of the cell is twice the surface of the parallelepiped. -/
theorem para_area (p : Point) (f : Point →ₗ[ℝ] Point) :
    2 * paraSurface f = squareTotal p f := by
  simp only [paraSurface, Chart.area_cross, box_measure 1 (by norm_num), square_formula, axes]
  ring

/-- At a given positive volume a parallelepiped uses at least the area of the cube of that volume. -/
theorem para_sharp (p : Point) (f : Point →ₗ[ℝ] Point) {s : ℝ} (hs : 0 < s)
    (h : volume.real (parallelepiped p f) = s^3) :
    6*s^2 ≤ paraSurface f := by
  have hv : volume.real (imageCell p f) = 32*s^3 := by
    rw [volume_formula,← para_volume p,h,mul_comm]
  -- Only the estimate for the axial faces is needed here.
  have hh := (scaled_sharp p f hs hv).1
  rw [← para_area] at hh
  linarith

/-- At every fixed positive volume the original, uniformly scaled flat
Kelvin cell uses strictly less area than every parallelepiped of that volume. -/
theorem beats_parallelepiped (p : Point) (f : Point →ₗ[ℝ] Point) {r : ℝ} (hr : 0 < r)
    (h : volume.real (parallelepiped p f) = 32*r^3) :
    surface p (r • LinearMap.id) < paraSurface f := by
  obtain ⟨s,hs,he⟩ := root3 (show 0 < 32*r^3 by positivity)
  have hp := para_sharp p f hs (h.trans he.symm)
  -- The cube with the prescribed volume has side strictly greater than three times the scale.
  have hl : 3*r < s := by
    by_contra! hc
    have k := pow_le_pow_left₀ hs.le hc 3
    nlinarith [pow_pos hr 3]
  -- The strict inequality sqrt 3 < 7/4 gives minimum < 54.
  have hm : minimum < 54 := by
    unfold minimum
    have e := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    nlinarith [sq_nonneg (Real.sqrt 3 - 7/4)]
  rw [(scaled_attained p hr).2]
  have hlt : r^2 * minimum < r^2 * 54 := mul_lt_mul_of_pos_left hm (pow_pos hr 2)
  nlinarith [pow_lt_pow_left₀ hl (by positivity) (show (2:ℕ) ≠ 0 by decide)]

end
end Synergetics.Kelvin.Area

