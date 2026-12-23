import Synergetics.FoamAreaCharts

/-!
# Equal-volume surface minimizers among all affine Kelvin cells

The objective sums the transformed areas of six square faces and eight
hexagonal faces. For a nonsingular affine image these faces cover its
whole boundary. The sharp minimum at volume 32 is attained exactly by
Euclidean motions.

At volume 32 the two face families attain their least areas
together. The square faces contribute at least 12 and the
hexagonal faces at least 24 times the square root of three.
The proof of `sharp` applies the two length bounds to the
columns of the cofactor matrix. An orthonormal frame gives
equality, with either orientation.

For the area of a flat chart see [Jerrard2013], Proposition 1.
Petty's criterion in [ArtsteinAvidanEtAl2015], Theorem 2.3.1,
also gives the separate estimates, applied to the normals
of a cube and a regular octahedron. For the total area of
all three-dimensional parallelohedra see [HalesSong2026],
Theorem 1.1, and [CesaroniNovaga2026], Theorem 1.1.
Here `surface` sums fourteen charts on affine images of
one cell. The boundary identification comes later.

References
[Jerrard2013] Robert L. Jerrard.
Area and coarea.
University of Toronto, MAT 1501 lecture notes, 2013.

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

/-- Translate the image of the fixed cell under a real linear map. -/
def imageCell (p : Point) (f : Point →ₗ[ℝ] Point) : Set Point :=
  (fun x => p + f x) '' unitCell

/-- Add the areas of both axial faces in each of the three directions. -/
def squareTotal (p : Point) (f : Point →ₗ[ℝ] Point) : ℝ :=
  ∑ i, ∑ b, ((squareChart i b).transform p f).area

/-- Add the areas of the eight faces indexed by sign triples. -/
def hexTotal (p : Point) (f : Point →ₗ[ℝ] Point) : ℝ :=
  ∑ b, ∑ c, ∑ d, ((hexChart b c d).transform p f).area

/-- Count the area of every face of one cell in full. -/
def surface (p : Point) (f : Point →ₗ[ℝ] Point) := squareTotal p f + hexTotal p f

/-- The three images of the coordinate vectors determine the linear map. -/
theorem of_columns (f : Point →ₗ[ℝ] Point) : deform (f v) (f w) (f z) = f := by
  apply LinearMap.ext
  intro a
  rw [deform_apply, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  funext i
  fin_cases i <;> simp [v,w,z,Matrix.cons_val_two]

/-- Translation preserves volume and the absolute triple product scales it. -/
theorem volume_formula (p : Point) (f : Point →ₗ[ℝ] Point) :
    volume.real (imageCell p f) = |triple (f v) (f w) (f z)| * 32 := by
  have h := deformed_measure p (f v) (f w) (f z)
  rw [of_columns] at h
  exact h

/-- The determinant of the map is the signed triple product of its columns. -/
theorem det_columns (f : Point →ₗ[ℝ] Point) :
    LinearMap.det f = triple (f v) (f w) (f z) := by
  have h := deform_det (f v) (f w) (f z)
  rw [of_columns] at h
  exact h

/-- The two square edges span twice the oriented area of the coordinate pair. -/
private theorem square_cross (y z : Point) :
    cross (z-y) (-z-y) = (2:ℝ) • cross y z := by
  funext j
  fin_cases j <;> simp [cross,Matrix.cons_val_two] <;> ring

/-- One axial face has twice the length of the corresponding cofactor column as its area. -/
theorem square_area (p : Point) (f : Point →ₗ[ℝ] Point) (i : Fin 3) (b : Bool) :
    ((squareChart i b).transform p f).area =
      2 * len (cross (f (![v,w,z] (i+1))) (f (![v,w,z] (i+2)))) := by
  rw [Chart.area_cross]
  simp only [squareChart,Chart.transform,map_sub,map_neg,square_cross,len_smul,
    box_measure 1 (by norm_num)]
  norm_num

/-- Opposite square faces give equal terms for each of the three cofactor columns. -/
theorem square_formula (p : Point) (f : Point →ₗ[ℝ] Point) :
    squareTotal p f =
      4 * axes (cross (f w) (f z)) (cross (f z) (f v)) (cross (f v) (f w)) := by
  simp only [squareTotal, Fin.sum_univ_three, Fintype.sum_bool, square_area,
    show (0:Fin 3)+1=1 by decide, show (0:Fin 3)+2=2 by decide,
    show (1:Fin 3)+1=2 by decide, show (1:Fin 3)+2=0 by decide,
    show (2:Fin 3)+1=0 by decide, show (2:Fin 3)+2=1 by decide]
  change 2*len (cross (f w) (f z)) + 2*len (cross (f w) (f z)) +
    (2*len (cross (f z) (f v)) + 2*len (cross (f z) (f v))) +
    (2*len (cross (f v) (f w)) + 2*len (cross (f v) (f w))) = _
  unfold axes
  ring

/-- Expand the oriented area vector of a signed hexagon chart in cyclic cross products. -/
private theorem hex_cross (a b c : ℝ) (x y z : Point) :
    cross (a • x - c • z) (b • y - c • z) =
      (b*c) • cross y z + (c*a) • cross z x + (a*b) • cross x y := by
  funext j
  fin_cases j <;> simp [cross,Matrix.cons_val_two] <;> ring

/-- Multiply the length of the signed cofactor sum by the planar domain area of three. -/
theorem hex_area (p : Point) (f : Point →ₗ[ℝ] Point) (b c d : Bool) :
    ((hexChart b c d).transform p f).area = 3 * len (
      (sign c*sign d) • cross (f w) (f z) +
      (sign d*sign b) • cross (f z) (f v) +
      (sign b*sign c) • cross (f v) (f w)) := by
  rw [Chart.area_cross]
  simp only [hexChart, Chart.transform, map_sub, map_smul, hex_cross, hexDomain_measure]

/-- Group the eight sign triples into four opposite pairs.
The two terms in each pair are equal. -/
private theorem diag_total (x y z : Point) :
    (∑ b, ∑ c, ∑ d, 3 * len ((sign c*sign d) • x + (sign d*sign b) • y +
      (sign b*sign c) • z)) = 6 * diagonals x y z := by
  have h₁ : -x + -y + z = -(x+y-z) := by abel
  have h₂ : -x + y + -z = -(x-y+z) := by abel
  have h₃ : x + -y + -z = x-y-z := by abel
  -- Opposite sign triples leave every pairwise sign product unchanged.
  simp only [Fintype.sum_bool, sign, Bool.false_eq_true, if_false, if_true,
    neg_mul, mul_neg, neg_neg, one_mul, neg_one_smul, one_smul, h₁, h₂, h₃, len_neg]
  unfold diagonals
  ring

/-- Each of four diagonal lengths occurs twice, with weight three each time. -/
theorem hex_formula (p : Point) (f : Point →ₗ[ℝ] Point) :
    hexTotal p f =
      6 * diagonals (cross (f w) (f z)) (cross (f z) (f v)) (cross (f v) (f w)) := by
  simp only [hexTotal, hex_area]
  exact diag_total _ _ _

/-- The sum of the two sharp face bounds at volume 32. -/
def minimum : ℝ := 12 + 24*Real.sqrt 3

/-- Simultaneous minima and full equality classification at fixed volume.
The variable `f` can be any real linear map, including a shear or reflection. -/
theorem sharp (p : Point) (f : Point →ₗ[ℝ] Point)
    (h : volume.real (imageCell p f) = volume.real unitCell) :
    12 ≤ squareTotal p f ∧ 24 * Real.sqrt 3 ≤ hexTotal p f ∧
    minimum ≤ surface p f ∧
    (surface p f = minimum ↔ Frame (f v) (f w) (f z)) := by
  rw [volume_formula, unitCell_measure] at h
  have he : |triple (f v) (f w) (f z)| = 1 := by linarith
  -- The cofactor determinant is a square, so the two orientations give the same value.
  have hd : triple (cross (f w) (f z)) (cross (f z) (f v)) (cross (f v) (f w)) = 1 := by
    rw [cofactor_det, ← sq_abs, he, one_pow]
  obtain ⟨ha,hb,hc⟩ := bounds hd
  rw [surface,square_formula,hex_formula,minimum]
  refine ⟨by linarith,by linarith,by linarith,?_,?_⟩
  -- Equality in the sum forces equality in the axial estimate.
  · intro eq
    exact (cofactor_iff he).mp (hc.mp (by linarith))
  · intro hf
    obtain ⟨a,b⟩ := hf.cofactors.totals
    rw [a,b]
    ring

/-- The identity map at zero translation attains the stated bound. -/
theorem attained : surface 0 LinearMap.id = minimum := by
  have e : imageCell 0 LinearMap.id = unitCell := by simp [imageCell]
  apply (sharp _ _ (congrArg volume.real e)).2.2.2.mpr
  norm_num [Frame, q, dotProduct, Fin.sum_univ_three, v,w,z,Matrix.cons_val_two]

end
end Synergetics.Kelvin.Area

