import Synergetics.FoamAreaCharts

/-!
# Equal-volume surface minimizers among all affine Kelvin cells

The objective sums the six square-face and eight hexagonal-face areas
of the affine image, counting each cell's whole boundary. Its sharp
minimum at volume 32 is attained exactly by Euclidean motions.
-/

set_option autoImplicit false
namespace Synergetics.Kelvin.Area
open MeasureTheory Set RationalTrig
noncomputable section

def imageCell (p : Point) (f : Point →ₗ[ℝ] Point) : Set Point :=
  (fun x => p + f x) '' unitCell

def squareTotal (p : Point) (f : Point →ₗ[ℝ] Point) : ℝ :=
  ∑ i, ∑ b, ((squareChart i b).transform p f).area

def hexTotal (p : Point) (f : Point →ₗ[ℝ] Point) : ℝ :=
  ∑ b, ∑ c, ∑ d, ((hexChart b c d).transform p f).area

def surface (p : Point) (f : Point →ₗ[ℝ] Point) := squareTotal p f + hexTotal p f

theorem of_columns (f : Point →ₗ[ℝ] Point) : deform (f v) (f w) (f z) = f := by
  apply LinearMap.ext
  intro a
  rw [deform_apply, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  funext i
  fin_cases i <;> simp [v,w,z,Matrix.cons_val_two]

theorem volume_formula (p : Point) (f : Point →ₗ[ℝ] Point) :
    volume.real (imageCell p f) = |triple (f v) (f w) (f z)| * 32 := by
  have h := deformed_measure p (f v) (f w) (f z)
  rw [of_columns] at h
  exact h

theorem det_columns (f : Point →ₗ[ℝ] Point) :
    LinearMap.det f = triple (f v) (f w) (f z) := by
  have h := deform_det (f v) (f w) (f z)
  rw [of_columns] at h
  exact h

private theorem square_cross (y z : Point) :
    cross (z-y) (-z-y) = (2:ℝ) • cross y z := by
  funext j
  fin_cases j <;> simp [cross,Matrix.cons_val_two] <;> ring

theorem square_area (p : Point) (f : Point →ₗ[ℝ] Point) (i : Fin 3) (b : Bool) :
    ((squareChart i b).transform p f).area =
      2 * len (cross (f (![v,w,z] (i+1))) (f (![v,w,z] (i+2)))) := by
  rw [Chart.area_cross]
  simp only [squareChart,Chart.transform,map_sub,map_neg,square_cross,len_smul,
    box_measure 1 (by norm_num)]
  norm_num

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

private theorem hex_cross (a b c : ℝ) (x y z : Point) :
    cross (a • x - c • z) (b • y - c • z) =
      (b*c) • cross y z + (c*a) • cross z x + (a*b) • cross x y := by
  funext j
  fin_cases j <;> simp [cross,Matrix.cons_val_two] <;> ring

theorem hex_area (p : Point) (f : Point →ₗ[ℝ] Point) (b c d : Bool) :
    ((hexChart b c d).transform p f).area = 3 * len (
      (sign c*sign d) • cross (f w) (f z) +
      (sign d*sign b) • cross (f z) (f v) +
      (sign b*sign c) • cross (f v) (f w)) := by
  rw [Chart.area_cross]
  simp only [hexChart, Chart.transform, map_sub, map_smul, hex_cross, hexDomain_measure]

private theorem diag_total (x y z : Point) :
    (∑ b, ∑ c, ∑ d, 3 * len ((sign c*sign d) • x + (sign d*sign b) • y +
      (sign b*sign c) • z)) = 6 * diagonals x y z := by
  have h₁ : -x + -y + z = -(x+y-z) := by abel
  have h₂ : -x + y + -z = -(x-y+z) := by abel
  have h₃ : x + -y + -z = x-y-z := by abel
  simp only [Fintype.sum_bool, sign, Bool.false_eq_true, if_false, if_true,
    neg_mul, mul_neg, neg_neg, one_mul, neg_one_smul, one_smul, h₁, h₂, h₃, len_neg]
  unfold diagonals
  ring

theorem hex_formula (p : Point) (f : Point →ₗ[ℝ] Point) :
    hexTotal p f =
      6 * diagonals (cross (f w) (f z)) (cross (f z) (f v)) (cross (f v) (f w)) := by
  simp only [hexTotal, hex_area]
  exact diag_total _ _ _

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
  have hd : triple (cross (f w) (f z)) (cross (f z) (f v)) (cross (f v) (f w)) = 1 := by
    rw [cofactor_det, ← sq_abs, he, one_pow]
  obtain ⟨ha,hb,hc⟩ := bounds hd
  rw [surface,square_formula,hex_formula,minimum]
  refine ⟨by linarith,by linarith,by linarith,?_,?_⟩
  · intro eq
    exact (cofactor_iff he).mp (hc.mp (by linarith))
  · intro hf
    obtain ⟨a,b⟩ := hf.cofactors.totals
    rw [a,b]
    ring

theorem attained : surface 0 LinearMap.id = minimum := by
  have e : imageCell 0 LinearMap.id = unitCell := by simp [imageCell]
  apply (sharp _ _ (congrArg volume.real e)).2.2.2.mpr
  norm_num [Frame, q, dotProduct, Fin.sum_univ_three, v,w,z,Matrix.cons_val_two]

end
end Synergetics.Kelvin.Area

