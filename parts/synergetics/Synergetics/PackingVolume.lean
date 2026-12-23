import Synergetics.PackingE8
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Fundamental cells and sphere volumes

The half-open cells tile the ambient Euclidean space with one center per
translate. Both the cell and ball volumes below are Lebesgue measures.
The quotients are the volume ratios of the exhibited periodic packings.

The packing fraction compares one open ball with one fundamental
cell. A half-open cell assigns even its boundary points to a unique
translate. For E8, `coordinates_iff` recovers the integer coefficients
of a center. Taking floors in this basis then locates the translate
for an arbitrary point. Halving the doubled basis gives determinant
one, so `cell_ratio` is just the volume of one ball.

Compare `fcc_cell_ratio` with [Hales2005], p. 1067, and the E8 value
with [Viazovska2017], p. 992. Their global optimality theorems go
beyond these two volume computations. Here `fcc_ball_volume` and
`ball_volume` apply formulas from VolumeOfBalls in [Mathlib2026].
For the separate spherical code,
`kissing_lower` normalizes the 240 roots as in [Bachoc2010], p. 39.

References
[Hales2005] Thomas C. Hales.
A proof of the Kepler conjecture.
Annals of Mathematics 162, 1065-1185, 2005. doi:10.4007/annals.2005.162.1065

[Viazovska2017] Maryna S. Viazovska.
The sphere packing problem in dimension 8.
Annals of Mathematics 185, 991-1015, 2017. doi:10.4007/annals.2017.185.3.7

[Mathlib2026] The mathlib community.
Mathlib.
Version 4.28.0, revision 8f9d9cff6bd7, 2026.

[Bachoc2010] Christine Bachoc.
Semidefinite programming, harmonic analysis and coding theory.
CIMPA lecture notes, Manila, 2010.
-/

set_option autoImplicit false
namespace Synergetics.Packing

open MeasureTheory Set Lattice
noncomputable section

/-- Pull a coordinate set back into the Euclidean metric. -/
def euclideanCell {n : ℕ} (C : Set (Fin n → ℝ)) : Set (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.measurableEquiv (Fin n)) ⁻¹' C

/-- Passing from coordinates to Euclidean space preserves cell volume. -/
theorem euclideanCell_volume {n : ℕ} (C : Set (Fin n → ℝ)) :
    volume (euclideanCell C) = volume C :=
  (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage_emb
    (EuclideanSpace.measurableEquiv _).measurableEmbedding C

/-- Each point lies in exactly one translate of the half-open face-centered cubic lattice cell. -/
theorem fcc_tiling (x : EuclideanSpace ℝ (Fin 3)) :
    ∃! p : Site, fcc p ∧ x - center p ∈ euclideanCell cell :=
  cell_partition (fun i => x i)

/-- The three-dimensional open ball has volume four thirds pi times the cubed radius. -/
theorem fcc_ball_volume (x : EuclideanSpace ℝ (Fin 3)) :
    volume.real (Metric.ball x radius) = 4 * Real.pi * radius^3 / 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal radius_pos.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

/-- Dividing by the cell volume gives pi over the square root of eighteen. -/
theorem fcc_cell_ratio (x : EuclideanSpace ℝ (Fin 3)) :
    volume.real (Metric.ball x radius) / volume.real (euclideanCell cell) =
      Real.pi / (3 * Real.sqrt 2) := by
  rw [Measure.real, Measure.real, euclideanCell_volume]
  exact fraction_of_ball_volume (fcc_ball_volume x)

namespace E8

/-- Lower triangular basis matrix of the doubled lattice. -/
def doubled : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun i j =>
  if j = 0 then 1
  else if i = 7 then (if j = 7 then 4 else -2)
  else if i = j then 2 else 0

/-- Halving the integer matrix recovers a basis in physical coordinates. -/
def basisMatrix : Matrix (Fin 8) (Fin 8) ℝ := (1/2:ℝ) • doubled

/-- Only the first column, the diagonal and the last row can be nonzero. -/
private theorem lower : doubled.BlockTriangular OrderDual.toDual := by
  intro i j h
  change i < j at h
  have hj : j ≠ 0 := by omega
  have hi : i ≠ 7 := by omega
  simp [doubled,hj,hi,ne_of_lt h]

/-- The eight diagonal entries of the doubled basis multiply to 256. -/
theorem doubled_det : doubled.det = 256 := by
  rw [Matrix.det_of_lowerTriangular _ lower,Fin.prod_univ_eight]
  simp (config := {decide := true}) only [doubled,Matrix.of_apply,ite_true,ite_false]
  norm_num

/-- Halving all eight columns reduces the determinant to one. -/
theorem basis_det : basisMatrix.det = 1 := by
  have hl : basisMatrix.BlockTriangular OrderDual.toDual := by
    intro i j h
    rw [basisMatrix,Matrix.smul_apply,lower h,smul_zero]
  rw [Matrix.det_of_lowerTriangular _ hl,Fin.prod_univ_eight]
  simp (config := {decide := true}) only [basisMatrix,Matrix.smul_apply,smul_eq_mul,
    doubled,Matrix.of_apply,ite_true,ite_false]
  norm_num

/-- Integer coefficients give a lattice point in doubled coordinates. -/
def coordinates (u : V) : V := fun i =>
  if i = 0 then u 0
  else if i = 7 then u 0 - 2*(u 1+u 2+u 3+u 4+u 5+u 6)+4*u 7
  else u 0 + 2*u i

/-- The six middle coefficients cancel in the sum of the eight entries. -/
theorem coordinates_sum (u : V) : ∑ i, coordinates u i = 8*u 0+4*u 7 := by
  rw [Fin.sum_univ_eight]
  simp (config := {decide := true}) only [coordinates,ite_true,ite_false]
  ring

/-- Every integer combination has common parity and sum divisible by four. -/
theorem coordinates_mem (u : V) : member (coordinates u) := by
  constructor
  · intro i
    change coordinates u i % 2 = u 0 % 2
    unfold coordinates
    split_ifs <;> omega
  · rw [coordinates_sum]
    omega

/-- The lattice membership conditions are exactly the integrality
conditions on the coefficients in the displayed basis. -/
theorem coordinates_iff (p : V) : member p ↔ ∃ u, coordinates u = p := by
  constructor
  · intro hp
    -- Recover the middle coefficients by parity and the last from the total sum.
    let u : V := fun i =>
      if i = 0 then p 0
      else if i = 7 then (∑ j, p j)/4 - 2*p 0
      else (p i - p 0)/2
    have h0 : u 0 = p 0 := rfl
    have h7 : u 7 = (∑ j, p j)/4 - 2*p 0 := rfl
    -- Check the first seven coordinates directly.
    have e (i : Fin 8) (hi : i ≠ 7) : coordinates u i = p i := by
      by_cases hz : i = 0
      · subst i
        exact h0
      have h := hp.1 i
      simp only [coordinates, if_neg hi, if_neg hz, h0]
      simp only [u, if_neg hi, if_neg hz]
      omega
    -- Divisibility by four makes the reconstructed total exact.
    have hs : ∑ i, coordinates u i = ∑ i, p i := by
      rw [coordinates_sum,h0,h7]
      have := hp.2
      omega
    -- The last coordinate follows by subtracting the seven known entries.
    refine ⟨u, ?_⟩
    ext i
    by_cases hi : i = 7
    · subst i
      rw [Fin.sum_univ_eight,Fin.sum_univ_eight,e 0 (by decide),e 1 (by decide),
        e 2 (by decide),e 3 (by decide),e 4 (by decide),e 5 (by decide),
        e 6 (by decide)] at hs
      omega
    · exact e i hi
  · rintro ⟨u,rfl⟩
    exact coordinates_mem u

/-- Regard the integer coefficients as real numbers without rescaling. -/
def raw (u : V) : Fin 8 → ℝ := fun i => (u i : ℝ)
/-- Divide each doubled lattice coordinate by two. -/
def physical (p : V) : Fin 8 → ℝ := fun i => (p i : ℝ)/2

/-- The basis map sends the coefficients to the physical point. -/
private theorem linear_coordinates (u : V) :
    basisMatrix.toLin' (raw u) = physical (coordinates u) := by
  rw [Matrix.toLin'_apply]
  ext i
  fin_cases i <;>
    simp (config := {decide := true}) only [basisMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_eight,
      Matrix.smul_apply,smul_eq_mul,doubled,Matrix.of_apply,raw,physical,coordinates,
      Fin.isValue,ite_true,ite_false] <;> push_cast <;> ring

/-- Each coordinate ranges from zero inclusive to one exclusive. -/
def cube : Set (Fin 8 → ℝ) := Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1
/-- The basis map turns the half-open unit cube into a fundamental cell. -/
def domain : Set (Fin 8 → ℝ) := basisMatrix.toLin' '' cube

/-- The only integer shift leaving all coordinates in the cube is the vector of floors. -/
private theorem cube_floor (x : Fin 8 → ℝ) (u : V) :
    x - raw u ∈ cube ↔ (fun i => ⌊x i⌋) = u := by
  simp only [cube,Set.mem_pi,Set.mem_univ,forall_const,Pi.sub_apply,raw,
    ← Int.floor_eq_zero_iff,Int.floor_sub_intCast,sub_eq_zero]
  exact funext_iff.symm

/-- Each real coordinate vector has exactly one lattice translate in the cell. -/
theorem fundamental (x : Fin 8 → ℝ) :
    ∃! p : V, member p ∧ x - physical p ∈ domain := by
  -- Unit determinant makes the basis map invertible.
  have hd : LinearMap.det basisMatrix.toLin' ≠ 0 := by
    rw [LinearMap.det_toLin',basis_det]
    norm_num
  have bij : Function.Bijective basisMatrix.toLin' :=
    (basisMatrix.toLin'.equivOfDetNeZero hd).bijective
  -- Pull the point back to coefficient space and take coordinate floors.
  obtain ⟨y,rfl⟩ := bij.2 x
  let u : V := fun i => ⌊y i⌋
  refine ⟨coordinates u, ⟨coordinates_mem u, y - raw u, (cube_floor y u).mpr rfl, ?_⟩,?_⟩
  · rw [map_sub,linear_coordinates]
  -- Pull any competing translate back along the same map and use uniqueness of floors.
  · rintro p ⟨hp,v,hv,e⟩
    obtain ⟨w,rfl⟩ := (coordinates_iff p).mp hp
    rw [← linear_coordinates,← map_sub] at e
    have he := bij.1 e
    rw [he] at hv
    exact congrArg coordinates ((cube_floor y w).mp hv).symm

/-- The same unique translate exists in Euclidean space. -/
theorem tiling (x : EuclideanSpace ℝ (Fin 8)) :
    ∃! p : V, member p ∧ x - location p ∈ euclideanCell domain := by
  have h (p : V) : (fun i => location p i) = physical p := by
    ext i
    change (1/2 : ℝ) * (p i : ℝ) = (p i : ℝ)/2
    ring
  change ∃! p : V, member p ∧ (fun i => x i) - (fun i => location p i) ∈ domain
  simp only [h]
  exact fundamental (fun i => x i)

/-- The determinant-one basis preserves the unit cube volume. -/
theorem covolume : volume (euclideanCell domain) = 1 := by
  rw [euclideanCell_volume,domain,Measure.addHaar_image_linearMap,
    LinearMap.det_toLin',basis_det,cube,
    Real.volume_pi_Ico (a := fun _ : Fin 8 => 0) (b := fun _ => 1)]
  norm_num

/-- The chosen eight-dimensional ball has volume pi to the fourth over 384. -/
theorem ball_volume (x : EuclideanSpace ℝ (Fin 8)) :
    volume.real (Metric.ball x radius) = Real.pi^4 / 384 := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 8)) = 2*4 := by simp
  rw [Measure.real,InnerProductSpace.volume_ball_of_dim_even hd,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal radius_pos.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi ^ 4 / (Nat.factorial 4:ℝ)),hd]
  rw [pow_mul,radius,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [Nat.factorial]
  ring

/-- Unit covolume makes the ball volume equal to the cell fraction. -/
theorem cell_ratio (x : EuclideanSpace ℝ (Fin 8)) :
    volume.real (Metric.ball x radius) / volume.real (euclideanCell domain) =
      Real.pi^4 / 384 := by
  rw [ball_volume,Measure.real,covolume,ENNReal.toReal_one,div_one]

/-- Normalize a doubled lattice vector by the common length of the roots. -/
def direction (p : V) (i : Fin 8) : ℝ := (p i:ℝ) / Real.sqrt 8

/-- Polarization expresses the dot product through three integer squared norms. -/
theorem direction_dot (p q : V) :
    direction p ⬝ᵥ direction q =
    ((sqNorm p:ℝ) + (sqNorm q:ℝ) - (sqNorm (p-q):ℝ))/16 := by
  simp only [direction,dotProduct,sqNorm,Pi.sub_apply,Int.cast_sum,Int.cast_pow,
    Int.cast_sub,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_mul_div_comm,← pow_two,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
  ring

/-- A root has squared norm eight before normalization and one afterward. -/
theorem direction_unit {p : V} (hp : p ∈ roots) :
    direction p ⬝ᵥ direction p = 1 := by
  rw [direction_dot,(root_iff p |>.mp hp).2,sub_self]
  norm_num [sqNorm]

/-- Distinct roots differ by a nonzero lattice point, so their unit directions have dot product at most
one half. -/
theorem direction_sep {p q : V} (hp : p ∈ roots) (hq : q ∈ roots) (hne : p ≠ q) :
    direction p ⬝ᵥ direction q ≤ 1/2 := by
  obtain ⟨h₁,h₂⟩ := (root_iff p).mp hp
  obtain ⟨h₃,h₄⟩ := (root_iff q).mp hq
  have hs : (8:ℝ) ≤ (sqNorm (p-q):ℝ) := by
    exact_mod_cast norm_minimum (member_sub h₁ h₃) (sub_ne_zero.mpr hne)
  rw [direction_dot,h₂,h₄]
  norm_num
  linarith

/-- An explicit 240-point spherical code with angular separation at least 60°. -/
theorem kissing_lower :
    ∃ p : Fin 240 → Fin 8 → ℝ, (∀ i, p i ⬝ᵥ p i = 1) ∧
      (∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) := by
  let e : Fin 240 ≃ ↥roots :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,roots_count])).symm
  refine ⟨fun i => direction (e i), fun i => direction_unit (e i).property, ?_⟩
  intro i j h
  exact direction_sep (e i).property (e j).property
    (fun he => h (e.injective (Subtype.ext he)))


end E8
end
end Synergetics.Packing
