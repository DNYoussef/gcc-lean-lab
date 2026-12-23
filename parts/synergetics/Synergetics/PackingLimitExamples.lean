import Synergetics.PackingLimit

/-!
# Measured densities of FCC and E₈

The actual occupied fractions in Euclidean balls converge to the
corresponding packing densities. No convexity or symmetry of the chosen
fundamental domain is needed.

The half-open faces of each fundamental cell assign every
point to just one site. The image of the closed cube supplies
a compact bound. These facts put both examples under the same
moving-center limit in PackingLimit.

For the numerical values of `fcc_density` and `density` see
[Hales2005], p. 1067, and [Viazovska2017], p. 992. This file
computes the limits of the covered fractions for the two displayed packings.
The published optimality theorems have a wider scope.

References
[Hales2005] Thomas C. Hales.
A proof of the Kepler conjecture.
Annals of Mathematics 162, 1065-1185, 2005. doi:10.4007/annals.2005.162.1065

[Viazovska2017] Maryna S. Viazovska.
The sphere packing problem in dimension 8.
Annals of Mathematics 185, 991-1015, 2017. doi:10.4007/annals.2017.185.3.7
-/
set_option autoImplicit false
noncomputable section
namespace Synergetics.Packing
open Lattice MeasureTheory Set Filter Topology

/-- Half-open parallelotopes are measurable and bounded in Euclidean
coordinates. The image of the closed cube gives a compact enclosure. -/
theorem parallelotope_regular {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hd : M.det ≠ 0) :
    let C := euclideanCell (M.toLin' '' (univ.pi fun _ => Ico (0:ℝ) 1))
    MeasurableSet C ∧ Bornology.IsBounded C := by
  -- A nonzero determinant gives an injective linear map for the measurable image.
  have he : LinearMap.det M.toLin' ≠ 0 := by rw [LinearMap.det_toLin']; exact hd
  have hinj : Function.Injective M.toLin' := (M.toLin'.equivOfDetNeZero he).injective
  have hcont := M.toLin'.continuous_of_finiteDimensional
  constructor
  · exact ((hcont.measurableEmbedding hinj).measurableSet_image'
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico)).preimage
      (EuclideanSpace.measurableEquiv (Fin n)).measurable
  -- Bound the half-open image inside the compact image of the closed cube.
  let B : Set (Fin n → ℝ) := univ.pi fun _ => Icc (0:ℝ) 1
  have hc : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  refine (((hc.image hcont).image e.continuous).isBounded).subset ?_
  intro y hy
  obtain ⟨v,hv,ev⟩ := hy
  refine ⟨_,⟨v,?_,ev⟩,?_⟩
  · exact fun i hi => Ico_subset_Icc_self (hv i hi)
  · rfl

/-- Convert a unique witness of two conditions into a unique member of the first subtype satisfying the
second. -/
private theorem as_subtype {ι : Type*} {A B : ι → Prop}
    (he : ∃! i, A i ∧ B i) : ∃! i : {i // A i}, B i.val := by
  obtain ⟨i,⟨a,b⟩,u⟩ := he
  exact ⟨⟨i,a⟩,b,fun j hj => Subtype.ext (u j.val ⟨j.property,hj⟩)⟩

/-- An integer site satisfying the face-centered cubic lattice predicate. -/
abbrev FCCSite := {p : Site // fcc p}

/-- The primitive FCC matrix gives a measurable bounded cell. -/
theorem cell_regular : MeasurableSet (euclideanCell cell) ∧
    Bornology.IsBounded (euclideanCell cell) :=
  parallelotope_regular (M := primitive) (by rw [primitive_det]; norm_num)

/-- Use the FCC tiling and separated balls to instantiate the general cell model. -/
def fccModel : CellPacking FCCSite 3 where
  x p := center p.val
  r := radius
  r_pos := radius_pos
  disjoint i j h := fcc_packing i.property j.property (fun e => h (Subtype.ext e))
  C := euclideanCell cell
  measurable := cell_regular.1
  bounded := cell_regular.2
  positive := by rw [Measure.real,euclideanCell_volume,cell_volume]; norm_num
  tile y := as_subtype (fcc_tiling y)

/-- The FCC covered fraction tends to pi divided by the square root of eighteen for any moving center.
-/
theorem fcc_density (o : ℝ → Space 3) :
    Tendsto (fun R => coveredFraction (fun p : FCCSite => center p.val) radius (o R) R)
      atTop (𝓝 (Real.pi / (3 * Real.sqrt 2))) := by
  -- Replace the target constant by the known FCC cell ratio.
  rw [← fcc_cell_ratio 0]
  exact fccModel.fraction_tendsto o

namespace E8
/-- A site satisfying the E8 membership predicate. -/
abbrev E8Site := {p : V // member p}

/-- The E8 basis gives a measurable bounded fundamental domain. -/
theorem domain_regular : MeasurableSet (euclideanCell domain) ∧
    Bornology.IsBounded (euclideanCell domain) :=
  parallelotope_regular (M := basisMatrix) (by rw [basis_det]; norm_num)

/-- Package the E8 separation, unit covolume and unique tiling as a cell packing. -/
def model : CellPacking E8Site 8 where
  x p := location p.val
  r := radius
  r_pos := radius_pos
  disjoint i j h := packing i.property j.property (fun e => h (Subtype.ext e))
  C := euclideanCell domain
  measurable := domain_regular.1
  bounded := domain_regular.2
  positive := by rw [Measure.real,covolume]; norm_num
  tile y := as_subtype (tiling y)

/-- For every moving center the E8 covered fraction tends to pi to the fourth divided by 384. -/
theorem density (o : ℝ → Space 8) :
    Tendsto (fun R => coveredFraction (fun p : E8Site => location p.val) radius (o R) R)
      atTop (𝓝 (Real.pi^4 / 384)) := by
  -- Replace the E8 target by its ball-to-domain ratio.
  rw [← cell_ratio 0]
  exact model.fraction_tendsto o

end E8
end Synergetics.Packing
end
