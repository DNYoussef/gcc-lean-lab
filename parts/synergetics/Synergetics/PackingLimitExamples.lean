import Synergetics.PackingLimit

/-!
# Measured densities of FCC and E₈

The actual occupied fractions in Euclidean balls converge to the
corresponding packing densities. No convexity or symmetry of the chosen
fundamental domain is needed.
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
  have he : LinearMap.det M.toLin' ≠ 0 := by rw [LinearMap.det_toLin']; exact hd
  have hinj : Function.Injective M.toLin' := (M.toLin'.equivOfDetNeZero he).injective
  have hcont := M.toLin'.continuous_of_finiteDimensional
  constructor
  · exact ((hcont.measurableEmbedding hinj).measurableSet_image'
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico)).preimage
      (EuclideanSpace.measurableEquiv (Fin n)).measurable
  let B : Set (Fin n → ℝ) := univ.pi fun _ => Icc (0:ℝ) 1
  have hc : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  refine (((hc.image hcont).image e.continuous).isBounded).subset ?_
  intro y hy
  obtain ⟨v,hv,ev⟩ := hy
  refine ⟨_,⟨v,?_,ev⟩,?_⟩
  · exact fun i hi => Ico_subset_Icc_self (hv i hi)
  · rfl

private theorem as_subtype {ι : Type*} {A B : ι → Prop}
    (he : ∃! i, A i ∧ B i) : ∃! i : {i // A i}, B i.val := by
  obtain ⟨i,⟨a,b⟩,u⟩ := he
  exact ⟨⟨i,a⟩,b,fun j hj => Subtype.ext (u j.val ⟨j.property,hj⟩)⟩

abbrev FCCSite := {p : Site // fcc p}

theorem cell_regular : MeasurableSet (euclideanCell cell) ∧
    Bornology.IsBounded (euclideanCell cell) :=
  parallelotope_regular (M := primitive) (by rw [primitive_det]; norm_num)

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

theorem fcc_density (o : ℝ → Space 3) :
    Tendsto (fun R => coveredFraction (fun p : FCCSite => center p.val) radius (o R) R)
      atTop (𝓝 (Real.pi / (3 * Real.sqrt 2))) := by
  rw [← fcc_cell_ratio 0]
  exact fccModel.fraction_tendsto o

namespace E8
abbrev E8Site := {p : V // member p}

theorem domain_regular : MeasurableSet (euclideanCell domain) ∧
    Bornology.IsBounded (euclideanCell domain) :=
  parallelotope_regular (M := basisMatrix) (by rw [basis_det]; norm_num)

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

theorem density (o : ℝ → Space 8) :
    Tendsto (fun R => coveredFraction (fun p : E8Site => location p.val) radius (o R) R)
      atTop (𝓝 (Real.pi^4 / 384)) := by
  rw [← cell_ratio 0]
  exact model.fraction_tendsto o

end E8
end Synergetics.Packing
end
