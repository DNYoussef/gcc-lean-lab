import Synergetics.Tetravolume
import Mathlib.MeasureTheory.Measure.Real

/-!
# A reusable certificate for a finite dissection

A volume sum alone cannot establish coverage. Once coverage and compactness
are proved, equality in the sum rules out any overlap of interiors.

If two pieces shared an open region, their volume sum would count
it twice. In `certify` the pieces are compact, so each is measurable
and has finite volume. The proof sets aside an arbitrary pair before
bounding the union of all remaining pieces.

The two-set identity comes from [Mathlib2026], MeasureTheory,
Measure/Real.lean, line 244. The positive volume of a set with
nonempty interior comes from Measure/OpenPos.lean, line 60.
The certificate permits common boundary points.

References
[Mathlib2026] The mathlib community.
Mathlib.
Version 4.28.0, revision 8f9d9cff6bd7, 2026.
-/
namespace Synergetics
open MeasureTheory Finset
noncomputable section

/-- Measure a set in units of the volume of the reference tetrahedron. -/
def relativeVolume (s : Set Point) : ℝ := volume.real s / volume.real (hull v w z apex)

/-- For a tetrahedral hull this volume ratio equals the determinant formula. -/
theorem hull_relative (a b c d : Point) : relativeVolume (hull a b c d) = tv a b c d :=
  (tv_eq_volume_ratio a b c d).symm

/-- A cover by sets with pairwise disjoint interiors. Coverage is equality of the actual
sets, including any boundary points they contain. The compactness assumption belongs to
`certify`. -/
structure Dissection {ι : Type*} (whole : Set Point) (parts : ι → Set Point) : Prop where
  cover : (⋃ i, parts i) = whole
  separate : ∀ i j, i ≠ j → Disjoint (interior (parts i)) (interior (parts j))

/-- For a finite compact cover, an exact sum of relative volumes forces disjoint interiors. -/
theorem certify {ι : Type*} [Fintype ι] {whole : Set Point} (parts : ι → Set Point)
    (compact : ∀ i, IsCompact (parts i))
    (cover : (⋃ i, parts i) = whole)
    (total : ∑ i, relativeVolume (parts i) = relativeVolume whole) :
    Dissection whole parts := by
  classical
  refine ⟨cover, ?_⟩
  intro i j hij
  unfold relativeVolume at total
  rw [← Finset.sum_div] at total
  -- Cancel the common positive denominator.
  have hv : volume.real (⋃ k ∈ (univ : Finset ι), parts k) =
      ∑ k ∈ (univ : Finset ι), volume.real (parts k) := by
    simpa only [Finset.mem_univ, Set.iUnion_true, cover] using
      (div_left_inj' unit_measure_pos.ne').mp total.symm
  -- Remove the two chosen indices to isolate their possible overlap.
  let s := (univ.erase i).erase j
  have hs : insert i (insert j s) = (univ : Finset ι) := by
    unfold s
    rw [insert_erase (by simp [hij.symm] : j ∈ univ.erase i),
      insert_erase (mem_univ i)]
  have hi : i ∉ insert j s := by simp [s, hij]
  have hj : j ∉ s := by simp [s]
  rw [← hs, sum_insert hi, sum_insert hj, set_biUnion_insert, set_biUnion_insert,
    ← Set.union_assoc] at hv
  -- Bound the remainder by its volume sum and keep the exact identity for the pair.
  have hsub := measureReal_union_le (μ := volume) (parts i ∪ parts j) (⋃ k ∈ s, parts k)
  have hrest := measureReal_biUnion_finset_le (μ := volume) s parts
  have hpair := measureReal_union_add_inter (μ := volume) (s := parts i)
    (compact j).measurableSet (compact i).measure_ne_top (compact j).measure_ne_top
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter, ← Set.not_nonempty_iff_eq_empty]
  intro h
  -- A common interior point would make the intersection volume strictly positive.
  have hpos : 0 < volume.real (parts i ∩ parts j) :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume h).ne'
      (measure_ne_top_of_subset Set.inter_subset_left (compact i).measure_ne_top)
  linarith

end
end Synergetics
