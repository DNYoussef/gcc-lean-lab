import Synergetics.Tetravolume
import Mathlib.MeasureTheory.Measure.Real

/-!
# A reusable certificate for a finite dissection

A volume sum alone cannot establish coverage. Once coverage and compactness
are proved, equality in the sum rules out any overlap of interiors.
-/
namespace Synergetics
open MeasureTheory Finset
noncomputable section

def relativeVolume (s : Set Point) : ℝ := volume.real s / volume.real (hull v w z apex)

theorem hull_relative (a b c d : Point) : relativeVolume (hull a b c d) = tv a b c d :=
  (tv_eq_volume_ratio a b c d).symm

/-- A certificate concerns actual closed sets, including their boundaries. -/
structure Dissection {ι : Type*} (whole : Set Point) (parts : ι → Set Point) : Prop where
  cover : (⋃ i, parts i) = whole
  separate : ∀ i j, i ≠ j → Disjoint (interior (parts i)) (interior (parts j))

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
  have hv : volume.real (⋃ k ∈ (univ : Finset ι), parts k) =
      ∑ k ∈ (univ : Finset ι), volume.real (parts k) := by
    simpa only [Finset.mem_univ, Set.iUnion_true, cover] using
      (div_left_inj' unit_measure_pos.ne').mp total.symm
  let s := (univ.erase i).erase j
  have hs : insert i (insert j s) = (univ : Finset ι) := by
    unfold s
    rw [insert_erase (by simp [hij.symm] : j ∈ univ.erase i),
      insert_erase (mem_univ i)]
  have hi : i ∉ insert j s := by simp [s, hij]
  have hj : j ∉ s := by simp [s]
  rw [← hs, sum_insert hi, sum_insert hj, set_biUnion_insert, set_biUnion_insert,
    ← Set.union_assoc] at hv
  have hsub := measureReal_union_le (μ := volume) (parts i ∪ parts j) (⋃ k ∈ s, parts k)
  have hrest := measureReal_biUnion_finset_le (μ := volume) s parts
  have hpair := measureReal_union_add_inter (μ := volume) (s := parts i)
    (compact j).measurableSet (compact i).measure_ne_top (compact j).measure_ne_top
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter, ← Set.not_nonempty_iff_eq_empty]
  intro h
  have hpos : 0 < volume.real (parts i ∩ parts j) :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume h).ne'
      (measure_ne_top_of_subset Set.inter_subset_left (compact i).measure_ne_top)
  linarith

end
end Synergetics
