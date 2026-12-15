import Synergetics.Flags
import Synergetics.Lattice
import Mathlib.Analysis.Convex.Join

/-!
# A, B and the Mite

Claim ids (ledger/status.tsv): syn1_09-C40, syn1_10-C24, syn2_04-C31, explainer_03-C22/C24.
Use the diagonal P(t)=(t,t,t) from the octahedral center P(0) to the
reference tetrahedral center P(1/2). The shared face has center P(1/3).
Reflection in its plane sends P(1/2) to P(1/6).
-/
namespace Synergetics.Mite
open Flags
noncomputable section

def diag (r : ℝ) : Point := fun _ => r
def m : Point := mid v w

/-- The lower A is a flag of the reflected tetrahedron on the same base. -/
def reflectedApex : Point := diag (-1/3)

theorem centers :
    faceCenter v w z = diag (1/3) ∧ center v w z apex = diag (1/2) ∧
    center v w z reflectedApex = diag (1/6) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp only [center, faceCenter, reflectedApex, Pi.smul_apply, Pi.add_apply, smul_eq_mul, diag] <;>
    norm_num [v, w, z, apex, Matrix.cons_val_two]

theorem reflected_regular :
    edgeSq v reflectedApex = 1 ∧ edgeSq w reflectedApex = 1 ∧
    edgeSq z reflectedApex = 1 := by
  norm_num [edgeSq, reflectedApex, v, w, z, diag, Matrix.cons_val_two]

/-- Slice along one edge, keeping the opposite edge fixed. -/
def slice (r s : ℝ) := hull v m (diag r) (diag s)

def whole := slice 0 (1/2)
def B := slice 0 (1/6)
def A₁ := slice (1/6) (1/3)
def A₂ := slice (1/3) (1/2)
def pieces : Fin 3 → Set Point := ![B, A₁, A₂]

theorem identify_A :
    A₁ = chamber v w z reflectedApex ∧ A₂ = chamber v w z apex := by
  obtain ⟨hf, ht, ht'⟩ := centers
  unfold A₁ A₂ slice chamber m
  rw [hf, ht, ht']
  refine ⟨?_, rfl⟩
  rw [hull, hull, Set.pair_comm (diag (1/6)) (diag (1/3))]

theorem slice_volume {r s : ℝ} (h : r ≤ s) :
    relativeVolume (slice r s) = (s-r)/4 := by
  have hd : orient v m (diag r) (diag s) = (s-r)/2 := by
    norm_num [orient, triple, m, mid, v, w, diag, Matrix.cons_val_two]
    ring
  rw [slice, hull_relative, tv, hd, abs_of_nonneg (by linarith : 0 ≤ (s-r)/2)]
  ring

theorem volumes : relativeVolume B = 1/24 ∧ relativeVolume A₁ = 1/24 ∧
    relativeVolume A₂ = 1/24 ∧ relativeVolume whole = 1/8 := by
  unfold B A₁ A₂ whole
  rw [slice_volume (by norm_num : (0:ℝ) ≤ 1/6),
    slice_volume (by norm_num : (1:ℝ)/6 ≤ 1/3),
    slice_volume (by norm_num : (1:ℝ)/3 ≤ 1/2),
    slice_volume (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num

private def diagonalMap : ℝ →ₗ[ℝ] Point where
  toFun := diag
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem diagonal_segment {r s : ℝ} (h : r ≤ s) :
    segment ℝ (diag r) (diag s) = diag '' Set.Icc r s := by
  rw [← segment_eq_Icc h]
  exact (image_segment ℝ diagonalMap.toAffineMap r s).symm

theorem split_slice {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t) :
    slice r s ∪ slice s t = slice r t := by
  unfold slice hull
  rw [← convexJoin_segments, ← convexJoin_segments, ← convexJoin_segments,
    ← convexJoin_union_right, diagonal_segment hrs, diagonal_segment hst,
    diagonal_segment (hrs.trans hst), ← Set.image_union, Set.Icc_union_Icc_eq_Icc hrs hst]

theorem cover : (⋃ i, pieces i) = whole := by
  have hu : (⋃ i, pieces i) = B ∪ A₁ ∪ A₂ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro ((h|h)|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
  rw [hu, B, A₁, A₂, whole, split_slice (by norm_num) (by norm_num),
    split_slice (by norm_num) (by norm_num)]

/-- A proof of geometric dissection, stronger than equality of the four numbers. -/
theorem dissection : Dissection whole pieces := by
  refine certify pieces ?_ cover ?_
  · intro i
    fin_cases i <;> exact hull_compact _ _ _ _
  · rw [Fin.sum_univ_three]
    change relativeVolume B + relativeVolume A₁ + relativeVolume A₂ = relativeVolume whole
    obtain ⟨hb, ha, ha', hm⟩ := volumes
    rw [hb, ha, ha', hm]
    norm_num

/-- Under the eight-Mite convention of §986, the Coupler of §1006.41
cannot simultaneously have tetravolume four at this scale. -/
theorem coupler_check :
    8 * relativeVolume whole = 1 ∧ 8 * relativeVolume whole ≠ 4 := by
  rw [volumes.2.2.2]
  norm_num

end
end Synergetics.Mite
