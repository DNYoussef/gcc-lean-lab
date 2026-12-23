import Synergetics.Flags
import Synergetics.Lattice
import Mathlib.Analysis.Convex.Join

/-!
# A, B and the Mite

Claim ids (ledger/status.tsv): syn1_09-C40, syn1_10-C24, syn2_04-C31, explainer_03-C22/C24.
Use the diagonal P(t)=(t,t,t) from the octahedral center P(0) to the
reference tetrahedral center P(1/2). The shared face has center P(1/3).
Reflection in its plane sends P(1/2) to P(1/6).

Keep one edge fixed. The opposite edge runs along the diagonal. Dividing that edge into three
equal lengths gives three tetrahedra of equal volume by `slice_volume`. The two A pieces are
chambers of regular tetrahedra on opposite sides of the same face. Compare [Fuller1975], Figures
913.01 and 916.01, and [Edmondson1987], Chapter 13, Figures 13-100 and 13-101.

To prove `cover`, join one edge of the tetrahedron to the opposite edge by segments
[Dillies2022]. The diagonal segment corresponds to a closed parameter interval
[BentkampEtAl2019]. The union step uses `Set.Icc_union_Icc_eq_Icc`. Compactness,
coverage and the volume sum give disjoint interiors in `dissection`.
Pieces may share boundary points.

The scale matters in `coupler_check`. Eight copies as in [Fuller1975], section 954.01, have
total relative volume one. [Fuller1979], section 986.431, p. 265, counts sixteen A and eight
B modules. Table 986.440 on p. 268 prints eighteen B modules alongside a total of twenty-four.
The electronic edition gives eight B. Section 1006.41 on p. 369 gives volume four.
The theorem compares numbers at the stated scale. It gives
no construction of a Coupler, space tiling or proof of minimality.

References
[Fuller1975] R. Buckminster Fuller with E. J. Applewhite, Synergetics: Explorations in the
Geometry of Thinking, Macmillan, 1975, isbn:0-02-541870-X.
[Fuller1979] R. Buckminster Fuller with E. J. Applewhite, Synergetics 2: Explorations in the
Geometry of Thinking, Macmillan, 1979, isbn:0-02-541880-7.
[Edmondson1987] Amy C. Edmondson, A Fuller Explanation: The Synergetic Geometry of R.
Buckminster Fuller, Birkhauser Boston, 1987, doi:10.1007/978-1-4684-7485-5.
[BentkampEtAl2019] A. Bentkamp, Y. Kudryashov and Y. Dillies, Analysis.Convex.Segment, Mathlib,
file copyright year, 2019.
[Dillies2022] Y. Dillies, Analysis.Convex.Join, Mathlib, file copyright year, 2022.
-/
namespace Synergetics.Mite
open Flags
noncomputable section

/-- The point whose three coordinates all equal the parameter. -/
def diag (r : ℝ) : Point := fun _ => r
/-- The midpoint of the first two base vertices. -/
def m : Point := mid v w

/-- The lower A is a flag of the reflected tetrahedron on the same base. -/
def reflectedApex : Point := diag (-1/3)

/-- The common face center and the two tetrahedral centers divide the diagonal at the stated
parameters. -/
theorem centers :
    faceCenter v w z = diag (1/3) ∧ center v w z apex = diag (1/2) ∧
    center v w z reflectedApex = diag (1/6) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp only [center, faceCenter, reflectedApex, Pi.smul_apply, Pi.add_apply, smul_eq_mul, diag] <;>
    norm_num [v, w, z, apex, Matrix.cons_val_two]

/-- The three edges joining the reflected apex to the common face have unit normalized squared
length. -/
theorem reflected_regular :
    edgeSq v reflectedApex = 1 ∧ edgeSq w reflectedApex = 1 ∧
    edgeSq z reflectedApex = 1 := by
  norm_num [edgeSq, reflectedApex, v, w, z, diag, Matrix.cons_val_two]

/-- Slice along one edge, keeping the opposite edge fixed. -/
def slice (r s : ℝ) := hull v m (diag r) (diag s)

/-- Take the full interval from the octahedral center to the reference tetrahedral center. -/
def whole := slice 0 (1/2)
/-- The first third of the interval gives the B piece. -/
def B := slice 0 (1/6)
/-- The middle third joins the reflected tetrahedral center to the face center. -/
def A₁ := slice (1/6) (1/3)
/-- The last third joins the face center to the original tetrahedral center. -/
def A₂ := slice (1/3) (1/2)
/-- Index the three closed pieces in order along the diagonal. -/
def pieces : Fin 3 → Set Point := ![B, A₁, A₂]

/-- Identify the two A pieces as flag chambers by comparing their four vertices. -/
theorem identify_A :
    A₁ = chamber v w z reflectedApex ∧ A₂ = chamber v w z apex := by
  -- The two chamber descriptions use the same edge midpoint and face center.
  obtain ⟨hf, ht, ht'⟩ := centers
  unfold A₁ A₂ slice chamber m
  rw [hf, ht, ht']
  refine ⟨?_, rfl⟩
  -- Swap the last two vertices to put the reflected chamber in the desired order.
  rw [hull, hull, Set.pair_comm (diag (1/6)) (diag (1/3))]

/-- For ordered endpoints, the relative volume is a quarter of the parameter difference. Equal
endpoints give zero. -/
theorem slice_volume {r s : ℝ} (h : r ≤ s) :
    relativeVolume (slice r s) = (s-r)/4 := by
  -- The signed determinant is linear in the difference of the endpoints.
  have hd : orient v m (diag r) (diag s) = (s-r)/2 := by
    norm_num [orient, triple, m, mid, v, w, diag, Matrix.cons_val_two]
    ring
  -- The reference determinant is two. Ordering removes the absolute value.
  rw [slice, hull_relative, tv, hd, abs_of_nonneg (by linarith : 0 ≤ (s-r)/2)]
  ring

/-- Each piece has relative volume one twenty-fourth. The whole has volume one eighth. -/
theorem volumes : relativeVolume B = 1/24 ∧ relativeVolume A₁ = 1/24 ∧
    relativeVolume A₂ = 1/24 ∧ relativeVolume whole = 1/8 := by
  unfold B A₁ A₂ whole
  rw [slice_volume (by norm_num : (0:ℝ) ≤ 1/6),
    slice_volume (by norm_num : (1:ℝ)/6 ≤ 1/3),
    slice_volume (by norm_num : (1:ℝ)/3 ≤ 1/2),
    slice_volume (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num

/-- Package the diagonal parametrization as a linear map. -/
private def diagonalMap : ℝ →ₗ[ℝ] Point where
  toFun := diag
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The closed diagonal segment is the image of the ordered parameter interval. -/
theorem diagonal_segment {r s : ℝ} (h : r ≤ s) :
    segment ℝ (diag r) (diag s) = diag '' Set.Icc r s := by
  -- Send the real interval to the diagonal by the affine map underlying the linear map.
  rw [← segment_eq_Icc h]
  exact (image_segment ℝ diagonalMap.toAffineMap r s).symm

/-- For three ordered parameters the adjacent slices cover precisely the combined slice. -/
theorem split_slice {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t) :
    slice r s ∪ slice s t = slice r t := by
  unfold slice hull
  -- Keep the first segment fixed and distribute the convex join over the two diagonal
  -- segments.
  rw [← convexJoin_segments, ← convexJoin_segments, ← convexJoin_segments,
    ← convexJoin_union_right, diagonal_segment hrs, diagonal_segment hst,
    diagonal_segment (hrs.trans hst), ← Set.image_union, Set.Icc_union_Icc_eq_Icc hrs hst]

/-- The three indexed pieces cover the entire Mite, including the cutting faces. -/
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
  -- Combine the first two intervals, then append the third.
  rw [hu, B, A₁, A₂, whole, split_slice (by norm_num) (by norm_num),
    split_slice (by norm_num) (by norm_num)]

/-- A geometric dissection certifies coverage and interior separation as well as the volume sum. -/
theorem dissection : Dissection whole pieces := by
  -- Compactness, exact coverage and equality of total volume suffice for interior separation.
  refine certify pieces ?_ cover ?_
  · intro i
    fin_cases i <;> exact hull_compact _ _ _ _
  · rw [Fin.sum_univ_three]
    change relativeVolume B + relativeVolume A₁ + relativeVolume A₂ = relativeVolume whole
    obtain ⟨hb, ha, ha', hm⟩ := volumes
    rw [hb, ha, ha', hm]
    norm_num

/-- Eight Mites (section 954.01) at this scale have combined tetravolume one. The volume
four in section 1006.41 cannot describe the same number of these pieces at this scale. -/
theorem coupler_check :
    8 * relativeVolume whole = 1 ∧ 8 * relativeVolume whole ≠ 4 := by
  rw [volumes.2.2.2]
  norm_num

end
end Synergetics.Mite
