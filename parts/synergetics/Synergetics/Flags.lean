import Synergetics.Dissection
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Barycentric subdivision into 24 parts

Claim ids (ledger/status.tsv): syn1_01-C5, syn1_09-C40, syn1_10-C7 and syn2_01-C16.
An ordering selects a vertex, its incident edge, an incident face and the
whole tetrahedron. The four centers form one chamber. For a regular parent
these are Fuller's A modules. For an arbitrary parent we prove equality of
volumes, without requiring congruence.

In [Fuller1975], Fig. 913.01 C, the four points of `chamber`
are labeled C, D, F and E in that order. The regular case gives
`unit_part`. For an arbitrary tetrahedron see [ZhouEtAl2019],
Fig. 2b and the paragraph after Property 1.

In `cover`, sort a point's weights from largest to smallest.
The successive drops, multiplied by the sizes of the nested faces,
give its weights in a chamber. Compare the ordered weights in [Wilkins2011], Section 3.
Then `subdivision` combines coverage with the volume sum to
separate interiors in the ambient space. There are always 24 orders. With repeated or
coplanar points the chambers have zero three-dimensional volume. Distinct labels can
give overlapping relative interiors, even coincident regions.

References
[ZhouEtAl2019] Bo Zhou, Yi-Jen Chiang and Cong Wang.
Efficient Local Statistical Analysis via Point-Wise Histograms in Tetrahedral Meshes and
Curvilinear Grids.
IEEE Transactions on Visualization and Computer Graphics 25 (2), 1392-1406, 2019.
doi:10.1109/TVCG.2018.2796555

[Wilkins2011] D. R. Wilkins.
Module MA3428: Algebraic Topology II, Part II.
Hilary Term course notes, 2011.

[Fuller1975] R. Buckminster Fuller with E. J. Applewhite.
Synergetics: Explorations in the Geometry of Thinking.
Macmillan, 1975. isbn:0-02-541870-X
-/
namespace Synergetics.Flags
noncomputable section

/-- Four labeled points, allowing repetitions and affine dependence. -/
abbrev Frame := Fin 4 → Point
/-- A permutation specifying the order in which the four labels enter the flag. -/
abbrev Order4 := Equiv.Perm (Fin 4)

/-- The midpoint of the first edge. -/
def mid (a b : Point) := (1/2 : ℝ) • (a+b)
/-- The mean of the three face vertices. -/
def faceCenter (a b c : Point) := (1/3 : ℝ) • (a+b+c)
/-- The mean of the four vertex positions. -/
def center (a b c d : Point) := (1/4 : ℝ) • (a+b+c+d)

/-- The convex hull of all four labeled points. -/
def region (p : Frame) := convexHull ℝ (Set.range p)

/-- Join the centers of the nested vertex, edge, face and full tetrahedron by convex hull. -/
def chamber (a b c d : Point) :=
  hull a (mid a b) (faceCenter a b c) (center a b c d)

/-- Build the chamber after placing the labels in the selected order. -/
def part (p : Frame) (σ : Order4) :=
  chamber (p (σ 0)) (p (σ 1)) (p (σ 2)) (p (σ 3))

/-- There are twenty-four orders of the four labels. -/
theorem flags_count : Fintype.card Order4 = 24 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

/-- Write the same region as a hull of four explicit points. -/
theorem region_eq (p : Frame) : region p = hull (p 0) (p 1) (p 2) (p 3) := by
  have hp : ![p 0,p 1,p 2,p 3] = p := by funext i; fin_cases i <;> rfl
  rw [hull, ← range_four, hp]
  rfl

/-- A permutation leaves the parent hull unchanged. -/
theorem reorder (p : Frame) (σ : Order4) :
    hull (p (σ 0)) (p (σ 1)) (p (σ 2)) (p (σ 3)) = region p := by
  change hull ((p ∘ σ) 0) ((p ∘ σ) 1) ((p ∘ σ) 2) ((p ∘ σ) 3) = _
  rw [← region_eq, region, σ.surjective.range_comp]
  rfl

/-- The determinant calculation works with signed volumes as well. -/
theorem chamber_orient (a b c d : Point) :
    orient a (mid a b) (faceCenter a b c) (center a b c d) = orient a b c d / 24 := by
  -- The three successive means contribute factors of one half, one third and one quarter.
  simp only [orient, triple, mid, faceCenter, center, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- One chamber has one twenty-fourth of the parent volume in reference units. -/
theorem chamber_volume (a b c d : Point) :
    relativeVolume (chamber a b c d) = tv a b c d / 24 := by
  rw [chamber, hull_relative, tv, chamber_orient, abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 24), tv]
  ring

/-- Every label order gives the same fraction of the parent volume. -/
theorem equal_parts (p : Frame) (σ : Order4) :
    relativeVolume (part p σ) = relativeVolume (region p) / 24 := by
  rw [part, chamber_volume, ← hull_relative, reorder]

/-- Any convex combination of the four points belongs to their hull. -/
theorem mix_mem (a b c d : Point) (r s t u : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (h : r+s+t+u = 1) :
    r • a + s • b + t • c + u • d ∈ hull a b c d := by
  rw [hull, ← range_four, convexHull_range_eq_exists_affineCombination]
  have hsum : ∑ i, (![r,s,t,u] : Fin 4 → ℝ) i = 1 := by rw [Fin.sum_univ_four]; exact h
  -- Use the full set of four labels for the affine combination.
  refine ⟨Finset.univ, ![r,s,t,u], ?_, hsum, ?_⟩
  · intro i _
    fin_cases i
    · exact hr
    · exact hs
    · exact ht
    · exact hu
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum, Fin.sum_univ_four]
    rfl

/-- All four chamber vertices lie in the parent hull, hence so does their convex hull. -/
theorem chamber_subset (a b c d : Point) :
    chamber a b c d ⊆ hull a b c d := by
  apply convexHull_min _ (convex_convexHull ℝ _)
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  -- Express each new center by equal weights on the corresponding face.
  rcases hx with rfl | rfl | rfl | rfl
  · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
  · convert mix_mem a b c d (1/2) (1/2) 0 0 (by norm_num) (by norm_num)
      le_rfl le_rfl (by norm_num) using 1
    simp [mid, smul_add]
  · convert mix_mem a b c d (1/3) (1/3) (1/3) 0 (by norm_num) (by norm_num)
      (by norm_num) le_rfl (by norm_num) using 1
    simp [faceCenter, smul_add]
  · convert mix_mem a b c d (1/4) (1/4) (1/4) (1/4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) using 1
    simp [center, smul_add]

/-- Extend a convex combination by zero on unused labels. -/
theorem weights {p : Frame} {x : Point} (hx : x ∈ region p) :
    ∃ a : Fin 4 → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧ ∑ i, a i • p i = x := by
  rw [region, convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, f, hf, hs, he⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at he
  -- Keep the original coefficients on the chosen support and assign zero elsewhere.
  refine ⟨fun i => if i ∈ s then f i else 0, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact hf _ ‹_›
    · exact le_rfl
  · rw [Finset.sum_ite_mem, Finset.univ_inter, hs]
  · simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, he]

/-- When the weights decrease along the flag, take consecutive differences. -/
theorem sorted_mem (a b c d : Point) (r s t u : ℝ)
    (h₁ : s ≤ r) (h₂ : t ≤ s) (h₃ : u ≤ t) (hu : 0 ≤ u) (h : r+s+t+u = 1) :
    r • a + s • b + t • c + u • d ∈ chamber a b c d := by
  -- The differences are nonnegative in this order. Multiplying by face sizes undoes the averaging.
  convert mix_mem a (mid a b) (faceCenter a b c) (center a b c d)
    (r-s) (2*(s-t)) (3*(t-u)) (4*u) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) using 1
  ext i
  simp only [mid, faceCenter, center, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Sorting the negative weights selects a chamber containing the point.
Ties can place a point on more than one boundary. -/
theorem cover (p : Frame) : (⋃ σ, part p σ) = region p := by
  apply Set.Subset.antisymm
  · apply Set.iUnion_subset
    intro σ
    rw [← reorder p σ]
    exact chamber_subset _ _ _ _
  · intro x hx
    -- Start with any convex representation of the given point.
    obtain ⟨a, ha, hsum, he⟩ := weights hx
    let σ := Tuple.sort (fun i => -a i)
    have hsort : Antitone (a ∘ σ) := by
      intro i j hij
      exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun k => -a k) hij)
    -- Apply the same permutation to the weight sum and the point representation.
    rw [← Equiv.sum_comp σ a, Fin.sum_univ_four] at hsum
    rw [← Equiv.sum_comp σ (fun i => a i • p i), Fin.sum_univ_four] at he
    refine Set.mem_iUnion.mpr ⟨σ, ?_⟩
    rw [← he]
    exact sorted_mem _ _ _ _ _ _ _ _ (hsort (by decide : (0:Fin 4) ≤ 1))
      (hsort (by decide : (1:Fin 4) ≤ 2)) (hsort (by decide : (2:Fin 4) ≤ 3)) (ha _) hsum

/-- Actual geometric subdivision, including the no-overlap condition for interiors. -/
theorem subdivision (p : Frame) : Dissection (region p) (part p) := by
  refine certify (part p) (fun _ => hull_compact _ _ _ _) (cover p) ?_
  -- Add the equal volumes over all orders to obtain the separation certificate.
  simp only [equal_parts, Finset.sum_const, Finset.card_univ, flags_count, nsmul_eq_mul]
  norm_num
  ring

/-- Each chamber of the regular reference tetrahedron has volume one twenty-fourth. -/
theorem unit_part (σ : Order4) : relativeVolume (part reference σ) = 1/24 := by
  rw [equal_parts, region_eq, hull_relative]
  change tv v w z apex / 24 = _
  rw [reference_tv]

end
end Synergetics.Flags
