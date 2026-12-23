import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Minimum enclosure
Claim ids (ledger/status.tsv): syn1_03-C5, syn1_13-C27, syn1_18-C3, syn2_03-C9.

We test the convex hull for nonempty ambient interior. This excludes a flat
collection of four points. The dimension argument works in every dimension.

Four points can lie in one plane. Their convex hull may have area,
but it contains no open ball in three dimensions. This explains the
choice of ambient interior in `encloses`. Compare the fourth point
off the plane in [Fuller1997], section 1011.10, digital p. 1235.

By the affine span and dimension lemmas in [Mathlib2026],
`minimum_enclosure` needs at least one more point than the ambient
dimension. With exactly that many points, `simplex_encloses_iff`
asks whether the points are affinely independent. The explicit
`reference_encloses` shows the bound is sharp in dimension three.
The criterion uses convexity and places no condition on edge lengths.

References
[Fuller1997] R. Buckminster Fuller with E. J. Applewhite.
Synergetics: Explorations in the Geometry of Thinking.
Estate of R. Buckminster Fuller, electronic edition, 1997.

[Mathlib2026] The mathlib community.
Mathlib.
Version 4.28.0, revision 8f9d9cff6bd7, 2026.
-/
namespace Synergetics

/-- A point with three real coordinates. -/
abbrev Point := Fin 3 → ℝ

/-- The convex hull contains an open ball in the full ambient space. -/
def encloses {d n : ℕ} (p : Fin n → Fin d → ℝ) : Prop :=
  (interior (convexHull ℝ (Set.range p))).Nonempty

/-- Enclosing an open set in dimension d requires at least d+1 indexed points. -/
theorem minimum_enclosure {d n : ℕ} (p : Fin n → Fin d → ℝ)
    (h : encloses p) : d + 1 ≤ n := by
  -- An open set forces the affine span to fill the space and the family to be nonempty.
  have hs := affineSpan_eq_top_of_nonempty_interior h
  haveI : Nonempty (Fin n) := Fintype.card_pos_iff.mp
    (AffineSubspace.card_pos_of_affineSpan_eq_top ℝ _ _ hs)
  -- Use one point as the origin. Differences from it span at most n-1 dimensions.
  have hv := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ hs
  have hdim := finrank_vectorSpan_range_add_one_le ℝ p
  rw [hv, finrank_top, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hdim
  exact hdim

/-- Any enclosing family in three dimensions has at least four members. -/
theorem minimum_in_space {n : ℕ} (p : Fin n → Point) (h : encloses p) : 4 ≤ n :=
  minimum_enclosure p h

/-- At the minimum size, enclosure is equivalent to affine independence. -/
theorem simplex_encloses_iff {d : ℕ} (p : Fin (d+1) → Fin d → ℝ) :
    encloses p ↔ AffineIndependent ℝ p := by
  unfold encloses
  -- Replace the interior test by full affine span.
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  constructor
  -- A spanning family at the minimum size has exactly the rank required for independence.
  · intro hs
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ p (Fintype.card_fin (d+1)),
      AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ hs,
      finrank_top, Module.finrank_pi, Fintype.card_fin]
  -- Conversely an independent family of this size fills the ambient space.
  · intro hi
    exact hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_pi])

/-- Reference sites in the odd-sum translate of the face-centered cubic lattice. -/
def v : Point := ![1, 0, 0]
/-- The unit point on the second coordinate axis. -/
def w : Point := ![0, 1, 0]
/-- The unit point on the third coordinate axis. -/
def z : Point := ![0, 0, 1]
/-- The corner with three unit coordinates lies off the plane of the axis points. -/
def apex : Point := ![1, 1, 1]
/-- The three unit axis points and the opposite corner form the test family. -/
def reference : Fin 4 → Point := ![v, w, z, apex]

/-- Attainment of the lower bound, proved independently of the volume formula. -/
theorem reference_encloses : encloses reference := by
  -- Test an affine relation whose coefficients sum to zero.
  rw [simplex_encloses_iff, affineIndependent_iff_of_fintype]
  intro a hsum hvec i
  rw [Finset.weightedVSub_eq_linear_combination _ hsum, Fin.sum_univ_four] at hvec
  rw [Fin.sum_univ_four] at hsum
  -- Each coordinate pairs one axis coefficient with the coefficient at the apex.
  have h0 := congrFun hvec 0
  have h1 := congrFun hvec 1
  have h2 := congrFun hvec 2
  change a 0 * 1 + a 1 * 0 + a 2 * 0 + a 3 * 1 = 0 at h0
  change a 0 * 0 + a 1 * 1 + a 2 * 0 + a 3 * 1 = 0 at h1
  change a 0 * 0 + a 1 * 0 + a 2 * 1 + a 3 * 1 = 0 at h2
  -- Those pairs and the zero sum force all four coefficients to vanish.
  fin_cases i
  · change a 0 = 0
    linarith
  · change a 1 = 0
    linarith
  · change a 2 = 0
    linarith
  · change a 3 = 0
    linarith

/-- Convex hull of the four supplied points, allowing degeneracy. -/
def hull (a b c d : Point) : Set Point := convexHull ℝ {a, b, c, d}

/-- Passing from four indexed entries to a set drops any repetitions. -/
theorem range_four (a b c d : Point) :
    Set.range ![a, b, c, d] = ({a, b, c, d} : Set Point) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  -- Inspect each index to recover a member of the set.
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  -- In the other direction choose the matching index for each displayed point.
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

/-- The hull of the four displayed sites contains an open ball. -/
theorem reference_interior : (interior (hull v w z apex)).Nonempty := by
  have h := reference_encloses
  rwa [encloses, reference, range_four] at h

end Synergetics
