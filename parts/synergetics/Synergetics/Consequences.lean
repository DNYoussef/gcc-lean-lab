import Synergetics.Boundary
import Synergetics.Mite
import Mathlib.Analysis.Convex.Measure

/-!
# Connecting the models

A finite enclosing set has at least six distinct unordered pairs. For a
certified dissection into tetrahedra with vertices in the FCC lattice, the whole region
has integral tetravolume. This needs no separate assumption of volume additivity.

The pairs in `enclosing_pairs` are all two-element subsets [Carneiro2018]. There is no test for
adjacency on the boundary. The four-point minimum uses the full affine span of a set whose
convex hull has nonempty ambient interior [Nash2021].

In `dissection_sum`, separation means disjoint ambient interiors. A flat piece can meet
another piece's interior. Replace each compact convex piece by its interior. This loses
only a null set [Kudryashov2022], so finite additivity [Gouezel2025] applies.

The FCC lattice consists of integer triples of even coordinate sum. Its basis determinant has
magnitude two, so dividing the absolute determinant by two gives lattice normalized volume in
dimension three [Bruns2023], Section 2.2. Compare [HaaseEtAl2026], Proposition 4.11 and
Corollary 4.12. In `Lattice.region_whole` the finite dissection is given. Its union need not be
convex. Flat tetrahedra contribute zero in the ambient volume.

References
[Carneiro2018] M. Carneiro, Data.Finset.Powerset, Mathlib, file copyright year, 2018.
[Nash2021] O. Nash, Analysis.Normed.Affine.AddTorsorBases, Mathlib, file copyright year, 2021.
[Kudryashov2022] Y. Kudryashov, Analysis.Convex.Measure, Mathlib, file copyright year, 2022.
[Gouezel2025] S. Gouezel, MeasureTheory.Measure.Real, Mathlib, file copyright year, 2025.
[Bruns2023] W. Bruns, Polytope volume in Normaliz, Sao Paulo Journal of Mathematical Sciences
17, 36-54, 2023, doi:10.1007/s40863-022-00317-9.
[HaaseEtAl2026] C. Haase, B. Nill and A. Paffenholz, A Course on Lattice Polytopes, Course draft
of March 27, 2026.
-/
namespace Synergetics
open MeasureTheory

/-- A finite set whose convex hull encloses an open region in three dimensions has at least four
points and six unordered pairs. -/
theorem enclosing_pairs (s : Finset Point)
    (h : (interior (convexHull ℝ (s : Set Point))).Nonempty) :
    4 ≤ s.card ∧ 6 ≤ (pairs s).card := by
  -- Enumerate the finite set without repetitions so the enclosure bound applies.
  let e := (Fintype.equivFin ↥s).symm
  have hr : Set.range (Subtype.val ∘ e) = (s : Set Point) := by
    rw [e.surjective.range_comp]
    exact Subtype.range_coe
  rw [← hr] at h
  have hc : 4 ≤ s.card := by
    simpa using minimum_in_space _ h
  -- Count all subsets of size two and use monotonicity in the size of the original set.
  exact ⟨hc, by rw [pairs, Finset.card_powersetCard]; exact Nat.choose_le_choose 2 hc⟩

/-- With pairwise disjoint interiors, add the volumes by discarding a null boundary
from each compact convex piece. -/
theorem dissection_sum {ι : Type*} [Fintype ι] {K : Set Point} {f : ι → Set Point}
    (D : Dissection K f) (compact : ∀ i, IsCompact (f i))
    (convex : ∀ i, Convex ℝ (f i)) :
    relativeVolume K = ∑ i, relativeVolume (f i) := by
  -- The convex frontier has measure zero even when the piece has empty interior.
  have hi (i : ι) : interior (f i) =ᵐ[volume] f i :=
    interior_ae_eq_of_null_frontier ((convex i).addHaar_frontier volume)
  have hu : (⋃ i, interior (f i)) =ᵐ[volume] ⋃ i, f i :=
    Filter.EventuallyEq.iUnion hi
  unfold relativeVolume
  rw [← D.cover, ← measureReal_congr hu, ← Finset.sum_div]
  -- The interiors are measurable and pairwise disjoint. Compactness bounds their measures.
  have hu' := measureReal_iUnion_fintype (μ := volume) (f := fun i => interior (f i))
    (fun i j hij => D.separate i j hij) (fun _ => isOpen_interior.measurableSet)
    (fun i => measure_ne_top_of_subset interior_subset (compact i).measure_ne_top)
  rw [hu']
  -- Divide by the common reference volume and restore the closed pieces up to null sets.
  exact congrArg (· / volume.real (hull v w z apex))
    (Finset.sum_congr rfl fun i _ => measureReal_congr (hi i))

/-- An actual region tiled by finitely many FCC tetrahedra has whole tetravolume. -/
theorem Lattice.region_whole {ι : Type*} [Fintype ι] {K : Set Point}
    (a b c d : ι → Lattice.Site)
    (sites : ∀ i, Lattice.fcc (a i) ∧ Lattice.fcc (b i) ∧
      Lattice.fcc (c i) ∧ Lattice.fcc (d i))
    (D : Dissection K (fun i => hull (Lattice.embed (a i)) (Lattice.embed (b i))
      (Lattice.embed (c i)) (Lattice.embed (d i)))) :
    ∃ n : ℕ, relativeVolume K = n := by
  -- Additivity reduces the question about the region to a finite sum over its pieces.
  rw [dissection_sum D (fun _ => hull_compact _ _ _ _) (fun _ => convex_convexHull _ _)]
  apply Lattice.whole_sum
  intro i _
  -- Each FCC determinant is even, so the reference factor of two leaves a natural number.
  rw [hull_relative]
  obtain ⟨ha,hb,hc,hd⟩ := sites i
  exact Lattice.fcc_whole ha hb hc hd

end Synergetics
