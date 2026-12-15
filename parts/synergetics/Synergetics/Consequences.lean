import Synergetics.Boundary
import Synergetics.Mite
import Mathlib.Analysis.Convex.Measure

/-!
# Connecting the models

A finite enclosing set has at least six distinct unordered pairs. For a
certified dissection into lattice tetrahedra, the entire region has integral
tetravolume. The latter needs no separate assumption of volume additivity.
-/
namespace Synergetics
open MeasureTheory

theorem enclosing_pairs (s : Finset Point)
    (h : (interior (convexHull ℝ (s : Set Point))).Nonempty) :
    4 ≤ s.card ∧ 6 ≤ (pairs s).card := by
  let e := (Fintype.equivFin ↥s).symm
  have hr : Set.range (Subtype.val ∘ e) = (s : Set Point) := by
    rw [e.surjective.range_comp]
    exact Subtype.range_coe
  rw [← hr] at h
  have hc : 4 ≤ s.card := by
    simpa using minimum_in_space _ h
  exact ⟨hc, by rw [pairs, Finset.card_powersetCard]; exact Nat.choose_le_choose 2 hc⟩

/-- Only the boundaries were allowed to overlap. Convexity makes them null. -/
theorem dissection_sum {ι : Type*} [Fintype ι] {K : Set Point} {f : ι → Set Point}
    (D : Dissection K f) (compact : ∀ i, IsCompact (f i))
    (convex : ∀ i, Convex ℝ (f i)) :
    relativeVolume K = ∑ i, relativeVolume (f i) := by
  have hi (i : ι) : interior (f i) =ᵐ[volume] f i :=
    interior_ae_eq_of_null_frontier ((convex i).addHaar_frontier volume)
  have hu : (⋃ i, interior (f i)) =ᵐ[volume] ⋃ i, f i :=
    Filter.EventuallyEq.iUnion hi
  unfold relativeVolume
  rw [← D.cover, ← measureReal_congr hu, ← Finset.sum_div]
  have hu' := measureReal_iUnion_fintype (μ := volume) (f := fun i => interior (f i))
    (fun i j hij => D.separate i j hij) (fun _ => isOpen_interior.measurableSet)
    (fun i => measure_ne_top_of_subset interior_subset (compact i).measure_ne_top)
  rw [hu']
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
  rw [dissection_sum D (fun _ => hull_compact _ _ _ _) (fun _ => convex_convexHull _ _)]
  apply Lattice.whole_sum
  intro i _
  rw [hull_relative]
  obtain ⟨ha,hb,hc,hd⟩ := sites i
  exact Lattice.fcc_whole ha hb hc hd

end Synergetics
