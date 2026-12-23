import Synergetics.Relations
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Boundary counts and angular deficit

Claim ids (ledger/status.tsv): syn1_02-C8 to C10, C21, C23, syn1_18-C3, syn2_03-C9,
syn2_04-C19, explainer_02-C5. Euler characteristic two is explicit.
These are combinatorial statements. No embedding or rigidity is inferred.

The angle deficit and divisibility by 720 degrees are different claims.
Compare sections 224.01, 224.081 and 224.082 of [Fuller1975]. The first
two give the deficit equation. The last asks for divisibility of the
angle sum itself. The distinction survives even for triangles.

Glue two triangular pyramids along a common base and discard the joined
faces. Five vertices, nine edges and six remaining triangles give Euler
characteristic two. Their angle sum is 1080 degrees, still 720 degrees
short of five full turns. The sum is one and a half times 720 degrees.
This witnesses the parity obstruction below. The Lean object is the list
of vertex triples represented as a finite set. The proof checks incidence
on that set and needs no coordinates.

References
[Fuller1975] R. Buckminster Fuller with E. J. Applewhite.
Synergetics: Explorations in the Geometry of Thinking.
Macmillan, 1975. isbn:0-02-541870-X
-/
namespace Synergetics
open Finset

/-- The Euler and minimum-incidence hypotheses for a polyhedral sphere. -/
theorem polyhedral_bounds {V E F : ℕ} (euler : V + F = E + 2)
    (vertices : 3 * V ≤ 2 * E) (faces : 3 * F ≤ 2 * E) :
    4 ≤ V ∧ 6 ≤ E ∧ 4 ≤ F := by omega

/-- Euler characteristic two is equivalent to the 720 degree deficit, given
the planar face angle accounting identity S + 360 F = 360 E. -/
theorem deficit_iff_euler {V E F S : ℕ} (angles : S + 360 * F = 360 * E) :
    S + 720 = 360 * V ↔ V + F = E + 2 := by omega

/-- For polygons, derive the required identity by summing their side counts. -/
theorem polygon_deficit {ι : Type*} (faces : Finset ι) (sides : ι → ℕ)
    {V E : ℕ} (hmin : ∀ f ∈ faces, 3 ≤ sides f)
    (inc : ∑ f ∈ faces, sides f = 2 * E)
    (euler : V + faces.card = E + 2) :
    (∑ f ∈ faces, 180 * (sides f - 2)) + 720 = 360 * V := by
  apply (deficit_iff_euler (E := E) (F := faces.card) _).mpr euler
  calc
    _ = ∑ f ∈ faces, (180 * (sides f - 2) + 360) := by
      simp [sum_add_distrib, mul_comm]
    _ = ∑ f ∈ faces, 180 * sides f := by
      apply sum_congr rfl
      intro f hf
      have := hmin f hf
      omega
    _ = 360 * E := by rw [← mul_sum, inc]; omega

namespace Boundary
variable {α : Type*} [DecidableEq α]

/-- Collect all pairs from the faces. A nontriangular face would contribute its diagonals too. -/
def edges (fs : Finset (Finset α)) : Finset (Finset α) := fs.biUnion pairs
/-- Collect the labels used at least once. This omits any unused elements of the ambient type. -/
def vertices (fs : Finset (Finset α)) : Finset α := fs.biUnion id

/-- Each listed face is triangular, and each induced edge has exactly two faces. -/
def closedTriangles (fs : Finset (Finset α)) : Prop :=
  (∀ f ∈ fs, f.card = 3) ∧
  (∀ e ∈ edges fs, (fs.filter fun f => e ∈ pairs f).card = 2)

/-- Count face-edge incidences in the two orders. -/
theorem double_count (fs : Finset (Finset α)) (h : closedTriangles fs) :
    3 * fs.card = 2 * (edges fs).card := by
  have row (f : Finset α) (hf : f ∈ fs) :
      (∑ e ∈ edges fs, if e ∈ pairs f then 1 else 0 : ℕ) = 3 := by
    have hs : pairs f ⊆ edges fs := fun e he => mem_biUnion.mpr ⟨f, hf, he⟩
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hs, pair_count, h.1 f hf]
    rfl
  calc
    3 * fs.card = ∑ _f ∈ fs, 3 := by simp [mul_comm]
    _ = ∑ f ∈ fs, ∑ e ∈ edges fs, if e ∈ pairs f then 1 else 0 :=
      sum_congr rfl fun f hf => (row f hf).symm
    _ = ∑ _e ∈ edges fs, 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun e he => ?_
      rw [sum_boole, h.2 e he]
      rfl
    _ = 2 * (edges fs).card := by simp [mul_comm]

/-- Use incidence and Euler characteristic two. Subtract two before scaling. -/
theorem nonpolar_counts {fs : Finset (Finset α)} (h : closedTriangles fs)
    (euler : (vertices fs).card + fs.card = (edges fs).card + 2) :
    fs.card = 2 * ((vertices fs).card - 2) ∧
    (edges fs).card = 3 * ((vertices fs).card - 2) := by
  have := double_count fs h
  omega

/-- All three divisibilities hold precisely under the same parity condition. -/
theorem divisibility {V E F : ℕ} (euler : V + F = E + 2) (inc : 3 * F = 2 * E) :
    (4 ∣ F ↔ 2 ∣ V) ∧ (6 ∣ E ↔ 2 ∣ V) ∧ (720 ∣ 180 * F ↔ 2 ∣ V) := by omega

/-- The four triples on four labels, with each label omitted exactly once. -/
def tetraFaces : Finset (Finset (Fin 4)) := univ.powersetCard 3

/-- Every pair occurs on the tetrahedral boundary. The twelve incidences count each edge twice. -/
theorem tetra_counts :
    (vertices tetraFaces).card = 4 ∧
    edges tetraFaces = pairs univ ∧ (edges tetraFaces).card = 6 ∧
    tetraFaces.card = 4 ∧ 3 * tetraFaces.card = 12 := by decide

/-- Check the three vertices per face and two incident faces per edge by enumeration. -/
theorem tetra_closed : closedTriangles tetraFaces := by
  unfold closedTriangles
  decide

/-- Two disjoint edges span four vertices. Filter unordered edge pairs by this condition. -/
theorem opposite_edge_pairs :
    ((pairs (edges tetraFaces)).filter fun p => (p.biUnion id).card = 4).card = 3 := by
  decide

/-- The tetrahedron already rules out subtracting two after either multiplication. -/
theorem misplaced_parentheses :
    tetraFaces.card ≠ 2 * (vertices tetraFaces).card - 2 ∧
    (edges tetraFaces).card ≠ 3 * (vertices tetraFaces).card - 2 := by decide

/-- Equator 0,1,2 and poles 3,4. There is no face across the equator. -/
def bipyramid : Finset (Finset (Fin 5)) :=
  {{0,1,3}, {1,2,3}, {2,0,3}, {0,1,4}, {1,2,4}, {2,0,4}}

/-- Every equatorial edge occurs once with each pole. The other edges also occur twice. -/
theorem bipyramid_closed : closedTriangles bipyramid := by
  unfold closedTriangles
  decide

/-- The two poles add six edges to the three around the equator. -/
theorem bipyramid_counts :
    (vertices bipyramid).card = 5 ∧ (edges bipyramid).card = 9 ∧ bipyramid.card = 6 := by
  decide

/-- Euler holds while all three divisibility tests fail. The six triangle totals
add to 1080 degrees. -/
theorem bipyramid_counterexample :
    (vertices bipyramid).card + bipyramid.card = (edges bipyramid).card + 2 ∧
    ¬ 4 ∣ bipyramid.card ∧ ¬ 6 ∣ (edges bipyramid).card ∧
    180 * bipyramid.card = 1080 ∧ ¬ 720 ∣ 180 * bipyramid.card := by
  obtain ⟨hV, hE, hF⟩ := bipyramid_counts
  rw [hV, hE, hF]
  decide

end Boundary
end Synergetics
