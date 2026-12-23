import Synergetics.Relations
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Shells as subdivided surfaces

Claim ids (ledger/status.tsv): syn1_01-C29, syn1_02-C32/C48, syn1_05-C22, syn2_02-C9
and explainer_02-C36/C39. Each node has exactly one owner feature.
At frequency k+1 each edge has k internal positions. A strictly internal
triangular node has three positive barycentric integers of sum k+1,
encoded by choosing two cuts from the k gaps. A square uses two indices.
This counts a labelled mesh. No universal packing or biological law is assumed.

One vertex belongs to several faces. Counting it once per face would
inflate the answer. In `mesh_count` the vertex gets its own label. The
edge labels omit their endpoints, and the face labels omit their rims.

The two positive counts in `ve_count` and `icosa_count` agree with
[Fuller1975], section 527.51. Section 261.04 counts two sides of the
central sphere. Here `center` counts one site. In `third_shell` the
outermost 92 sites bring the total to 147 including that center. See
[Fuller1979], section 986.772, p. 305 for the three layer counts.

The cubic in `cluster_formula` also gives three times the size of a
ball in the face-centered cubic grid [GastineauTogni2021], p. 1006,
before Proposition 2. The proof here sums labels. It leaves open how
to place those labels on a geometric surface.

References
[Fuller1975] R. Buckminster Fuller with E. J. Applewhite.
Synergetics: Explorations in the Geometry of Thinking.
Macmillan, 1975. isbn:0-02-541870-X

[GastineauTogni2021] Nicolas Gastineau and Olivier Togni.
Coloring of the dth power of the face-centered cubic grid.
Discussiones Mathematicae Graph Theory 41, 1001-1020, 2021. doi:10.7151/dmgt.2257

[Fuller1979] R. Buckminster Fuller with E. J. Applewhite.
Synergetics 2: Explorations in the Geometry of Thinking.
Macmillan, 1979. isbn:0-02-541880-7
-/
namespace Synergetics.Shells
open Finset

/-- Two cuts in the k interior gaps split k+1 units into three positive parts. -/
abbrev TriangleInterior (k : ℕ) := ↥((range k).powersetCard 2)

/-- V vertices, E edges, T triangles, Q squares. Frequency is k+1. -/
abbrev Mesh (V E T Q k : ℕ) :=
  Fin V ⊕ (Fin E × Fin k) ⊕ (Fin T × TriangleInterior k) ⊕ (Fin Q × Fin k × Fin k)

/-- Count each feature's interior separately, then add the four disjoint counts. -/
theorem mesh_count (V E T Q k : ℕ) :
    Fintype.card (Mesh V E T Q k) = V + E*k + T*k.choose 2 + Q*k^2 := by
  -- Products count positions on one type of feature. The sum keeps the four types apart.
  simp only [Mesh, TriangleInterior, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_coe, card_powersetCard, card_range]
  ring

/-- Labels for the vector equilibrium, with eight triangles and six squares. -/
abbrev VE (k : ℕ) := Mesh 12 24 8 6 k
/-- Labels for an icosahedron, with twenty triangles and no squares. -/
abbrev Icosa (k : ℕ) := Mesh 12 30 20 0 k

/-- The vector equilibrium has ten times the squared frequency plus two sites. -/
theorem ve_count (k : ℕ) : Fintype.card (VE k) = 10 * (k+1)^2 + 2 := by
  rw [mesh_count]
  nlinarith [twice_choose_two k]

/-- The extra triangles and edges compensate exactly for the missing squares. -/
theorem icosa_count (k : ℕ) : Fintype.card (Icosa k) = 10 * (k+1)^2 + 2 := by
  rw [mesh_count]
  nlinarith [twice_choose_two k]

/-- The central site is a singleton, separate from positive-frequency shells. -/
def population : ℕ → ℕ
  | 0 => Fintype.card Unit
  | k+1 => Fintype.card (VE k)

/-- Substituting zero into the shell polynomial would count the one central site twice. -/
theorem center : population 0 = 1 ∧ population 0 ≠ 10 * 0^2 + 2 := by
  simp [population]

/-- The quadratic count applies as soon as there is an outer layer. -/
theorem positive_frequency {f : ℕ} (hf : 0 < f) : population f = 10*f^2+2 := by
  -- Every positive frequency has the successor form used by the mesh.
  cases f with
  | zero => omega
  | succ k => exact ve_count k

/-- Count all layers through frequency n, including the center. -/
def cluster (n : ℕ) := ∑ f ∈ range (n+1), population f

/-- Tripling the cumulative count gives a cubic with integer coefficients. -/
theorem cluster_formula (n : ℕ) :
    3 * cluster n = 10*n^3 + 15*n^2 + 11*n + 3 := by
  induction n with
  | zero => simp [cluster, population]
  | succ n ih =>
    -- Separate the last layer and use the induction hypothesis for the inner cluster.
    unfold cluster at *
    rw [sum_range_succ, positive_frequency (Nat.succ_pos n), mul_add, ih, Nat.succ_eq_add_one]
    ring

/-- Three outer layers contribute 146 sites. Adding the center gives 147. -/
theorem third_shell :
    population 1 = 12 ∧ population 2 = 42 ∧ population 3 = 92 ∧
    cluster 3 = 147 ∧ cluster 3 - population 0 = 146 := by
  -- Use the cubic once for the total and the quadratic for each of its outer layers.
  have h := cluster_formula 3
  rw [positive_frequency (by decide : 0 < 1), positive_frequency (by decide : 0 < 2),
    positive_frequency (by decide : 0 < 3), center.1]
  norm_num at h ⊢
  omega

end Synergetics.Shells
