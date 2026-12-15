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
-/
namespace Synergetics.Shells
open Finset

abbrev TriangleInterior (k : ℕ) := ↥((range k).powersetCard 2)

/-- V vertices, E edges, T triangles, Q squares. Frequency is k+1. -/
abbrev Mesh (V E T Q k : ℕ) :=
  Fin V ⊕ (Fin E × Fin k) ⊕ (Fin T × TriangleInterior k) ⊕ (Fin Q × Fin k × Fin k)

theorem mesh_count (V E T Q k : ℕ) :
    Fintype.card (Mesh V E T Q k) = V + E*k + T*k.choose 2 + Q*k^2 := by
  simp only [Mesh, TriangleInterior, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_coe, card_powersetCard, card_range]
  ring

abbrev VE (k : ℕ) := Mesh 12 24 8 6 k
abbrev Icosa (k : ℕ) := Mesh 12 30 20 0 k

theorem ve_count (k : ℕ) : Fintype.card (VE k) = 10 * (k+1)^2 + 2 := by
  rw [mesh_count]
  nlinarith [twice_choose_two k]

theorem icosa_count (k : ℕ) : Fintype.card (Icosa k) = 10 * (k+1)^2 + 2 := by
  rw [mesh_count]
  nlinarith [twice_choose_two k]

/-- The central site is a singleton, separate from positive-frequency shells. -/
def population : ℕ → ℕ
  | 0 => Fintype.card Unit
  | k+1 => Fintype.card (VE k)

theorem center : population 0 = 1 ∧ population 0 ≠ 10 * 0^2 + 2 := by
  simp [population]

theorem positive_frequency {f : ℕ} (hf : 0 < f) : population f = 10*f^2+2 := by
  cases f with
  | zero => omega
  | succ k => exact ve_count k

def cluster (n : ℕ) := ∑ f ∈ range (n+1), population f

theorem cluster_formula (n : ℕ) :
    3 * cluster n = 10*n^3 + 15*n^2 + 11*n + 3 := by
  induction n with
  | zero => simp [cluster, population]
  | succ n ih =>
    unfold cluster at *
    rw [sum_range_succ, positive_frequency (Nat.succ_pos n), mul_add, ih, Nat.succ_eq_add_one]
    ring

theorem third_shell :
    population 1 = 12 ∧ population 2 = 42 ∧ population 3 = 92 ∧
    cluster 3 = 147 ∧ cluster 3 - population 0 = 146 := by
  have h := cluster_formula 3
  rw [positive_frequency (by decide : 0 < 1), positive_frequency (by decide : 0 < 2),
    positive_frequency (by decide : 0 < 3), center.1]
  norm_num at h ⊢
  omega

end Synergetics.Shells
