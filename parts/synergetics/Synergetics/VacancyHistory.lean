import Synergetics.VacancyFCC
import Synergetics.WalkHistory

/-!
# Exact depth of single-vacancy identification

Each entry is a global walk total of the graph with one site deleted.
Only the intact graph's geometry enters the proof. There is no label for
the missing site in the data required by the identification theorem.

Take a positive scale m. After removing one site, record the total
number of walks in the remaining graph at each length from zero
onwards. At every cutoff `deletion_iff_walks` gives the same
partition of sites as the list of walks starting there before
deletion. At their first disagreement the total changes by twice
the rooted difference with the sign reversed.

Compare [FuhlbruckEtAl2024], Lemma 2.4 and its proof. There,
isomorphic deletions give equal rooted counts for every length.
Here a local geometric witness handles the returns needed at the
first difference. Thus `deletion_threshold` needs only the totals
through the integer part of three halves of m to identify the
orbit. No shorter list works for the whole crystal.

References
[FuhlbruckEtAl2024] Frank Fuhlbruck, Johannes Kobler, Oleg Verbitsky and Maksim Zhukovskii.
Gathering Information about a Graph by Counting Walks from a Single Vertex.
Preprint, version 2, 2024. arxiv:2409.03690
-/
set_option autoImplicit false
namespace Synergetics.Vacancy

open Synergetics.FCC Synergetics.FCC.History

variable {m : Nat} {p q : FCC.Point}

/-- Supply the separating witness for unequal keys from the intact crystal. -/
private theorem geometric_witness (hm : 0 < m) : WitnessAt m :=
  fun {_ _} hp hq hn => Synergetics.FCC.History.witness hm hp hq hn

/-- Global histories after deletion and rooted histories in the intact
crystal induce the same partition at every round. -/
theorem deletion_iff_walks (hm : 0 < m) (hp : Inside m p) (hq : Inside m q) (n : Nat) :
    (∀ i ≤ n, deleted m p i = deleted m q i) ↔
    (∀ i ≤ n, walks m i p = walks m i q) :=
  transfer_histories (geometric_witness hm) hp hq n

/-- At the first length where the rooted counts differ, the difference between the two
post-deletion totals is negative twice the difference between the rooted counts. -/
theorem first_difference (hm : 0 < m) (hp : Inside m p) (hq : Inside m q)
    {n : Nat} (prev : ∀ i < n, walks m i p = walks m i q)
    (diff : walks m n p ≠ walks m n q) :
    deleted m p n + 2 * walks m n p = deleted m q n + 2 * walks m n q :=
  transfer_difference (geometric_witness hm) hp hq prev diff

/-- At the threshold, equal surviving totals at every retained length characterize equal keys. -/
theorem deletion_iff_key (hm : 0 < m) (hp : Inside m p) (hq : Inside m q) :
    (∀ i ≤ depth m, deleted m p i = deleted m q i) ↔ key p = key q :=
  transfer_keys (geometric_witness hm) hp hq

/-- The list of surviving totals through the threshold identifies the missing site up to an
automorphism. -/
theorem deletion_iff_orbit (hm : 0 < m) (hp : Inside m p) (hq : Inside m q) :
    (∀ i ≤ depth m, deleted m p i = deleted m q i) ↔ SameOrbit m p q :=
  ⟨fun h => sameOrbit_of_key m ((deletion_iff_key hm hp hq).mp h),
   fun h t _ => deleted_invariant hp hq h t⟩

/-- A complete sharp threshold theorem for single deletions. -/
theorem deletion_threshold (hm : 0 < m) (n : Nat) : Detects m n ↔ depth m ≤ n :=
  transfer_threshold (geometric_witness hm) hm n

/-- Detection holds at the threshold and fails at every smaller depth. -/
theorem deletion_sharp (hm : 0 < m) :
    Detects m (depth m) ∧ ∀ n, n < depth m → ¬ Detects m n :=
  ⟨(deletion_threshold hm _).mpr (Nat.le_refl _),
    fun n h e => Nat.not_le_of_lt h ((deletion_threshold hm n).mp e)⟩

end Synergetics.Vacancy
