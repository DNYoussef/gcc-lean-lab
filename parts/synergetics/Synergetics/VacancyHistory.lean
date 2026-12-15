import Synergetics.VacancyFCC
import Synergetics.WalkHistory

/-!
# Exact depth of single-vacancy identification

Each entry is a global walk total of the graph with one site deleted.
Only the intact graph's geometry enters the proof. There is no label for
the missing site in the data required by the identification theorem.
-/
set_option autoImplicit false
namespace Synergetics.Vacancy

open Synergetics.FCC Synergetics.FCC.History

variable {m : Nat} {p q : FCC.Point}

private theorem geometric_witness (hm : 0 < m) : WitnessAt m :=
  fun {_ _} hp hq hn => Synergetics.FCC.History.witness hm hp hq hn

/-- Global histories after deletion and rooted histories in the intact
crystal induce the same partition at every round. -/
theorem deletion_iff_walks (hm : 0 < m) (hp : Inside m p) (hq : Inside m q) (n : Nat) :
    (∀ i ≤ n, deleted m p i = deleted m q i) ↔
    (∀ i ≤ n, walks m i p = walks m i q) :=
  transfer_histories (geometric_witness hm) hp hq n

/-- The first unequal total changes by negative twice the first unequal
local count. -/
theorem first_difference (hm : 0 < m) (hp : Inside m p) (hq : Inside m q)
    {n : Nat} (prev : ∀ i < n, walks m i p = walks m i q)
    (diff : walks m n p ≠ walks m n q) :
    deleted m p n + 2 * walks m n p = deleted m q n + 2 * walks m n q :=
  transfer_difference (geometric_witness hm) hp hq prev diff

theorem deletion_iff_key (hm : 0 < m) (hp : Inside m p) (hq : Inside m q) :
    (∀ i ≤ depth m, deleted m p i = deleted m q i) ↔ key p = key q :=
  transfer_keys (geometric_witness hm) hp hq

theorem deletion_iff_orbit (hm : 0 < m) (hp : Inside m p) (hq : Inside m q) :
    (∀ i ≤ depth m, deleted m p i = deleted m q i) ↔ SameOrbit m p q :=
  ⟨fun h => sameOrbit_of_key m ((deletion_iff_key hm hp hq).mp h),
   fun h t _ => deleted_invariant hp hq h t⟩

/-- A complete sharp threshold theorem for single deletions. -/
theorem deletion_threshold (hm : 0 < m) (n : Nat) : Detects m n ↔ depth m ≤ n :=
  transfer_threshold (geometric_witness hm) hm n

theorem deletion_sharp (hm : 0 < m) :
    Detects m (depth m) ∧ ∀ n, n < depth m → ¬ Detects m n :=
  ⟨(deletion_threshold hm _).mpr (Nat.le_refl _),
    fun n h e => Nat.not_le_of_lt h ((deletion_threshold hm n).mp e)⟩

end Synergetics.Vacancy
