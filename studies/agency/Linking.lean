import Dispatch
import Revision
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace Linking
open Manuscript Frontier.Reserve Revision Dispatch Finset

-- A public signal is the only input to the travelers. All seats are eligible.
theorem interchangeable (n k m d : Nat) (hd : d <= m) :
    plans (fun _ : Fin n => (univ : Finset (Fin k))) m d <->
      n*m <= k*(m-d) := by
  rw [publicReserve _ _ _ hd]
  constructor
  . intro h
    have e := h univ
    rw [card_univ, Fintype.card_fin] at e
    apply e.trans
    apply Nat.mul_le_mul_right
    apply le_trans (card_le_univ _)
    exact le_of_eq (Fintype.card_fin _)
  . intro h g
    by_cases ne : g.Nonempty
    . have e : g.biUnion (fun _ => (univ : Finset (Fin k))) = univ := by
        ext b
        cases ne; rename_i a ha
        exact Iff.intro (fun _ => mem_univ _) (fun _ =>
          mem_biUnion.mpr (Exists.intro a (And.intro ha (mem_univ _))))
      rw [e, card_univ, Fintype.card_fin]
      have le : g.card <= n := (card_le_univ g).trans_eq (Fintype.card_fin _)
      exact (Nat.mul_le_mul_right m le).trans h
    . simp [not_nonempty_iff_eq_empty.mp ne]

-- Inputs: two-thirds per seat, full nonmember response, twice the final
-- return increment under an adverse shock. Defense budgets are inputs.
def year (k sales normal bad : Nat) : Year := fun shock =>
  { income := if shock then (sales : Real)/2 else (sales : Real)
    rate := if shock then 1/10 else 1/5
    need := (if shock then (bad : Real) else (normal : Real)) + (2/3)*(k : Real)
    floor := 2
    positive := by split <;> norm_num
    cost := by split <;> positivity
    minimum := by norm_num }

def schedule (k : Nat) : List Year :=
  [year k 8 0 0, year k 14 1 1, year k 18 0 0, year k 20 2 6]

theorem threePrice : capital (schedule 3) = 20 := by
  norm_num [schedule, capital, cutoff, year, max_def]

theorem fourPrice : capital (schedule 4) = 80/3 := by
  norm_num [schedule, capital, cutoff, year, max_def]

theorem priceFloor (k : Nat) : 20*(k : Real)/3 <= capital (schedule k) := by
  apply le_trans _ (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  apply le_trans _ (le_max_left _ _)
  norm_num [year]
  linarith

-- The total sponsor surplus can finance the three-seat but not a four-seat
-- program. The funding test is existential in the no-bonus contribution game.
theorem financedSignals {I : Type} [Fintype I] (v : I -> Real)
    (nonneg : forall i, 0 <= v i) (lo : 20 <= total v) (hi : total v < 80/3)
    (m d : Nat) (hd : d <= m) :
    (exists k : Nat, subscribed (schedule k) v /\
        plans (fun _ : Fin 2 => (univ : Finset (Fin k))) m d) <->
      3*d <= m := by
  constructor
  . intro possible
    cases possible; rename_i k h
    have ub : k <= 3 := by
      by_contra many
      have hk : (4 : Real) <= (k : Real) := by exact_mod_cast (show 4 <= k by omega)
      have floor := priceFloor k
      have cp : 0 < capital (schedule k) := by linarith
      have cap := (financedPath (schedule k) v cp nonneg).mp h.1
      linarith
    have cut := (interchangeable 2 k m d hd).mp h.2
    have lower := cut.trans (Nat.mul_le_mul_right (m-d) ub)
    omega
  . intro h
    have cp : 0 < capital (schedule 3) := by rw [threePrice]; norm_num
    refine Exists.intro 3 (And.intro ?_ ((interchangeable 2 3 m d hd).mpr (by omega)))
    exact (financedPath (schedule 3) v cp nonneg).mpr (by rw [threePrice]; exact lo)

-- The same service bill (two units). Compare neutral nonmembers on the last
-- date alone with neutrality at every date. The contest outputs remain inputs.
def neutral (early : Bool) : List Year :=
  [year 3 8 0 0, year 3 14 (if early then 3 else 1) (if early then 3 else 1),
    year 3 18 (if early then 2 else 0) (if early then 2 else 0), year 3 20 6 10]

theorem neutralCosts :
    capital (neutral true) = 442780/9261 /\
    capital (neutral false) = 426380/9261 := by
  norm_num [neutral, capital, cutoff, year, max_def]

end Linking
