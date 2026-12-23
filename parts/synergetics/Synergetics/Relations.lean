import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Events and relationships

Claim ids (ledger/status.tsv): syn1_02-C27, syn1_03-C1, syn2_02-C26, explainer_02-C32.
An event is simply a label. A *direct and unique relationship* is an unordered
two-element subset. There are no self-links and no assumption about physical forces.

Four events are enough to separate the two counts. Three labels give
three unordered pairs. A fourth adds one link to each old label, giving
six. Fuller counts private lines between endpoints [Fuller1975], sections
227.01 to 227.03. The convention matters. On four labels a directed
network without loops has twelve potential links instead. Conversely,
three links in a chain connect all four labels if relaying is allowed.
The minimum in section 227.02 needs the direct-line interpretation of
section 227.03 to give six.

To pass from pairs to stacks, add one row or layer. Pascal's recurrence
makes the sums telescope. Compare [DLMF2026], equations 26.3.5 and
26.3.7. The empty cases are evaluated separately. Even if two labels
denote intelligent observers, the count of possible links says nothing
about bandwidth, independent evidence or agreement.

References
[Fuller1975] R. Buckminster Fuller with E. J. Applewhite.
Synergetics: Explorations in the Geometry of Thinking.
Macmillan, 1975. isbn:0-02-541870-X
[DLMF2026] NIST.
Lattice Paths: Binomial Coefficients.
Digital Library of Mathematical Functions, 2026. Section 26.3, version 1.2.9.
-/
namespace Synergetics
open Finset

/-- All unordered two-element subsets of the supplied labels. -/
def pairs {α : Type*} (s : Finset α) : Finset (Finset α) := s.powersetCard 2

/-- Membership requires exactly two distinct elements, both in the original set. -/
theorem mem_pairs {α : Type*} {s e : Finset α} :
    e ∈ pairs s ↔ e ⊆ s ∧ e.card = 2 := mem_powersetCard

/-- Each candidate link is a choice of two labels. The formula also gives zero on a singleton. -/
theorem pair_count {α : Type*} (s : Finset α) :
    (pairs s).card = s.card * (s.card - 1) / 2 := by
  rw [pairs, card_powersetCard, Nat.choose_two_right]

/-- A division-free version that also holds at zero. -/
theorem twice_choose_two (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  cases n with
  | zero => decide
  | succ k =>
    have h := Nat.succ_mul_choose_eq k 1
    rw [Nat.choose_one_right] at h
    change (k + 1) * k = (k + 1).choose 2 * 2 at h
    nlinarith

/-- At three labels the counts tie. Starting at four the pair count strictly exceeds the label count. -/
theorem more_pairs_iff {α : Type*} (s : Finset α) :
    s.card < (pairs s).card ↔ 4 ≤ s.card := by
  rw [pairs, card_powersetCard]
  suffices ∀ n : ℕ, n < n.choose 2 ↔ 4 ≤ n from this _
  intro n
  have h := twice_choose_two n
  constructor
  · intro hlt
    by_contra hsmall
    have hn : n ≤ 3 := by omega
    nlinarith [Nat.mul_le_mul_left n hn]
  · intro hge
    nlinarith [Nat.mul_le_mul_left n hge]

/-- Add one new event. Its new pairs correspond to all previous events. -/
theorem pair_step (n : ℕ) : (n+1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]

/-- A triangular stack with rows of length 1 through n. -/
def triangular (n : ℕ) : ℕ := ∑ i ∈ range n, (i + 1)

/-- The n-layer stack in syn2_09-C8. Its first layers have sizes 1, 3, 6, 10. -/
def tetrahedral (n : ℕ) : ℕ := ∑ i ∈ range n, triangular (i + 1)

/-- Add a row of length n + 1 and use the change in the number of pairs. -/
theorem triangular_eq (n : ℕ) : triangular n = (n+1).choose 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    unfold triangular at *
    rw [sum_range_succ, ih, pair_step (n+1)]

/-- Summing triangular layers gives the next column of Pascal's triangle. -/
theorem tetrahedral_eq (n : ℕ) : tetrahedral n = (n+2).choose 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    unfold tetrahedral at *
    rw [sum_range_succ, ih, triangular_eq, Nat.choose_succ_succ' (n+2) 2, add_comm]

/-- The product is six times the layer sum. The natural-number division is exact. -/
theorem tetrahedral_formula (n : ℕ) :
    tetrahedral n = n * (n + 1) * (n + 2) / 6 := by
  have h := Nat.succ_mul_choose_eq (n+1) 2
  have h₂ := twice_choose_two (n+1)
  rw [tetrahedral_eq]
  change (n+2) * (n+1).choose 2 = (n+2).choose 3 * 3 at h
  have hx : n * (n+1) * (n+2) = (n+2).choose 3 * 6 := by
    nlinarith [congrArg (fun t : ℕ => (n+2) * t) h₂]
  rw [hx, Nat.mul_div_cancel _ (by decide : 0 < 6)]

end Synergetics
