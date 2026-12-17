import Mathlib

/-!
# The shell-sum lemma (D10)

Source: the project's private opportunity-map notes (not published), which state a next
lemma: if I_k >= 0 and k I_k - (k+1) I_{k+1} >= c I_k for every k >= k_0 >= 1 with c > 0, then
the tail is bounded: sum_{k >= k_0} I_k <= k_0 I_{k_0} / c.

The claim is true as stated. The proof telescopes: `c * I k <= k * I k - (k+1) * I (k+1)`
summed over `k0 <= k < k0 + n` gives `c * (partial sum) + (k0 + n) * I (k0 + n) <= k0 * I k0`.
The hypothesis `k0 >= 1` is not needed (with `k0 = 0` the bound is `0` and still holds), so it
is dropped. Nonnegativity is only used for `k >= k0`.
-/

open Finset

namespace Connections.Track1A

/-- The telescoped form: `c * sum_{i<n} I (k0+i) + (k0+n) * I (k0+n) <= k0 * I k0`. -/
theorem shell_telescope (I : Nat -> Real) (c : Real) (k0 : Nat)
    (h : forall k, k0 <= k -> c * I k <= k * I k - (k + 1) * I (k + 1)) (n : Nat) :
    c * Finset.sum (range n) (fun i => I (k0 + i)) + ((k0 + n : Nat) : Real) * I (k0 + n)
      <= k0 * I k0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk := h (k0 + n) (Nat.le_add_right k0 n)
    rw [sum_range_succ, mul_add]
    have e : k0 + (n + 1) = k0 + n + 1 := by omega
    rw [e]
    push_cast at hk ih
    push_cast
    linarith

/-- Finite version: every partial sum of the tail from `k0` is at most `k0 * I k0 / c`. -/
theorem shell_partial_sum_le (I : Nat -> Real) (c : Real) (k0 : Nat) (hc : 0 < c)
    (hI : forall k, k0 <= k -> 0 <= I k)
    (h : forall k, k0 <= k -> c * I k <= k * I k - (k + 1) * I (k + 1)) (n : Nat) :
    Finset.sum (range n) (fun i => I (k0 + i)) <= k0 * I k0 / c := by
  have ht := shell_telescope I c k0 h n
  have hlast : 0 <= ((k0 + n : Nat) : Real) * I (k0 + n) :=
    mul_nonneg (Nat.cast_nonneg _) (hI _ (Nat.le_add_right k0 n))
  have e : Finset.sum (range n) (fun i => I (k0 + i))
      = (c * Finset.sum (range n) (fun i => I (k0 + i))) / c := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) hc.le

/-- Infinite version: the tail is summable and `sum_{k >= k0} I k <= k0 * I k0 / c`
(the tail is indexed as `I (k0 + i)`, `i >= 0`). -/
theorem shell_tsum_le (I : Nat -> Real) (c : Real) (k0 : Nat) (hc : 0 < c)
    (hI : forall k, k0 <= k -> 0 <= I k)
    (h : forall k, k0 <= k -> c * I k <= k * I k - (k + 1) * I (k + 1)) :
    Summable (fun i => I (k0 + i)) /\ (tsum fun i => I (k0 + i)) <= k0 * I k0 / c := by
  have hnn : forall i, 0 <= I (k0 + i) := fun i => hI _ (Nat.le_add_right k0 i)
  exact And.intro (summable_of_sum_range_le hnn (shell_partial_sum_le I c k0 hc hI h))
    (Real.tsum_le_of_sum_range_le hnn (shell_partial_sum_le I c k0 hc hI h))

end Connections.Track1A
