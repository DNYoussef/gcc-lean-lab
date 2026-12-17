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

In plain words: if the terms from `k0` onward are nonnegative and the weighted decrease
`k I_k - (k+1) I_{k+1}` is at least `c * I_k` at every `k >= k0`, for a fixed `c > 0`, then the tail
converges and its sum is at most `k0 I_{k0} / c`.

Idea of the argument (telescoping, then monotone convergence).
1. `shell_telescope`: add the hypothesis for `k = k0, ..., k0 + n - 1`. The right-hand sides
   `k I_k - (k+1) I_{k+1}` collapse (each `(k+1) I_{k+1}` cancels the next term), leaving
   `k0 I_{k0} - (k0 + n) I_{k0 + n}`. Proved by induction on `n`.
2. `shell_partial_sum_le`: the leftover `(k0 + n) I_{k0 + n}` is nonnegative, so it can be dropped;
   dividing by `c > 0` bounds every partial sum by `k0 I_{k0} / c`.
3. `shell_tsum_le`: the partial sums are nondecreasing because each new term is nonnegative, and
   they converge to their supremum (monotone convergence theorem), which is at most the common
   upper bound.

Known or not, and the route. Telescoping is the standard identity that a sum of consecutive
differences collapses to a difference of its end terms [WikiTelescoping2026] (here, with
`A_k = k I_k`, the sum of `A_k - A_{k+1}` from `k0` through `k0+n-1` is
`A_{k0} - A_{k0+n}`), and "nonnegative terms with bounded partial sums give a convergent
series" is the monotone convergence theorem [WikiMonotone2026].
The closest published statement we found is the Kummer-type criterion of
[AzevedoAndrade2021] (Theorem 3.1, read in the arXiv HTML version): for positive sequences `a_n` and
c_n, the series `sum c_n a_n` converges if and only if some positive `q_n` satisfies
`q_n a_n / a_{n+1} - q_{n+1} >= c_{n+1}` for large `n`. Its proof chains the condition into
`a_N q_N >= sum_{i=1..k} c_{N+i} a_{N+i}`, which for constant `c` bounds the tail by `a_N q_N / c`
(implicit in the proof, not stated). Taking `q_n = n` is the Raabe case of their Theorem 4.1.
Both proofs telescope a weighted difference to get an explicit tail bound. For constant `c` the
published calculation bounds the sum from `N+1` onward by `a_N q_N / c`. For strictly positive terms
satisfying our hypothesis, `(n-c) a_n >= (n+1) a_{n+1} > 0`, so `q_n = n - c` is positive on the tail,
and substituting it gives our inequality (our own check). Adding the term a_N to the published bound gives
`a_N + a_N (N-c) / c = N a_N / c`. Lean works directly with nonnegative terms, including zeros.
We did not find the lemma stated in exactly this form in the sources consulted.

References.

* [AzevedoAndrade2021] Douglas Azevedo, Thiago P. Andrade, "Summability characterizations of
  positive sequences", arXiv:2101.03402, 2021 (Theorem 3.1 and its proof).
* [WikiTelescoping2026] Wikipedia contributors, "Telescoping series", Wikipedia, 2026,
  en.wikipedia.org/wiki/Telescoping_series (definition section).
* [WikiMonotone2026] Wikipedia contributors, "Monotone convergence theorem", Wikipedia, 2026,
  en.wikipedia.org/wiki/Monotone_convergence_theorem (lead and the section on monotone
  sequences of real numbers).
-/

open Finset

namespace Connections.Track1A

/-- The telescoped form: `c * sum_{i<n} I (k0+i) + (k0+n) * I (k0+n) <= k0 * I k0`. -/
theorem shell_telescope (I : Nat -> Real) (c : Real) (k0 : Nat)
    (h : forall k, k0 <= k -> c * I k <= k * I k - (k + 1) * I (k + 1)) (n : Nat) :
    c * Finset.sum (range n) (fun i => I (k0 + i)) + ((k0 + n : Nat) : Real) * I (k0 + n)
      <= k0 * I k0 := by
  induction n with
  -- n = 0: the sum is empty and the inequality reads k0 * I k0 <= k0 * I k0.
  | zero => simp
  -- Step n -> n+1: add the hypothesis at k = k0 + n, namely
  -- c I(k0+n) <= (k0+n) I(k0+n) - (k0+n+1) I(k0+n+1), to the induction hypothesis. The term
  -- (k0+n) I(k0+n) cancels, leaving the claim for n+1; the cast of k0 + n + 1 to the reals is
  -- pushed through so that linarith sees a linear combination of the same atoms.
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
  -- Let S be the sum of the first n terms from k0. Telescoping gives
  -- c * S + (k0+n) I(k0+n) <= k0 I k0.
  have ht := shell_telescope I c k0 h n
  -- The leftover term is a product of nonnegatives, hence nonnegative, so it can be dropped.
  have hlast : 0 <= ((k0 + n : Nat) : Real) * I (k0 + n) :=
    mul_nonneg (Nat.cast_nonneg _) (hI _ (Nat.le_add_right k0 n))
  have e : Finset.sum (range n) (fun i => I (k0 + i))
      = (c * Finset.sum (range n) (fun i => I (k0 + i))) / c := by
    field_simp
  -- Write S = (c S) / c, bound the numerator by k0 I k0 (ht and hlast), keep the denominator c > 0.
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) hc.le

/-- Infinite version: the tail is summable and `sum_{k >= k0} I k <= k0 * I k0 / c`
(the tail is indexed as `I (k0 + i)`, `i >= 0`). -/
theorem shell_tsum_le (I : Nat -> Real) (c : Real) (k0 : Nat) (hc : 0 < c)
    (hI : forall k, k0 <= k -> 0 <= I k)
    (h : forall k, k0 <= k -> c * I k <= k * I k - (k + 1) * I (k + 1)) :
    Summable (fun i => I (k0 + i)) /\ (tsum fun i => I (k0 + i)) <= k0 * I k0 / c := by
  -- Every term of the tail is nonnegative (hI at the index k0 + i). A series of nonnegative terms
  -- with bounded partial sums is summable (monotone convergence), and its sum is at most the bound.
  have hnn : forall i, 0 <= I (k0 + i) := fun i => hI _ (Nat.le_add_right k0 i)
  exact And.intro (summable_of_sum_range_le hnn (shell_partial_sum_le I c k0 hc hI h))
    (Real.tsum_le_of_sum_range_le hnn (shell_partial_sum_le I c k0 hc hI h))

end Connections.Track1A
