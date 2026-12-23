import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An elementary mode bound for a weighted binomial row
The terms of (1 + 9)^(10k) peak at k. This gives an exponential
lower bound without invoking real logarithms or asymptotic estimates.

Divide this row by its sum and it is a binomial distribution with
success probability one tenth. Its mean k is an integer. Compare
[CoverThomas2006], Example 11.1.3, pp. 353-354, equations (11.47)-(11.52).
In `peak` an adjacent-term comparison locates a maximum. In `tenth`
the whole row costs at most its length times that maximum.

The later constants come from integer comparisons. In particular,
`minimal_binomial` needs n at least 300 and the stated bounds on j
and r. They put a smaller row under the desired coefficient and let
an exponential factor absorb the remaining linear factor.

References
[CoverThomas2006] Thomas M. Cover and Joy A. Thomas.
Elements of Information Theory.
Second edition, Wiley, 2006. isbn:9780471241959
-/
set_option autoImplicit false
namespace Synergetics.FCC
namespace ModeBound

/-- The index counts factors of one in the binomial expansion. The other factors each contribute nine.
-/
def term (n i : ℕ) := 9^(n-i) * n.choose i

/-- Relate adjacent terms by clearing the denominator of their ratio, keeping all arithmetic integral.
-/
theorem step {n i : ℕ} (hi : i < n) :
    term n (i+1) * (9*(i+1)) = term n i * (n-i) := by
  unfold term
  calc
    -- Pair the extra factor of nine with its power and use the adjacent binomial identity on the other
    -- factors.
    _ = (9^(n-(i+1))*9) * (n.choose (i+1)*(i+1)) := by ring
    _ = _ := by rw [← pow_succ,show n-(i+1)+1=n-i by omega,Nat.choose_succ_right_eq]; ring

/-- The term at k bounds every term in row ten times k. -/
theorem peak (k i : ℕ) (hi : i ≤ 10*k) : term (10*k) i ≤ term (10*k) k := by
  rcases le_total k i with h|h
  -- To the right of k, the factor n minus i is at most nine times the next index. Terms cannot
  -- increase.
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hik ih =>
      refine le_trans ?_ (ih (by omega))
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 9*(i+1) by omega)
      rw [step hi]
      exact Nat.mul_le_mul_left _ (by omega)
  -- To the left, the comparison reverses. Step backwards from k using the same positive multiplier.
  · clear hi
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hik ih =>
      refine le_trans ?_ ih
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 9*(i+1) by omega)
      rw [step (by omega)]
      exact Nat.mul_le_mul_left _ (by omega)

/-- A row of length ten times k plus one gives a lower bound on the coefficient at index k. -/
theorem tenth (k : ℕ) : 25^k ≤ (10*k+1) * (10*k).choose k := by
  -- Multiply by the positive weight at the peak so the comparison can use the entire weighted row.
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 9^(9*k) by positivity)
  calc
    _ = (25 * 9^9)^k := by rw [mul_pow,pow_mul]
    -- The numerical inequality for the bases permits replacing 25 times nine to the ninth by ten to
    -- the tenth.
    _ ≤ (10^10)^k := Nat.pow_le_pow_left (by decide) k
    _ = (1+9:ℕ)^(10*k) := (pow_mul 10 10 k).symm
    _ ≤ (10*k+1) * term (10*k) k := by
      -- Expand the row and bound each summand by the peak. The range contains both endpoints.
      rw [add_pow]
      simpa only [one_pow,one_mul,Nat.cast_id,Finset.card_range,nsmul_eq_mul] using
        (Finset.sum_le_card_nsmul (Finset.range (10*k+1)) (term (10*k))
          (term (10*k) k) (fun i h => peak k i (Nat.le_of_lt_succ (Finset.mem_range.mp h))))
    -- At the peak the exponent of nine is exactly nine times k, the factor introduced above.
    _ = _ := by unfold term; rw [show 10*k-k=9*k by omega]; ring

/-- From 300 onwards the growth of seventeen to the n covers the linear factor times sixteen to the n.
-/
theorem slack {n : ℕ} (hn : 300 ≤ n) : 16^n*((2*n+1)*28*625) < 17^n := by
  induction n, hn using Nat.le_induction with
  -- Check the starting value exactly.
  | base => decide +kernel
  | succ n hn ih =>
    calc
      -- The next linear factor times sixteen is at most the previous factor times seventeen.
      _ ≤ 16^n*((2*n+1)*28*625)*17 := by
        rw [pow_succ,mul_assoc,mul_assoc (16^n)]
        exact Nat.mul_le_mul_left _ (by omega)
      _ < _ := by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)

/-- Under the two index bounds, sixth powers reduce the exponential comparison to two fixed base tests.
-/
theorem exponent {n k j : ℕ} (hj : 15*j ≤ n) (hk : n+3*j ≤ 6*(k+2)) :
    85^n*28^j ≤ 56^n*25^(k+2) := by
  -- Write n as fifteen times j plus a remainder. Raising a strict counterexample to the sixth
  -- preserves it.
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hj
  by_contra! bad
  apply (Nat.not_le_of_lt (Nat.pow_lt_pow_left bad (by decide : 6 ≠ 0)))
  calc
    -- Regroup into j blocks of fifteen indices and one factor per remaining index.
    _ = (85^(15*6)*28^6)^j * (85^6)^u := by simp only [mul_pow,← pow_mul]; ring
    _ ≤ (56^(15*6)*25^18)^j * (56^6*25)^u := by
      -- The fixed inequalities pay eighteen powers of 25 per block and one per remaining index.
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide +kernel) j)
        (Nat.pow_le_pow_left (by decide) u)
    _ = (56^(15*j+u))^6 * 25^(15*j+u+3*j) := by simp only [mul_pow,← pow_mul]; ring
    _ ≤ _ := by
      -- Their total exponent is n plus three times j, within the allowed budget.
      rw [mul_pow,← pow_mul 25,mul_comm (k+2) 6]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)

end ModeBound

/-- A sufficiently central coefficient in the stated range outweighs the exponential term on the left.
-/
theorem minimal_binomial {n r j : ℕ} (hn : 300 ≤ n) (hj : 15*j ≤ n)
    (hr : n + 3*j ≤ 6*r + 6) (rn : r ≤ n) :
    28 * 4^n * 30^n < 3^n * (Nat.choose (2*n+1) r) * 28^(n-j) := by
  -- Round down and subtract one to obtain an index at most r whose tenfold is at most twice n.
  let k := (n+3*j)/6 - 1
  have hk : k ≤ r := by unfold k; omega
  have ht : 10*k ≤ 2*n := by unfold k; omega
  have hkr : (2*n+1).choose k ≤ (2*n+1).choose r := by
    -- Increase the lower index only on the rising half of the larger row.
    clear hr
    induction r, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ r _ ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  -- First enlarge the row with fixed lower index. Then raise that index to r and enlarge the
  -- prefactor.
  have lower : 25^k ≤ (2*n+1) * (2*n+1).choose r :=
    (ModeBound.tenth k).trans (Nat.mul_le_mul (by omega)
      ((Nat.choose_le_choose k (by omega)).trans hkr))
  -- Combine the strict growth estimate with the exponent comparison. Two extra powers of 25 cost 625.
  have h1 := ModeBound.slack hn
  have h2 := ModeBound.exponent (k := k) hj (by unfold k; omega)
  have h3 : 85^n*28^j ≤ 56^n*((2*n+1)*(2*n+1).choose r)*625 := by
    rw [pow_add,← mul_assoc] at h2
    exact h2.trans (Nat.mul_le_mul_right 625 (Nat.mul_le_mul_left _ lower))
  -- Multiply the inequalities and cancel the common positive linear factor times 625.
  have h4 := Nat.mul_lt_mul_of_lt_of_le h1 h3 (lt_of_lt_of_le (by positivity) h3)
  have h5 : 1360^n*28*28^j < 952^n*(2*n+1).choose r := by
    apply Nat.lt_of_mul_lt_mul_left (a := (2*n+1)*625)
    rw [show (1360:ℕ)=16*85 by decide,show (952:ℕ)=17*56 by decide,mul_pow,mul_pow]
    convert h4 using 1 <;> ring
  -- Restore the missing power of 28 before comparing the exponential bases.
  have h6 := Nat.mul_lt_mul_of_pos_left h5 (show 0 < 3^n * 28^(n-j) by positivity)
  apply Nat.lt_of_mul_lt_mul_left (a := 952^n)
  calc
    _ = 3^n * 28^(n-j) * (1360^n*28*28^j) := by
      calc
        -- Both ways of grouping the bases give the same integer. The bound on j makes the exponent
        -- split exact.
        _ = 28 * (952*4*30)^n := by simp only [mul_pow]; ring
        _ = 28 * (3*1360*28)^n := by rfl
        _ = _ := by
          rw [mul_pow,mul_pow,show (28:ℕ)^n = 28^(n-j)*28^j by rw [← pow_add,
            Nat.sub_add_cancel (show j ≤ n by omega)]]
          ring
    _ < _ := by convert h6 using 1; ring

end Synergetics.FCC

