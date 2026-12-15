import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An elementary mode bound for a weighted binomial row
The terms of (1 + 9)^(10k) peak at k. This gives an exponential
lower bound without invoking real logarithms or asymptotic estimates.
-/
set_option autoImplicit false
namespace Synergetics.FCC
namespace ModeBound

def term (n i : ℕ) := 9^(n-i) * n.choose i

theorem step {n i : ℕ} (hi : i < n) :
    term n (i+1) * (9*(i+1)) = term n i * (n-i) := by
  unfold term
  calc
    _ = (9^(n-(i+1))*9) * (n.choose (i+1)*(i+1)) := by ring
    _ = _ := by rw [← pow_succ,show n-(i+1)+1=n-i by omega,Nat.choose_succ_right_eq]; ring

theorem peak (k i : ℕ) (hi : i ≤ 10*k) : term (10*k) i ≤ term (10*k) k := by
  rcases le_total k i with h|h
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hik ih =>
      refine le_trans ?_ (ih (by omega))
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 9*(i+1) by omega)
      rw [step hi]
      exact Nat.mul_le_mul_left _ (by omega)
  · clear hi
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hik ih =>
      refine le_trans ?_ ih
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 9*(i+1) by omega)
      rw [step (by omega)]
      exact Nat.mul_le_mul_left _ (by omega)

theorem tenth (k : ℕ) : 25^k ≤ (10*k+1) * (10*k).choose k := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 9^(9*k) by positivity)
  calc
    _ = (25 * 9^9)^k := by rw [mul_pow,pow_mul]
    _ ≤ (10^10)^k := Nat.pow_le_pow_left (by decide) k
    _ = (1+9:ℕ)^(10*k) := (pow_mul 10 10 k).symm
    _ ≤ (10*k+1) * term (10*k) k := by
      rw [add_pow]
      simpa only [one_pow,one_mul,Nat.cast_id,Finset.card_range,nsmul_eq_mul] using
        (Finset.sum_le_card_nsmul (Finset.range (10*k+1)) (term (10*k))
          (term (10*k) k) (fun i h => peak k i (Nat.le_of_lt_succ (Finset.mem_range.mp h))))
    _ = _ := by unfold term; rw [show 10*k-k=9*k by omega]; ring

theorem slack {n : ℕ} (hn : 300 ≤ n) : 16^n*((2*n+1)*28*625) < 17^n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    calc
      _ ≤ 16^n*((2*n+1)*28*625)*17 := by
        rw [pow_succ,mul_assoc,mul_assoc (16^n)]
        exact Nat.mul_le_mul_left _ (by omega)
      _ < _ := by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem exponent {n k j : ℕ} (hj : 15*j ≤ n) (hk : n+3*j ≤ 6*(k+2)) :
    85^n*28^j ≤ 56^n*25^(k+2) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hj
  by_contra! bad
  apply (Nat.not_le_of_lt (Nat.pow_lt_pow_left bad (by decide : 6 ≠ 0)))
  calc
    _ = (85^(15*6)*28^6)^j * (85^6)^u := by simp only [mul_pow,← pow_mul]; ring
    _ ≤ (56^(15*6)*25^18)^j * (56^6*25)^u := by
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide +kernel) j)
        (Nat.pow_le_pow_left (by decide) u)
    _ = (56^(15*j+u))^6 * 25^(15*j+u+3*j) := by simp only [mul_pow,← pow_mul]; ring
    _ ≤ _ := by
      rw [mul_pow,← pow_mul 25,mul_comm (k+2) 6]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)

end ModeBound

theorem minimal_binomial {n r j : ℕ} (hn : 300 ≤ n) (hj : 15*j ≤ n)
    (hr : n + 3*j ≤ 6*r + 6) (rn : r ≤ n) :
    28 * 4^n * 30^n < 3^n * (Nat.choose (2*n+1) r) * 28^(n-j) := by
  let k := (n+3*j)/6 - 1
  have hk : k ≤ r := by unfold k; omega
  have ht : 10*k ≤ 2*n := by unfold k; omega
  have hkr : (2*n+1).choose k ≤ (2*n+1).choose r := by
    clear hr
    induction r, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ r _ ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have lower : 25^k ≤ (2*n+1) * (2*n+1).choose r :=
    (ModeBound.tenth k).trans (Nat.mul_le_mul (by omega)
      ((Nat.choose_le_choose k (by omega)).trans hkr))
  have h1 := ModeBound.slack hn
  have h2 := ModeBound.exponent (k := k) hj (by unfold k; omega)
  have h3 : 85^n*28^j ≤ 56^n*((2*n+1)*(2*n+1).choose r)*625 := by
    rw [pow_add,← mul_assoc] at h2
    exact h2.trans (Nat.mul_le_mul_right 625 (Nat.mul_le_mul_left _ lower))
  have h4 := Nat.mul_lt_mul_of_lt_of_le h1 h3 (lt_of_lt_of_le (by positivity) h3)
  have h5 : 1360^n*28*28^j < 952^n*(2*n+1).choose r := by
    apply Nat.lt_of_mul_lt_mul_left (a := (2*n+1)*625)
    rw [show (1360:ℕ)=16*85 by decide,show (952:ℕ)=17*56 by decide,mul_pow,mul_pow]
    convert h4 using 1 <;> ring
  have h6 := Nat.mul_lt_mul_of_pos_left h5 (show 0 < 3^n * 28^(n-j) by positivity)
  apply Nat.lt_of_mul_lt_mul_left (a := 952^n)
  calc
    _ = 3^n * 28^(n-j) * (1360^n*28*28^j) := by
      calc
        _ = 28 * (952*4*30)^n := by simp only [mul_pow]; ring
        _ = 28 * (3*1360*28)^n := by rfl
        _ = _ := by
          rw [mul_pow,mul_pow,show (28:ℕ)^n = 28^(n-j)*28^j by rw [← pow_add,
            Nat.sub_add_cancel (show j ≤ n by omega)]]
          ring
    _ < _ := by convert h6 using 1; ring

end Synergetics.FCC

