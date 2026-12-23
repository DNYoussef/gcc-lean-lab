import Synergetics.WalkTwoWalls
import Synergetics.ScalarFaces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounding simultaneous hits on the two leading diagonal faces

Condition on the second diagonal direction. Among the letters giving
each value in that direction, at most a third have positive increment
toward the first face. A deterministic exponential bound on the two-wall
recurrence converts this into a bound on excluded words.

How often can a word rejected by the second diagonal wall also
fail the first test? Fix all increments toward the second wall.
The letters still vary independently, and at most one third of
the choices at each step advance toward the first wall.

This gives a comparison with [Hoeffding1963], Theorem 1, (2.3).
An exit requiring at least two fifths positive steps exceeds
the mean fraction by at least one fifteenth. For 300 or more
steps the resulting tail bound is below one seventh. Here
`bound` instead proves an integer inequality by induction on
the two-wall recurrence. Under the same length and margin
conditions, `J_six_sevenths` retains at least six sevenths of
the second-wall loss among words passing the first test.

References
[Hoeffding1963] Wassily Hoeffding.
Probability Inequalities for Sums of Bounded Random Variables.
Journal of the American Statistical Association 58(301), 13-30, 1963.
doi:10.1080/01621459.1963.10500830
-/
set_option autoImplicit false
namespace Synergetics.FCC.History.Scalar
noncomputable section

open TwoWalls (topRec diagRec diagonalLoss)

/-- Subtract the words that fail the second test alone from all words that fail it. -/
private def joint (n : Nat) (h j : Int) := loss n j - diagonalLoss n h j

/-- Moving the first wall outward can only reduce the number failing both tests. -/
private theorem joint_mono {h g : ℤ} (lh : h ≤ g) (j : ℤ) (n : ℕ) :
    joint n g j ≤ joint n h j := by
  have v : dropCount n (top h) (cap J j) ≤ dropCount n (top g) (cap J j) :=
    drop_mono _ (fun _ _ => by unfold top; omega)
  change diagonalLoss n h j <= diagonalLoss n g j at v
  unfold joint
  omega

/-- Split single-wall loss by the three possible first increments at a nonnegative margin. -/
private theorem loss_rec {j : ℤ} (hj : 0 ≤ j) (n : ℕ) :
    loss (n+1) j = 3 * (loss n (j-1) + 2*loss n j + loss n (j+1)) := by
  simp only [loss,topRec n j hj,pow_succ]
  push_cast
  ring

/-- A negative second margin fails immediately, so joint failure is just first-wall loss. -/
private theorem joint_neg {j : ℤ} (hj : j < 0) (n : ℕ) (h : ℤ) :
    joint n h j = loss n h := by
  have z := stay_fail n (top j) (by simp only [top,H]; omega)
  have w := stay_fail n (diag h j) (by simp only [diag,J]; omega)
  rw [joint,loss,diagonalLoss,z,w,loss]
  omega

/-- Combine one first-wall advance with two choices that keep the same margin. -/
private def triple (n : ℕ) (h j : ℤ) := joint n (h-1) j + 2*joint n h j

/-- Bound joint failure by grouping the two-wall recurrence according to the second increment. -/
private theorem joint_step {h j : ℤ} (hh : 0 ≤ h) (hj : 0 ≤ j) (n : ℕ) :
    joint (n+1) h j ≤ triple n h (j-1) + 2*triple n h j + triple n h (j+1) := by
  have u := joint_mono (show h ≤ h+1 by omega) j n
  have v := joint_mono (show h ≤ h+1 by omega) (j+1) n
  have w := joint_mono (show h-1 ≤ h by omega) (j+1) n
  unfold triple
  unfold joint at *
  rw [loss_rec hj,diagRec _ _ _ hh hj]
  omega

/-- With the second wall already breached, use four copies of the same three-term bound. -/
private theorem joint_step_neg {h j : ℤ} (hh : 0 ≤ h) (hj : j < 0) (n : ℕ) :
    joint (n+1) h j ≤ 4*triple n h j := by
  unfold triple
  rw [joint_neg hj,joint_neg hj,joint_neg hj,loss_rec hh]
  have u := loss_le (h := h) (j := h+1) n (by omega)
  have v := loss_le (h := h-1) (j := h) n (by omega)
  omega

/-- Propagate the exponential weights through one group of three choices. -/
private theorem triple_step (n : ℕ) (h j : ℤ) (hh : 0 ≤ h)
    (ih : ∀ r : ℤ, joint n r j * 9^n * 4^(r+1).toNat ≤ loss n j * 10^n * 3^(r+1).toNat) :
    triple n h j * 9^(n+1) * 4^(h+1).toNat ≤
      3 * (loss n j * 10^(n+1) * 3^(h+1).toNat) := by
  have a := ih (h-1)
  have b := ih h
  rw [sub_add_cancel] at a
  unfold triple
  rw [show (h+1).toNat = h.toNat + 1 by omega,pow_succ,pow_succ,pow_succ,pow_succ]
  rw [show (h+1).toNat = h.toNat + 1 by omega,pow_succ,pow_succ] at b
  linarith only [a,b]

/-- Bound joint loss by single loss times ten ninths per step and three quarters per required advance.
-/
private theorem bound (n : ℕ) (h j : ℤ) :
    joint n h j * 9^n * 4^(h+1).toNat ≤ loss n j * 10^n * 3^(h+1).toNat := by
  -- Induct for all margins, including ones that already exclude the starting point.
  induction n generalizing h j with
  | zero =>
    by_cases hh : 0 ≤ h
    · have e : stay 0 (diag h j) = stay 0 (top j) := by
        apply stay_congr
        intro p hp
        rw [reach_start hp]
        simp only [diag,H,J,top]
        omega
      have a : joint 0 h j = 0 := by
        simp only [joint,diagonalLoss,loss,e,stay_zero (top h) (by simp only [top,H]; omega),pow_zero]
        omega
      rw [a,zero_mul,zero_mul]
      exact mul_nonneg (mul_nonneg (loss_nonneg _ _) (by positivity)) (by positivity)
    · have z : joint 0 h j ≤ loss 0 j := sub_le_self _ (drop_nonneg 0 (top h) (cap J j))
      simpa [show (h+1).toNat = 0 by omega] using z
  | succ n ih =>
    by_cases hh : 0 ≤ h
    -- Apply the weighted estimate to each group in the next-step recurrence.
    · have tr (u : ℤ) := triple_step n h u hh (fun r => ih r u)
      by_cases hj : 0 ≤ j
      · have z := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (joint_step hh hj n) (by positivity : 0 ≤ (9:ℤ)^(n+1)))
          (by positivity : 0 ≤ (4:ℤ)^(h+1).toNat)
        rw [loss_rec hj]
        linarith only [z,tr (j-1),tr j,tr (j+1)]
      · have z := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (joint_step_neg hh (by omega : j < 0) n)
            (by positivity : 0 ≤ (9:ℤ)^(n+1)))
          (by positivity : 0 ≤ (4:ℤ)^(h+1).toNat)
        -- If the second wall fails at the start, all twelve letters contribute to that loss.
        have e : loss (n+1) j = 12*loss n j := by
          have zero : ¬ top j (0,0,0) := by simp only [top,H]; omega
          rw [loss,loss,stay_fail _ _ zero,stay_fail _ _ zero,pow_succ]
          push_cast
          ring
        rw [e]
        linarith only [z,tr j]
    · have u : joint (n+1) h j ≤ loss (n+1) j :=
        sub_le_self _ (drop_nonneg _ (top h) (cap J j))
      simp only [show (h+1).toNat = 0 by omega,pow_zero,mul_one]
      exact (mul_le_mul_of_nonneg_right u (by positivity)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by decide) (by decide) _) (loss_nonneg _ _))


/-- After 300 steps the fifth-power comparison absorbs the constant factor. -/
private theorem fixed_power_ratio (n : ℕ) (hn : 300 ≤ n) :
    (7:ℤ)^5 * (10^5*3^2)^n ≤ (9^5*4^2)^n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n _ ih =>
    rw [pow_succ _ n,pow_succ _ n,← mul_assoc]
    exact mul_le_mul ih (by decide) (by positivity) (by positivity)

/-- For lengths of at least 300, the exponential factor is at most one seventh
if five times the required advances is at least twice the length. -/
private theorem tail_ratio {n r : ℕ} (hn : 300 ≤ n) (hr : 2*n ≤ 5*r) :
    7 * (10:ℤ)^n * 3^r ≤ 9^n * 4^r := by
  -- Separate the excess above twice the length after multiplying the advance requirement by five.
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hr
  have e := mul_le_mul (fixed_power_ratio n hn)
    (pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 3) (by decide : (3:ℤ) ≤ 4) t)
    (by positivity) (by positivity)
  simp only [mul_pow,← pow_mul] at e
  apply le_of_pow_le_pow_left₀ (show 5 ≠ (0:ℕ) by decide) (by positivity)
  simp only [mul_pow,← pow_mul,Nat.mul_comm n 5,Nat.mul_comm r 5,ht,pow_add]
  linarith only [e]

/-- A stronger quantitative estimate near the square-exit regime.
All counts and inequalities are integral. -/
theorem J_six_sevenths {n : ℕ} {h : ℤ} (hn : 300 ≤ n)
    (far : 2*(n:ℤ) ≤ 5*(h+1)) (j : ℤ) :
    6 * loss n j ≤ 7 * dropCount n (top h) (cap J j) := by
  have e := bound n h j
  have r := tail_ratio (r := (h+1).toNat) hn (by omega)
  have a := mul_le_mul_of_nonneg_left r (loss_nonneg n j)
  -- Bound the simultaneous exclusions before subtracting them from the single-wall count.
  have z : 7 * joint n h j ≤ loss n j := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (9:ℤ)^n*4^(h+1).toNat)
    linarith only [a,e]
  change 6*loss n j <= 7*diagonalLoss n h j
  unfold joint at z
  omega

end
end Synergetics.FCC.History.Scalar
