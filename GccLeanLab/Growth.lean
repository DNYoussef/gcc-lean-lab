import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# A finite bound from noisy growth rates

The telescoping identity in `GCC.gFTC` is exact even when the steps vary.
Here we bound a displacement when we know only the largest log step. We
work directly in real coordinates so the same estimate applies to a
positive sequence and to odds. No independence or probability law is
assumed. The bound grows with elapsed time and does not imply convergence.
-/

namespace GCC.Growth

/-- Each step can use the whole error allowance. Add the signed upper and
lower bounds separately, then exponentiate to return to a ratio. -/
theorem ratio (x : Nat -> Real) (hx : forall k, 0 < x k) (eps : Real) (n : Nat)
    (step : forall k, k < n -> abs (Real.log (x (k + 1)) - Real.log (x k)) <= eps) :
    And (Real.exp (-(n * eps)) <= x n / x 0) (x n / x 0 <= Real.exp (n * eps)) := by
  have bound : forall m, m <= n -> abs (Real.log (x m) - Real.log (x 0)) <= m * eps := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      intro hk
      -- The two displacements meet at log (x k), which cancels in the sum.
      have prior := abs_le.mp (ih (Nat.le_of_succ_le hk))
      have last := abs_le.mp (step k hk)
      rw [Nat.cast_succ, abs_le]
      constructor <;> linarith [prior.1, prior.2, last.1, last.2]
  -- Positivity makes the logarithm reversible at both endpoints.
  have ends := abs_le.mp (bound n le_rfl)
  have back : Real.exp (Real.log (x n) - Real.log (x 0)) = x n / x 0 := by
    rw [Real.exp_sub, Real.exp_log (hx n), Real.exp_log (hx 0)]
  rw [<- back]
  exact And.intro (Real.exp_le_exp.mpr ends.1) (Real.exp_le_exp.mpr ends.2)

/-- A bound on the log of each successive ratio gives a band around
the starting value, even when the direction of growth changes. -/
theorem log_steps (x : Nat -> Real) (hx : forall k, 0 < x k) (eps : Real) (n : Nat)
    (step : forall k, k < n -> abs (Real.log (x (k + 1) / x k)) <= eps) :
    And (Real.exp (-(n * eps)) <= x n / x 0) (x n / x 0 <= Real.exp (n * eps)) := by
  apply ratio x hx eps n
  intro k hk
  simpa only [Real.log_div (hx _).ne' (hx _).ne'] using step k hk

/-- For probabilities strictly between zero and one, log odds are ordinary
log coordinates of a positive sequence. Convert the ratio band to a band
on the final odds by multiplying through by the positive initial odds. -/
theorem odds (p : Nat -> Real) (hp : forall k, And (0 < p k) (p k < 1)) (eps : Real) (n : Nat)
    (step : forall k, k < n ->
      abs (Real.log (p (k + 1) / (1 - p (k + 1))) - Real.log (p k / (1 - p k))) <= eps) :
    And (p 0 / (1 - p 0) * Real.exp (-(n * eps)) <= p n / (1 - p n))
        (p n / (1 - p n) <= p 0 / (1 - p 0) * Real.exp (n * eps)) := by
  let x := fun k => p k / (1 - p k)
  have hx : forall k, 0 < x k := fun k => div_pos (hp k).1 (sub_pos.mpr (hp k).2)
  have band := ratio x hx eps n step
  have lo := mul_le_mul_of_nonneg_left band.1 (hx 0).le
  have hi := mul_le_mul_of_nonneg_left band.2 (hx 0).le
  have cancel : x 0 * (x n / x 0) = x n := by
    rw [<- mul_div_assoc, mul_comm, mul_div_assoc, div_self (hx 0).ne', mul_one]
  rw [cancel] at lo hi
  exact And.intro lo hi

/-- An upper multiplier on each positive step gives the geometric upper
bound. At a positive horizon the very first step forces a positive
multiplier, so Mathlib's `le_geom` applies without a separate sign premise. -/
theorem upper (x : Nat -> Real) (hx : forall k, 0 < x k) (r : Real) (n : Nat)
    (step : forall k, k < n -> x (k + 1) <= r * x k) :
    x n <= r ^ n * x 0 := by
  cases n with
  | zero => simp
  | succ n =>
    have positive := lt_of_lt_of_le (hx 1) (step 0 (Nat.succ_pos n))
    exact le_geom (nonneg_of_mul_nonneg_left positive.le (hx 0)) _ step

end GCC.Growth
