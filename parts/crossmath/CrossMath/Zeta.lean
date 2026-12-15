import CrossMath.Analytic
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Power sums, including the exceptional constant power

Real Bernoulli polynomials give the normalized polynomial antidifference.
Evaluation at one uses the second convention for the first Bernoulli
number. This avoids a sign exception for the constant power.
-/
noncomputable section
namespace CrossMath.Divergence
open Polynomial

theorem bernoulli_shift (n : ℕ) (x : ℝ) :
    bernoulliFun (n+1) (x+1) = bernoulliFun (n+1) x + ((n:ℝ)+1)*x^n := by
  have e : (Polynomial.bernoulli (n+1)).comp (1 + X) =
      Polynomial.bernoulli (n+1) + C ((n:ℚ)+1) * X^n := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro _ ⟨m, rfl⟩
    change ((Polynomial.bernoulli (n+1)).comp (1+X)).eval (m:ℚ) =
      (Polynomial.bernoulli (n+1) + C ((n:ℚ)+1) * X^n).eval (m:ℚ)
    simp only [eval_comp, eval_add, eval_one, eval_X, eval_mul, eval_C, eval_pow,
      Polynomial.bernoulli_eval_one_add, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  have h := congrArg (fun p : ℚ[X] => (p.map (algebraMap ℚ ℝ)).eval x) e
  rw [add_comm x 1]
  simpa only [bernoulliFun, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_add,
    Polynomial.map_natCast, eval_natCast, map_natCast, map_one, eval_add, eval_comp, eval_mul, eval_pow, eval_C, eval_one, eval_X] using h

def powerValue (n : ℕ) : ℝ := -(bernoulli' (n+1) : ℝ) / ((n:ℝ)+1)

theorem power_zero (n : ℕ) : Ramanujan 0 (fun x => x^n) (powerValue n) := by
  refine ⟨C (-(1 / ((n:ℝ)+1))) * (Polynomial.bernoulli (n+1)).map (algebraMap ℚ ℝ),
    ?_, ?_, ?_⟩
  · intro x
    simp only [eval_mul, eval_C]
    change -(1 / ((n:ℝ)+1)) * bernoulliFun (n+1) x -
      -(1 / ((n:ℝ)+1)) * bernoulliFun (n+1) (x+1) = x^n
    rw [bernoulli_shift]
    field_simp
    ring
  · simp only [zero_add, eval_mul, eval_C]
    change (∫ x : ℝ in (0)..1, -(1 / ((n:ℝ)+1)) * bernoulliFun (n+1) x) = 0
    rw [intervalIntegral.integral_const_mul,
      integral_bernoulliFun_eq_zero (Nat.succ_ne_zero n), mul_zero]
  · rw [eval_mul, eval_C, Polynomial.eval_one_map, Polynomial.bernoulli_eval_one,
      eq_ratCast, powerValue]
    ring

theorem power_zeta (n : ℕ) : (powerValue n : ℂ) = riemannZeta (-(n:ℂ)) := by
  rw [riemannZeta_neg_nat_eq_bernoulli', powerValue]
  push_cast
  rfl

theorem power_shift (n : ℕ) {a s : ℝ} :
    Ramanujan a (fun x => x^n) s ↔
      s = powerValue n + a^(n+1) / ((n:ℝ)+1) := by
  have calcVal {t : ℝ} (h : Ramanujan a (fun x => x^n) t) :
      t = powerValue n + a^(n+1) / ((n:ℝ)+1) := by
    have eq := (power_zero n).change_origin h
    rw [integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero] at eq
    linarith
  refine ⟨calcVal, fun h => ?_⟩
  obtain ⟨t, ht, _⟩ := polynomial_sum a (X^n)
  simp only [eval_pow, eval_X] at ht
  rwa [h, ← calcVal ht]

/-- Three different statements about the sequence of positive integers. -/
theorem positive_integers :
    (∀ s, ¬Filter.Tendsto (partialSum (fun n => (n:ℝ)+1)) Filter.atTop (nhds s)) ∧
    riemannZeta (-1) = -1/12 ∧ Ramanujan 1 id (5/12) := by
  refine ⟨positives_diverge, ?_, positives_origin_one⟩
  have h := power_zeta 1
  norm_num [powerValue, bernoulli'_two] at h
  simpa only [neg_div] using h.symm

end CrossMath.Divergence
