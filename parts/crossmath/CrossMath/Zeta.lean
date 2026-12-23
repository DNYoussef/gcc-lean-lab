import CrossMath.Analytic
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Power sums, including the exceptional constant power

Real Bernoulli polynomials give the normalized polynomial antidifference.
Evaluation at one uses the second convention for the first Bernoulli
number. This avoids a sign exception for the constant power.

For a normalized power sum, find a polynomial with the prescribed difference and zero integral
on a unit interval. Its value at one is the sum. In [Candelpergher2017], equations (1.18) and
(1.19), the interval starts at one. Here `power_zero` starts at zero and `power_shift` adds the
integral of the power from zero to the chosen origin. Thus the constant summand gives negative
one half at origin zero and positive one half at origin one.

The analytic identity in `power_zeta` comes from [MathlibZeta2026]. The convention giving
positive one half for the Bernoulli number of index one handles the constant case. For the
positive integers, `positive_integers` records ordinary divergence. The zeta function at
negative one gives negative one twelfth. Normalizing at origin one gives five twelfths.

References
[Candelpergher2017] B. Candelpergher, Ramanujan Summation of Divergent Series, Lecture Notes in
Mathematics 2185, Springer, 2017, doi:10.1007/978-3-319-63630-6.
[MathlibZeta2026] Mathlib contributors, Special values of Hurwitz and Riemann zeta functions,
Mathlib v4.28.0, NumberTheory.LSeries.HurwitzZetaValues, 2026.
-/
noncomputable section
namespace CrossMath.Divergence
open Polynomial

/-- Shifting the Bernoulli polynomial of degree n+1 by one adds (n+1) times x^n. -/
theorem bernoulli_shift (n : ℕ) (x : ℝ) :
    bernoulliFun (n+1) (x+1) = bernoulliFun (n+1) x + ((n:ℝ)+1)*x^n := by
  -- Prove an identity of rational polynomials before evaluating at any real input.
  have e : (Polynomial.bernoulli (n+1)).comp (1 + X) =
      Polynomial.bernoulli (n+1) + C ((n:ℚ)+1) * X^n := by
    -- Equality on the infinite set of natural numbers determines a polynomial over the
    -- rationals.
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro _ ⟨m, rfl⟩
    change ((Polynomial.bernoulli (n+1)).comp (1+X)).eval (m:ℚ) =
      (Polynomial.bernoulli (n+1) + C ((n:ℚ)+1) * X^n).eval (m:ℚ)
    -- At these inputs the library shift law applies directly.
    simp only [eval_comp, eval_add, eval_one, eval_X, eval_mul, eval_C, eval_pow,
      Polynomial.bernoulli_eval_one_add, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  -- Map the coefficients to the reals and evaluate the identity at the desired point.
  have h := congrArg (fun p : ℚ[X] => (p.map (algebraMap ℚ ℝ)).eval x) e
  rw [add_comm x 1]
  simpa only [bernoulliFun, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_add,
    Polynomial.map_natCast, eval_natCast, map_natCast, map_one, eval_add, eval_comp, eval_mul, eval_pow, eval_C, eval_one, eval_X] using h

/-- Use the Bernoulli number at index one above the power, with the sign convention from
evaluation at one. -/
def powerValue (n : ℕ) : ℝ := -(bernoulli' (n+1) : ℝ) / ((n:ℝ)+1)

/-- A negative multiple of the Bernoulli polynomial solves the difference equation with mean
zero on the unit interval starting at zero. -/
theorem power_zero (n : ℕ) : Ramanujan 0 (fun x => x^n) (powerValue n) := by
  -- Choose a negative multiple since this difference subtracts the shifted value.
  refine ⟨C (-(1 / ((n:ℝ)+1))) * (Polynomial.bernoulli (n+1)).map (algebraMap ℚ ℝ),
    ?_, ?_, ?_⟩
  · intro x
    simp only [eval_mul, eval_C]
    change -(1 / ((n:ℝ)+1)) * bernoulliFun (n+1) x -
      -(1 / ((n:ℝ)+1)) * bernoulliFun (n+1) (x+1) = x^n
    -- The degree is positive, so the scale cancels the multiplier from the shift.
    rw [bernoulli_shift]
    field_simp
    ring
  -- Moving the constant outside leaves the zero integral of a positive-degree Bernoulli
  -- polynomial.
  · simp only [zero_add, eval_mul, eval_C]
    change (∫ x : ℝ in (0)..1, -(1 / ((n:ℝ)+1)) * bernoulliFun (n+1) x) = 0
    rw [intervalIntegral.integral_const_mul,
      integral_bernoulliFun_eq_zero (Nat.succ_ne_zero n), mul_zero]
  -- Evaluation at one selects the Bernoulli convention with positive one half at index one.
  · rw [eval_mul, eval_C, Polynomial.eval_one_map, Polynomial.bernoulli_eval_one,
      eq_ratCast, powerValue]
    ring

/-- The library formula at a nonpositive integer gives exactly the origin-zero value in the
complex numbers. -/
theorem power_zeta (n : ℕ) : (powerValue n : ℂ) = riemannZeta (-(n:ℂ)) := by
  -- The primed library formula includes zero. Only the coercions from real to complex remain.
  rw [riemannZeta_neg_nat_eq_bernoulli', powerValue]
  push_cast
  rfl

/-- Changing the start of the unit interval adds the integral of the summand between the
origins. -/
theorem power_shift (n : ℕ) {a s : ℝ} :
    Ramanujan a (fun x => x^n) s ↔
      s = powerValue n + a^(n+1) / ((n:ℝ)+1) := by
  have calcVal {t : ℝ} (h : Ramanujan a (fun x => x^n) t) :
      t = powerValue n + a^(n+1) / ((n:ℝ)+1) := by
    -- Compare with the value at zero and integrate the power explicitly.
    have eq := (power_zero n).change_origin h
    rw [integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero] at eq
    linarith
  refine ⟨calcVal, fun h => ?_⟩
  -- For the converse, take the existing polynomial solution and identify its value by this
  -- calculation.
  obtain ⟨t, ht, _⟩ := polynomial_sum a (X^n)
  simp only [eval_pow, eval_X] at ht
  rwa [h, ← calcVal ht]

/-- Three different statements about the sequence of positive integers. -/
theorem positive_integers :
    (∀ s, ¬Filter.Tendsto (partialSum (fun n => (n:ℝ)+1)) Filter.atTop (nhds s)) ∧
    riemannZeta (-1) = -1/12 ∧ Ramanujan 1 id (5/12) := by
  -- Ordinary divergence and the result at origin one are already available.
  refine ⟨positives_diverge, ?_, positives_origin_one⟩
  -- The zeta formula at power one uses the second Bernoulli number, one sixth.
  have h := power_zeta 1
  norm_num [powerValue, bernoulli'_two] at h
  simpa only [neg_div] using h.symm

end CrossMath.Divergence
