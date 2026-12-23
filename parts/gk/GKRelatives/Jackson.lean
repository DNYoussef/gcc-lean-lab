import GKRelatives.Hilger

/-!
# Jackson q-calculus

Real q-differences away from the zero-step cases, the limit as q → 1,
and Jackson integrals along a contracting geometric orbit. The ordinary
ordered-series convergence theorem and the absolute-summability version
are separate to avoid imposing unconditional convergence by accident.

The q-difference is a secant slope between x and q*x. With x nonzero, moving
q towards one through other real values moves the second point towards x.
Where an ordinary derivative exists, this recovers it. Lean's division by
zero returns zero, so the raw formula at a zero step does not encode this limit.

For 0 < q < 1, each directed interval from q^(k+1)*x to q^k*x contributes
its signed length times the function value at q^k*x. Removing the initial
term leaves the same series starting at q*x. Applied to a q-difference,
the sum of n terms collapses to f(x) minus f(q^n*x).

Section 2 of [Tariboon2013] gives the quotient off zero, the shifted
product rule and the series for nonnegative x. It treats the derivative at
zero by a limit. Theorem 3.2(i) uses the same cancellation of shifted series
for an interval with a general base point. In part (ii) the display ends at
f(t). A nonzero constant has zero differences, so both endpoints matter.
Kac and Cheung, Quantum Calculus (2002), Thm. 20.1, pp. 73-74
(doi:10.1007/978-1-4613-0071-7), retain both for continuity at zero.
Here we separately assume summability to identify the unconditional sum.

## References
[Tariboon2013] J. Tariboon and S. K. Ntouyas, "Quantum calculus on finite intervals and
applications to impulsive difference equations", Advances in Difference Equations, 2013.
doi:10.1186/1687-1847-2013-282
-/

noncomputable section
open Filter Set Topology Finset
namespace GK.Jackson

/-- Use the change of function value divided by the step from x to q*x, with zero at a zero step. -/
def D (q : ℝ) (f : ℝ → ℝ) (x : ℝ) := (f (q*x) - f x) / (q*x - x)

/-- The q-number of n is the sum of the first n powers starting with one. It replaces n in the power
rule. -/
def number (q : ℝ) (n : ℕ) := ∑ k ∈ Finset.range n, q^k

variable {x q d : ℝ} {f g : ℝ → ℝ}

/-- If q differs from one and x is nonzero, the step factors into two nonzero numbers. -/
theorem step_ne (hq : q ≠ 1) (hx : x ≠ 0) : q*x - x ≠ 0 := by
  rw [← sub_one_mul]
  exact mul_ne_zero (sub_ne_zero.mpr hq) hx

/-- The quotient is the ordinary two-point slope, including the zero convention at coincident arguments.
-/
theorem slope_eq (q x : ℝ) (f : ℝ → ℝ) : D q f x = slope f x (q*x) :=
  (slope_def_field _ _ _).symm

/-- At nonzero x where f has derivative d, the q-differences tend to d as q tends to one with q unequal
to one. -/
theorem tendsto_derivative (hx : x ≠ 0) (h : HasDerivAt f d x) :
    Tendsto (fun q => D q f x) (𝓝[≠] 1) (𝓝 d) := by
  -- Approach x by scaling. Multiplication is continuous, and a nonzero step keeps the points distinct.
  have he : Tendsto (fun q : ℝ => q*x) (𝓝[≠] 1) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_id.mul continuous_const :
        Continuous (fun q : ℝ => q*x)).continuousWithinAt (s := {1}ᶜ) (x := 1)).tendsto
    · filter_upwards [eventually_mem_nhdsWithin] with q hq
      exact sub_ne_zero.mp (step_ne hq hx)
  -- The ordinary derivative controls slopes along every such punctured approach.
  simp only [slope_eq]
  exact (hasDerivAt_iff_tendsto_slope.mp h).comp he

/-- With q unequal to one the finite geometric sum telescopes after multiplication by q minus one. -/
theorem number_closed (hq : q ≠ 1) (n : ℕ) : number q n = (q^n - 1)/(q-1) :=
  (eq_div_iff (sub_ne_zero.mpr hq)).mpr (geom_sum_mul q n)

/-- At q equal to one there are n copies of one, so the q-number recovers the ordinary count. -/
@[simp] theorem number_one (n : ℕ) : number 1 n = n := by simp [number]

/-- At nonzero x and q unequal to one, the q-difference of the power with exponent n+1 equals
the q-number of n+1 times x to the power n. The coefficient can vanish, as for q = -1 and n = 1. -/
theorem D_pow (hq : q ≠ 1) (hx : x ≠ 0) (n : ℕ) :
    D q (fun z => z^(n+1)) x = number q (n+1) * x^n := by
  -- Clear the nonzero step. Both powers in the numerator contain the same power of x.
  rw [D, div_eq_iff (step_ne hq hx), mul_pow, pow_succ x n]
  -- Multiply the geometric-sum identity by that power to obtain the required numerator.
  have he : number q (n+1) * (q - 1) = q^(n+1)-1 := geom_sum_mul q (n+1)
  linear_combination -(x^n*x) * he

/-- The q-difference distributes over sums since both numerators share the same denominator. -/
theorem D_add (q x : ℝ) (f g : ℝ → ℝ) :
    D q (fun z => f z + g z) x = D q f x + D q g x := by
  unfold D
  ring

/-- In a product use g at x with the difference of f, and f at q*x with the difference of g. The mixed
terms cancel. -/
theorem D_mul (q x : ℝ) (f g : ℝ → ℝ) :
    D q (fun z => f z * g z) x = D q f x * g x + f (q*x) * D q g x := by
  unfold D
  ring

/-- The slope of g between the two output values of f times the q-difference of f gives the q-difference
of the composition. -/
theorem chain (q x : ℝ) (f g : ℝ → ℝ) :
    D q (g ∘ f) x = slope g (f x) (f (q*x)) * D q f x := by
  -- Expand both slopes to expose the change in f as a common factor.
  rw [slope_def_field]
  simp only [D, Function.comp_apply]
  -- If the inner values coincide both sides are zero. Otherwise cancel their nonzero difference.
  by_cases he : f (q*x) = f x
  · simp [he]
  rw [← mul_div_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr he)]

/-- At an allowed nonzero x, assume q differs from one, the forward jump is q*x and f is
continuous along the scale at x. Then its Hilger derivative is the Jackson difference. For positive x
and 0 < q < 1, q*x lies earlier. A forward jump from q*x to x, if available, uses the reciprocal ratio. -/
theorem hilger (T : Hilger.TimeScale) (ht : x ∈ T.carrier)
    (hs : Hilger.sigma T x = q*x) (hq : q ≠ 1) (hx : x ≠ 0)
    (hc : ContinuousWithinAt f T.carrier x) : Hilger.HasDelta T f (D q f x) x := by
  -- A genuine forward jump gives the Hilger quotient, and the given jump identifies its step.
  have h : Hilger.sigma T x ≠ x := by rw [hs]; exact sub_ne_zero.mp (step_ne hq hx)
  simpa only [Hilger.grain, hs, D] using Hilger.scattered_quotient ht h hc

/-- Weight the sample at q^k*x by the signed step from the next sample back to this one. -/
def term (q : ℝ) (f : ℝ → ℝ) (x : ℝ) (k : ℕ) :=
  (1-q) * (q^k * x) * f (q^k * x)

/-- The terms have unconditional sum y, meaning that sums over arbitrary finite sets of indices converge
to y as those sets grow by inclusion. -/
def HasIntegral (q : ℝ) (f : ℝ → ℝ) (x y : ℝ) := HasSum (term q f x) y

/-- Lean's total infinite sum of the weighted samples. It defaults to zero when the series is not
summable. -/
def integral (q : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∑' k, term q f x k

/-- An unconditional summation proof identifies the value of the total sum. -/
theorem HasIntegral.value {y : ℝ} (h : HasIntegral q f x y) : integral q f x = y :=
  HasSum.tsum_eq h

/-- For 0 < q < 1 and nonnegative x, continuity on the closed interval from zero to x gives absolute
summability. -/
theorem summable (hq : 0 < q) (hq' : q < 1) (hx : 0 ≤ x) (hf : ContinuousOn f (Icc 0 x)) :
    Summable (term q f x) := by
  -- Compactness bounds the values of f. Multiply this bound by each nonnegative geometric weight.
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply Summable.of_norm_bounded (g := fun k => (1-q) * x * M * q^k)
    ((summable_geometric_of_lt_one hq.le hq').mul_left _)
  intro k
  -- Every sample lies in the interval because each power of q lies between zero and one.
  have hm : q^k * x ∈ Icc 0 x := ⟨by positivity, mul_le_of_le_one_left hx
    (pow_le_one₀ hq.le hq'.le)⟩
  -- The weight needs no absolute value. Apply the bound and regroup the geometric factors.
  rw [term, norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hq'.le) hm.1)]
  refine (mul_le_mul_of_nonneg_left (hM _ hm) (mul_nonneg (sub_nonneg.mpr hq'.le) hm.1)).trans ?_
  exact le_of_eq (by ring)

/-- For summable terms, taking off the first sample leaves the integral starting at q*x. -/
theorem integral_step (hs : Summable (term q f x)) :
    integral q f x = (1-q)*x*f x + integral q f (q*x) := by
  rw [integral, hs.tsum_eq_zero_add, integral]
  simp only [term, pow_zero, one_mul, pow_succ, mul_assoc]

/-- If x is nonzero, q differs from one and the integral terms are summable, the q-difference of the
integral recovers f at x by cancellation of the tail. -/
theorem D_integral (hq : q ≠ 1) (hx : x ≠ 0) (hs : Summable (term q f x)) :
    D q (integral q f) x = f x := by
  rw [D, div_eq_iff (step_ne hq hx), integral_step hs]
  ring

/-- For 0 < q < 1 and nonzero x, the first n weighted q-differences telescope to the endpoint change. -/
theorem partial_D (hq : 0 < q) (hq' : q < 1) (hx : x ≠ 0) (f : ℝ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, term q (D q f) x k = f x - f (q^n * x) := by
  -- Each orbit point is nonzero. The weight is the negative of the step in the difference quotient.
  have he (k : ℕ) : term q (D q f) x k = f (q^k * x) - f (q^(k+1)*x) := by
    have h := step_ne hq'.ne (mul_ne_zero (pow_ne_zero k hq.ne') hx)
    rw [term, D, show q^(k+1)*x = q * (q^k*x) by rw [pow_succ']; ring,
        show (1-q) * (q^k*x) = -(q*(q^k*x) - q^k*x) by ring,
        neg_mul, mul_div_cancel₀ _ h, neg_sub]
  -- Cancellation leaves successive differences. Interior terms occur once with each sign.
  simp_rw [he]
  simpa using Finset.sum_range_sub' (fun k => f (q^k*x)) n

/-- For 0 < q < 1, nonzero x and f continuous at zero, the ordered sums of weighted differences converge
to f(x) - f(0). -/
theorem partial_D_limit (hq : 0 < q) (hq' : q < 1) (hx : x ≠ 0) (hf : ContinuousAt f 0) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, term q (D q f) x k) atTop (𝓝 (f x - f 0)) := by
  -- The geometric orbit tends to zero, so continuity fixes the endpoint left by telescoping.
  have h : Tendsto (fun n : ℕ => q^n*x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').mul_const x
  simp_rw [partial_D hq hq' hx]
  exact tendsto_const_nhds.sub (hf.tendsto.comp h)

/-- For 0 < q < 1, nonzero x and f continuous at zero, summability makes the integral of the difference
equal to f(x) - f(0) by uniqueness of the ordered limit. -/
theorem integral_D (hq : 0 < q) (hq' : q < 1) (hx : x ≠ 0) (hf : ContinuousAt f 0)
    (hs : Summable (term q (D q f) x)) : integral q (D q f) x = f x - f 0 :=
  tendsto_nhds_unique hs.hasSum.tendsto_sum_nat (partial_D_limit hq hq' hx hf)

/-- For 0 < q < 1 and any real x, integrating a natural power raises the degree by one and divides by the
q-number of the raised degree. -/
theorem integral_monomial (hq : 0 < q) (hq' : q < 1) (x : ℝ) (n : ℕ) :
    HasIntegral q (fun t => t^n) x (x^(n+1) / number q (n+1)) := by
  -- The new ratio q^(n+1) lies between zero and one, so the geometric sum exists.
  have hlt : q^(n+1) < 1 := pow_lt_one₀ hq.le hq' (Nat.succ_ne_zero n)
  have h := (hasSum_geometric_of_lt_one (pow_nonneg hq.le _) hlt).mul_left ((1-q)*x^(n+1))
  -- Collect the sample's n factors with the weight's one factor to obtain that ratio.
  have he : term q (fun t => t^n) x = fun i : ℕ => (1-q)*x^(n+1)*(q^(n+1))^i := by
    funext i
    rw [term, mul_pow, ← pow_mul q (n+1) i, mul_comm (n+1) i, pow_mul q i (n+1), pow_succ, pow_succ]
    ring
  -- Use the closed form for the q-number.
  rw [HasIntegral, he, number_closed hq'.ne]
  -- Reversing both subtraction orders gives the same quotient as the geometric sum.
  convert h using 1
  rw [div_div_eq_mul_div]
  rw [show 1 - q^(n+1) = -(q^(n+1)-1) by ring, inv_neg]
  ring

end GK.Jackson
