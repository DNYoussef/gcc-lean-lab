import GrossmanKatz.Base

/-!
# Averages and means

Jane Grossman, Michael Grossman and Robert Katz, *Averages* (1983),
§§1.2–1.5, 2.2–2.4, 3.5–3.8, 4.2–4.6, 5.2 and 6.2–6.4.

Samples are indexed by a finite set of *indices*, so repeated values count
with multiplicity. `weighted` accepts real weights in decoded coordinates.
`weightedOf` accepts weights in the same arithmetic as the observations.
The intended case is positive total mass with nonnegative individual weights.
All finite-sample inequalities are in the generated order unless indicated.

The two-input star-mean averages the identity function over an interval.
When the argument and value realms differ, use a map that acts as the
identity on the interval, e.g. `Subtype.val` or `positivePart` below.

## What this file proves

An "average" of a real function f over an interval [a, b] is the integral of f divided by the
length b - a. With a scale alpha on the input and beta on the output, the generated average is
`average alpha beta f a b`: decode to real coordinates, average there, encode back. The
file proves, for these generated averages and for finite weighted samples:

* Finite samples (`weighted`, `mean`): the weighted center is the unique value with vanishing
  weighted residual (`weighted_iff_balance`) and the unique minimizer of the weighted sum of
  squared distances in coordinates (`weighted_iff_minimizes`, via the exact decomposition
  `squaredLoss_decomposition`). It respects constants, scaling of the weights, sums and bounds
  (`weighted_const`, `weighted_scale`, `weighted_add`, `weighted_mem_Icc`).
* Geometric scale: the weighted geometric mean is the product of powers
  (`weighted_geometric_eq_prod`), is at most the weighted arithmetic mean
  (`weighted_geometric_le_arithmetic`), and is the limit of the power means as the power tends
  to zero (`tendsto_weighted_power_zero`, `tendsto_power_mean`).
* Intervals: the average is symmetric in its endpoints (`average_symm`). With strictly increasing
  decoded endpoints and a continuous coordinate function on the closed coordinate interval, it
  equals a value of the function at a point strictly between the endpoints in the generated
  order (`average_exists`); `average_exists_original` gives an ordinary-order version under
  continuity of the two decoded maps on the original interval and order and topology assumptions.
* Two-input means, for distinct inputs: the classical star mean of distinct reals is (x + y)/2
  and the bigeometric star mean of distinct positive reals is sqrt(x y); the two mixed-scale
  averages give the logarithmic mean (y - x)/(log y - log x) and the identric mean
  exp((y log y - x log x)/(y - x) - 1). The mixed-scale maps keep the underlying real value on
  the interval (`arithmetic_pair`, `bigeometric_pair`, `logarithmic_pair`, `identric_pair`).
* Characterization (`IsAverage`): for a fixed positive additive interval mass, the three laws
  (constants, pointwise order on continuous functions, splitting over adjacent intervals with
  that mass) determine at most one value for each continuous function on a < b
  (`IsAverage.unique`). When the mass is the integral of a positive continuous weight, the
  weighted integral average satisfies the laws and is therefore that value
  (`weighted_average_unique`). No linearity or smoothness is assumed.

## Idea of the argument

Everything is moved to real coordinates with `decode_weighted` and `average`, where classical
tools apply: Jensen-type inequalities from Mathlib, the definition of the derivative, the mean
value theorem and the intermediate value theorem. The characterization is an epsilon argument:
uniform continuity makes two candidate operators agree up to epsilon on short intervals. When
two adjacent intervals are joined, the errors are multiplied by their positive masses, and
additivity makes the sum at most the whole mass times epsilon, so dividing by that mass keeps
the same bound; bisecting repeatedly carries it to any interval.

## How the route compares with the literature

Statement. The sample means and the power-mean inequality are classical;
[WikiGeneralizedMean2026] lists the special cases (harmonic, geometric, arithmetic, quadratic),
the limit of the power mean as the exponent tends to 0, and the inequality between power
means for increasing exponent. The logarithmic mean (x - y)/(ln x - ln y) and its bounds between
the geometric and arithmetic means are in [WikiLogMean2026] (Definition and Inequalities
sections) and [JamesonMercer2019]. The identric mean is the exponential of the average of ln over
the interval ([QiZhangLi2013], Eq. (1.14)). `starMean_same` gives the two-input quasi-arithmetic
mean of [WikiQuasiArith2026] when alpha.symm is a continuous injective real generator on the
interval of observations. That the average of a continuous function over an interval is a value of
the function at an interior point is the first mean value theorem for integrals
([WikiMeanValue2026], section on mean value theorems for definite integrals; the proof there
was read only in summary). The book [GrossmanGrossmanKatz1983] is the source named for the
section numbers in the first lines; we saw only a catalogue entry and a review notice for
it, so we did not check those section numbers against the book (the same applies to every
section number of *Averages* quoted below).

Route. The limit of the power means is proved in [WikiGeneralizedMean2026] by writing the mean as
exp(log(sum of w x^p)/p) and applying L'Hopital's rule to the exponent, after normalising the
weights to sum to 1. Lean takes a variant: `tendsto_weighted_power_zero` identifies the exponent
as a difference quotient of log (sum w x^p / sum w) at p = 0, where the inside equals 1, and
uses the definition of the derivative in place of L'Hopital's rule. It divides by the total
weight inside the logarithm, so the supplied weights need only have a nonzero sum. The
interior-point result `average_exists` is the ordinary mean value theorem applied to the running
integral of the coordinate function. The summary of [WikiMeanValue2026] we saw mentions bounding
the average by the minimum and maximum and applying the intermediate value theorem; the full
proof was unavailable for comparison. For
the characterization by constants, monotonicity and splitting (`IsAverage`) we did not find this
stated or proved in the sources consulted; the closest source opened, [Merkle2015], assumes
linearity, the value c on a constant c, and a strengthened positivity condition for a functional
on a family of functions, and proves a mean value theorem, not that constants,
monotonicity and splitting determine the integral, and [WikiQuasiArith2026] lists properties of
f-means of finite samples without this statement. No comparison of routes is made for it. Caution:
determining the integral by normalisation on constants, monotonicity and additivity over
adjacent intervals is a standard axiomatic description of the integral in textbook treatments,
and Grossman and Katz build their averages from laws of this kind; the uniqueness proved here
should be read as a formal check of that classical idea.

Scope. The constant and balance laws need a nonzero total weight; the minimization and bounds
results need a positive total weight, and the bounds also need nonnegative individual weights.
Several algebraic identities hold even at zero total weight because Lean totalizes division.
Star means are intended for distinct endpoints; at equal endpoints the definition returns
`beta 0`, because the decoded integral and interval length are both zero and Lean sets 0/0 to
zero. The characterization compares operators only on a < b and on functions continuous on
[a, b]; the laws leave the value at equal endpoints free.

## References

* [GrossmanGrossmanKatz1983] J. Grossman, M. Grossman and R. Katz, "Averages: A New Approach",
  Archimedes Foundation, 1983 (HathiTrust record 000368451, catalogue entry only; a review
  notice appeared in The Mathematical Gazette 68 (1984) 70-71).
* [WikiGeneralizedMean2026] Wikipedia contributors, "Generalized mean", Wikipedia, 2026.
* [WikiLogMean2026] Wikipedia contributors, "Logarithmic mean", Wikipedia, 2026.
* [WikiQuasiArith2026] Wikipedia contributors, "Quasi-arithmetic mean", Wikipedia, 2026.
* [WikiMeanValue2026] Wikipedia contributors, "Mean value theorem", Wikipedia, 2026.
* [JamesonMercer2019] G. Jameson and P. R. Mercer, "The Logarithmic Mean Revisited", American
  Mathematical Monthly, 2019, doi:10.1080/00029890.2019.1605799.
* [QiZhangLi2013] F. Qi, X.-J. Zhang and W.-H. Li, "Integral representations of the weighted
  geometric mean and the logarithmic mean", arXiv:1303.3122 (2013).
* [Merkle2015] M. Merkle, "An axiomatic integral and a multivariate mean value theorem",
  arXiv:1506.05551 (2015).
-/

noncomputable section
open MeasureTheory Set Topology Filter
namespace GK.Means

variable {A B ι : Type*}

section Samples

variable (β : Scale B) (s : Finset ι) (w : ι → ℝ) (y : ι → B)

/-- Weighted average of the observations y_i with real weights w_i: decode each observation to
z_i = `beta.symm (y i)`, form (sum of w_i z_i) / (sum of w_i) in the reals, and encode it with
`beta`. The total weight should be nonzero; if it is zero, Lean returns `beta 0`. -/
def weighted : B :=
  β ((∑ i ∈ s, w i * β.symm (y i)) / ∑ i ∈ s, w i)

/-- Weighted average when the weights v_i are themselves numbers of the same arithmetic as the
observations: decode the weights with `beta.symm` and use `weighted`. -/
def weightedOf (v : ι → B) (y : ι → B) : B :=
  weighted β s (fun i => β.symm (v i)) y

/-- The finite natural average: all weights equal to 1, so the sum of the decoded values
divided by the number of indices. Use nonempty index sets. -/
def mean : B := weighted β s (fun _ => 1) y

/-- Decoding the weighted average gives the usual real quotient of sums. -/
@[simp] theorem decode_weighted :
    β.symm (weighted β s w y) = (∑ i ∈ s, w i * β.symm (y i)) / ∑ i ∈ s, w i := by
  simp [weighted]

/-- Decoding the natural average gives the usual real average: sum divided by the count. -/
@[simp] theorem decode_mean :
    β.symm (mean β s y) = (∑ i ∈ s, β.symm (y i)) / s.card := by
  simp [mean]

/-- Weights supplied as encoded reals `beta (w i)` give the real-weight average with weights w. -/
@[simp] theorem weightedOf_encode :
    weightedOf β s (fun i => β (w i)) y = weighted β s w y := by
  simp [weightedOf]

/-- Weights all equal to the number one of the arithmetic give the natural average. -/
@[simp] theorem weightedOf_one :
    weightedOf β s (fun _ => β 1) y = mean β s y := by
  simp [weightedOf, mean]

/-- The weighted average of a constant is that constant, if the total weight is nonzero (the
weights factor out of the sum and cancel against the denominator). -/
theorem weighted_const (h : (∑ i ∈ s, w i) ≠ 0) (b : B) :
    weighted β s w (fun _ => b) = b := by
-- Decode to the reals, where the sum of w_i * b factors as b * sum w_i, then cancel sum w_i.
  apply β.symm.injective
  rw [decode_weighted, ← Finset.sum_mul, mul_div_cancel_left₀ _ h]

/-- The natural average of a constant over a nonempty index set is that constant. -/
theorem mean_const (hs : s.Nonempty) (b : B) : mean β s (fun _ => b) = b := by
-- The weights are all 1, and their total, the number of indices, is nonzero for a nonempty set.
  apply weighted_const
  simpa using (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs) : (s.card : ℝ) ≠ 0)

/-- Multiplying every weight by the same nonzero real c does not change the weighted average:
c cancels between numerator and denominator. -/
theorem weighted_scale (c : ℝ) (hc : c ≠ 0) :
    weighted β s (fun i => c * w i) y = weighted β s w y := by
  apply β.symm.injective
-- Pull the common factor c out of both sums, then cancel it.
  simp only [decode_weighted, mul_assoc, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hc]

/-- The weighted average of a sum is the sum of the weighted averages, with the sum taken in the
generated arithmetic: in coordinates the weighted average is linear. -/
theorem weighted_add (z : ι → B) :
    weighted β s w (fun i => add β (y i) (z i)) =
      add β (weighted β s w y) (weighted β s w z) := by
  apply β.symm.injective
-- Decoded, the claim is that the weighted average of y + z is the sum of the averages: split
-- the sum of w * (y + z) into two sums and divide each by the total weight.
  simp [add, mul_add, Finset.sum_add_distrib, add_div]

/-- The weighted average of a difference is the difference of the weighted averages, in the
generated arithmetic (linearity in coordinates, as for sums). -/
theorem weighted_sub (z : ι → B) :
    weighted β s w (fun i => sub β (y i) (z i)) =
      sub β (weighted β s w y) (weighted β s w z) := by
  apply β.symm.injective
-- Same as for sums: split the sum of w * (y - z) and divide each part by the total weight.
  simp [sub, mul_sub, Finset.sum_sub_distrib, sub_div]

/-- Multiplying every observation by a fixed number b, in the generated arithmetic, multiplies the
weighted average by b: the constant factor comes out of the sum. -/
theorem weighted_mul_const (b : B) :
    weighted β s w (fun i => mul β (y i) b) = mul β (weighted β s w y) b := by
  apply β.symm.injective
-- Decode both sides, then move the constant factor out of the sum (ring finishes the
-- rearrangement of products, an identity in the reals).
  simp only [mul, decode_weighted, Equiv.symm_apply_apply, ← mul_assoc, ← Finset.sum_mul]
  ring

/-- A weighted average with nonnegative weights and positive total lies between the smallest and
largest bound of the observations: if every decoded observation is in [l, u], so is the decoded
average. (Without nonnegative weights this fails.) -/
theorem weighted_mem_Icc (hw : ∀ i ∈ s, 0 ≤ w i) (hm : 0 < ∑ i ∈ s, w i)
    {l u : ℝ} (hy : ∀ i ∈ s, β.symm (y i) ∈ Icc l u) :
    β.symm (weighted β s w y) ∈ Icc l u := by
-- The average is in [l, u] iff l * (total weight) <= sum w y <= u * (total weight), since the
-- total weight is positive.
  rw [decode_weighted, Set.mem_Icc, le_div_iff₀ hm, div_le_iff₀ hm]
-- Write each bound times the total weight as a sum of w_i * bound, so the two sides compare
-- term by term.
  rw [mul_comm l, mul_comm u, Finset.sum_mul, Finset.sum_mul]
-- Compare termwise: w_i * l <= w_i * y_i and w_i * y_i <= w_i * u, because w_i >= 0 and
-- l <= y_i <= u; then add over i.
  exact ⟨Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hy i hi).1 (hw i hi),
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hy i hi).2 (hw i hi)⟩

/-- The natural average of a nonempty sample lies between its decoded bounds. -/
theorem mean_mem_Icc (hs : s.Nonempty) {l u : ℝ} (hy : ∀ i ∈ s, β.symm (y i) ∈ Icc l u) :
    β.symm (mean β s y) ∈ Icc l u :=
  weighted_mem_Icc β s (fun _ => 1) y (fun _ _ => zero_le_one)
    (Finset.sum_pos (fun _ _ => one_pos) hs) hy

/-- The weighted center is the unique value b with vanishing weighted residual: b equals the
weighted average exactly when the sum of w_i * (z - z_i) is zero, where z and z_i are the real
coordinates of b and y_i. The total weight must
be nonzero. This is the balance-point (center of mass) description of the average. -/
theorem weighted_iff_balance (h : (∑ i ∈ s, w i) ≠ 0) (b : B) :
    b = weighted β s w y ↔ ∑ i ∈ s, w i * (β.symm b - β.symm (y i)) = 0 := by
-- Decode both sides; then b' = (sum w y) / (sum w) is the same as b' * (sum w) = sum w y,
-- which is sum w * (b' - y) = 0 after distributing and moving terms.
  rw [← β.symm.injective.eq_iff, decode_weighted, eq_div_iff h, mul_comm]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_eq_zero]

/-- Weighted sum of squared distances from a candidate b to the observations, in real coordinates:
the sum of w_i * (b - y_i)^2 for decoded b and y_i. -/
def squaredLoss (b : B) : ℝ :=
  ∑ i ∈ s, w i * (β.symm b - β.symm (y i)) ^ 2

/-- The loss at an arbitrary candidate b minus the loss at the weighted average m is the total
weight times (b - m)^2, with decoded values. It is the parallel-axis (bias-variance) identity:
the cross term vanishes because m has zero weighted residual. It needs only a nonzero total
weight; the difference is an excess only when the total weight is positive. -/
theorem squaredLoss_decomposition (h : (∑ i ∈ s, w i) ≠ 0) (b : B) :
    squaredLoss β s w y b =
      squaredLoss β s w y (weighted β s w y) +
        (∑ i ∈ s, w i) * (β.symm b - β.symm (weighted β s w y)) ^ 2 := by
-- m is the weighted average. Its weighted residual vanishes (`weighted_iff_balance`).
  let m := weighted β s w y
  have hz := (weighted_iff_balance β s w y h m).mp rfl
  -- Expand (b - y)^2 = (m - y)^2 + (b - m)^2 + 2 (b - m)(m - y) and sum with weights w_i:
  -- the three sums are the loss at m, (total weight) * (b - m)^2, and 2 (b - m) times the
  -- weighted residual of m. The last sum is zero, which is the second step.
  calc
    _ = squaredLoss β s w y m + (∑ i ∈ s, w i) * (β.symm b - β.symm m) ^ 2 +
        (2 * (β.symm b - β.symm m)) * ∑ i ∈ s, w i * (β.symm m - β.symm (y i)) := by
          -- Distribute the sums over the three terms, and check termwise by ring that the
          -- expansion of the square is correct.
          unfold squaredLoss
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
    -- The weighted residual of m is zero (`hz`), so the cross term disappears.
    _ = _ := by rw [hz, mul_zero, add_zero]

/-- The weighted average is the unique minimizer of the weighted sum of squared distances: b is
the average exactly when no candidate c has smaller loss. Positive total weight suffices (the
individual weights may have either sign). -/
theorem weighted_iff_minimizes (hm : 0 < ∑ i ∈ s, w i) (b : B) :
    b = weighted β s w y ↔ ∀ c : B, squaredLoss β s w y b ≤ squaredLoss β s w y c := by
  constructor
  -- If b is the center, the decomposition gives loss(c) = loss(b) + (total weight) * (c - b)^2,
  -- which is at least loss(b) because the total weight is positive.
  · rintro rfl c
    rw [squaredLoss_decomposition β s w y hm.ne' c]
    exact le_add_of_nonneg_right (mul_nonneg hm.le (sq_nonneg _))
  -- Conversely, if b minimizes, compare with the center m: loss(b) = loss(m) + (total weight) *
  -- (b - m)^2 <= loss(m) forces (b - m)^2 <= 0. If b were different from m the square would
  -- be positive, a contradiction.
  · intro h
    specialize h (weighted β s w y)
    rw [squaredLoss_decomposition β s w y hm.ne' b] at h
    by_contra hb
    have hp := mul_pos hm (sq_pos_of_ne_zero (sub_ne_zero.mpr (β.symm.injective.ne hb)))
    exact (not_lt_of_ge h) (lt_add_of_pos_right _ hp)

end Samples

section Geometric

variable (s : Finset ι) (w : ι → ℝ) (x : ι → Pos)

/-- The logarithm of the weighted geometric mean is the weighted average of the logarithms
(this is `decode_weighted` for the geometric scale, where decoding is log). -/
theorem weighted_geometric_log :
    Real.log (weighted geometric s w x).val =
      (∑ i ∈ s, w i * Real.log (x i).val) / ∑ i ∈ s, w i :=
  decode_weighted geometric s w x

/-- When the weights v_i are themselves geometric numbers, the classical weights are log v_i, and
the weighted geometric mean is exp of the log-weighted average of the logarithms. Weights v_i > 1
correspond to positive classical weights. -/
theorem weightedOf_geometric (v : ι → Pos) :
    (weightedOf geometric s v x).val =
      Real.exp ((∑ i ∈ s, Real.log (v i).val * Real.log (x i).val) /
        ∑ i ∈ s, Real.log (v i).val) := rfl

/-- The weighted geometric mean is the product of the powers x_i ^ w_i, raised to the power
1 / (total weight). The identity also holds at zero total weight, where the exponent is 0 and
both sides evaluate to 1. -/
theorem weighted_geometric_eq_prod :
    (weighted geometric s w x).val =
      (∏ i ∈ s, (x i).val ^ w i) ^ (∑ i ∈ s, w i)⁻¹ := by
-- Each power x_i ^ w_i is positive, so the product is positive and logarithms are defined.
  have hp (i : ι) := Real.rpow_pos_of_pos (x i).property (w i)
-- Write the right side as exp (log (product) * (1 / total)); the logarithm of a product of
-- positive numbers is the sum of the logarithms, and log (x ^ w) = w * log x.
  rw [Real.rpow_def_of_pos (Finset.prod_pos fun i _ => hp i),
    Real.log_prod (fun i _ => (hp i).ne')]
  have hl (i : ι) := Real.log_rpow (x i).property (w i)
  simp only [weighted, geometric_apply, geometric_symm, hl, div_eq_mul_inv]

/-- For a nonempty sample of size n, the natural geometric mean is the n-th root of the product.
For an empty sample Lean's formula evaluates to 1. -/
theorem mean_geometric_eq_prod :
    (mean geometric s x).val = (∏ i ∈ s, (x i).val) ^ (s.card : ℝ)⁻¹ := by
  simp [mean, weighted_geometric_eq_prod]

/-- Weighted AM-GM: with nonnegative weights and positive total weight, the weighted geometric
mean of positive numbers is at most their weighted arithmetic mean. This is Mathlib's weighted
inequality of arithmetic and geometric means, rewritten with `weighted_geometric_eq_prod`. -/
theorem weighted_geometric_le_arithmetic
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : 0 < ∑ i ∈ s, w i) :
    (weighted geometric s w x).val ≤ weighted classical s w (fun i => (x i).val) := by
-- Rewrite the geometric side as a product of powers, which is the form of Mathlib's AM-GM
-- inequality (`Real.geom_mean_le_arith_mean`); the data are positive, so nonnegative.
  rw [weighted_geometric_eq_prod]
  exact Real.geom_mean_le_arith_mean s w (fun i => (x i).val) hw hm
    (fun i _ => (x i).property.le)

/-- AM-GM for a nonempty sample: the natural geometric mean is at most the natural arithmetic
mean. The case of weights all equal to 1 of `weighted_geometric_le_arithmetic`. -/
theorem mean_geometric_le_arithmetic (hs : s.Nonempty) :
    (mean geometric s x).val ≤ mean classical s (fun i => (x i).val) :=
  weighted_geometric_le_arithmetic s _ x (fun _ _ => zero_le_one)
    (Finset.sum_pos (fun _ _ => one_pos) hs)

/-- The weighted geometric mean of a pointwise product is the product of the weighted geometric
means, for arbitrary real weights: the logarithm turns the product into
a sum, and weighted averaging is linear. -/
theorem geometric_products (y : ι → Pos) :
    (weighted geometric s w
      (fun i => ⟨(x i).val * (y i).val, mul_pos (x i).property (y i).property⟩)).val =
      (weighted geometric s w x).val * (weighted geometric s w y).val := by
-- Unfold to exp of a weighted average of logs; log (x y) = log x + log y for positive x, y.
  simp only [weighted, geometric_apply, geometric_symm]
  have hl (i : ι) := Real.log_mul (x i).property.ne' (y i).property.ne'
-- Replace each log of a product by a sum of logs, then split the weighted sum and use
-- exp (u + v) = exp u * exp v.
  simp_rw [hl]
  simp [mul_add, Finset.sum_add_distrib, add_div, Real.exp_add]

/-- Weighted power means tend to the weighted geometric mean as the usual power-mean exponent q
tends to zero from either side (q different from 0). Only a nonzero total weight is assumed;
the observations are positive and the base g(q) = sum w x^q / sum w is continuous with g(0) = 1,
so g(q) stays positive near zero, where the real power agrees with exp (log g(q) / q). -/
theorem tendsto_weighted_power_zero (hm : (∑ i ∈ s, w i) ≠ 0) :
    Filter.Tendsto
      (fun q : ℝ => ((∑ i ∈ s, w i * (x i).val ^ q) / ∑ i ∈ s, w i) ^ q⁻¹)
      (𝓝[≠] 0) (𝓝 (weighted geometric s w x).val) := by
  -- Since g is continuous and g(0) = 1, g(q) is positive for q close to zero. For such q with
  -- q != 0, the logarithm of g(q)^(1/q) is the difference quotient of log g at zero. It tends to
  -- g'(0), the weighted average of the logarithms. Exponentiating gives the weighted geometric
  -- mean.
  let g (q : ℝ) := (∑ i ∈ s, w i * (x i).val ^ q) / ∑ i ∈ s, w i
-- At q = 0 each x ^ 0 is 1, so g 0 = (sum w) / (sum w) = 1 for a nonzero total weight.
  have h0 : g 0 = 1 := by simp [g, hm]
-- Each term w_i * x_i^q = w_i * exp (q log x_i) has derivative w_i * log x_i at q = 0.
  have hterm (i : ι) : HasDerivAt (fun q : ℝ => w i * (x i).val ^ q)
      (w i * Real.log (x i).val) 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).const_mul (Real.log (x i).val)).exp).const_mul (w i)
    simpa [Real.rpow_def_of_pos (x i).property] using h
-- Sum the derivatives over i and divide by the constant total weight: g'(0) is the weighted
-- average of the log x_i.
  have hd : HasDerivAt g ((∑ i ∈ s, w i * Real.log (x i).val) / ∑ i ∈ s, w i) 0 :=
    (HasDerivAt.fun_sum (u := s) (A := fun i (q : ℝ) => w i * (x i).val ^ q)
      (fun i _ => hterm i)).div_const _
-- The derivative of log g at 0 is g'(0)/g(0) = g'(0) (chain rule, g(0) = 1 is nonzero), and
-- a derivative is the limit of the slopes (difference quotients) over q different from 0.
  have hs := hasDerivAt_iff_tendsto_slope.mp (hd.log (by simp [h0]))
  rw [h0, div_one] at hs
-- Apply exp, which is continuous, to the limit of the slopes.
  have hh := (Real.continuous_exp.continuousAt.tendsto.comp hs)
-- g is continuous at 0 with value 1, so g q > 0 for q near 0.
  have hp : ∀ᶠ q in 𝓝[≠] (0 : ℝ), 0 < g q :=
    (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by simp [h0] : 0 < g 0))
-- It remains to show that, for q near 0 and not 0, exp (slope) equals g q ^ (1/q).
  refine hh.congr' ?_
  filter_upwards [hp] with q hq
  change Real.exp (slope (fun t => Real.log (g t)) 0 q) = g q ^ q⁻¹
-- With g 0 = 1 the slope at q is (log g q - 0) / (q - 0) = log g q / q, and
-- g ^ (1/q) = exp (log g * (1/q)) for g > 0.
  rw [slope_def_field, h0, Real.log_one, sub_zero, sub_zero, div_eq_mul_inv,
    Real.rpow_def_of_pos hq]

/-- Here p is the outer exponent and q = 1/p is the usual power-mean exponent. For a nonempty
sample, ((sum x_i^(1/p)) / n)^p tends to the natural geometric mean as p tends to plus infinity,
because q tends to 0 from above and `tendsto_weighted_power_zero` applies. -/
theorem tendsto_power_mean (hs : s.Nonempty) :
    Filter.Tendsto
      (fun p : ℝ => ((∑ i ∈ s, (x i).val ^ (1 / p)) / s.card) ^ p)
      Filter.atTop (𝓝 (mean geometric s x).val) := by
-- Equal weights 1 have total weight the sample size, which is positive for a nonempty sample.
  have hm : (∑ _i ∈ s, (1 : ℝ)) ≠ 0 := (Finset.sum_pos (fun _ _ => one_pos) hs).ne'
-- Compose the limit as q -> 0 (q different from 0) with p -> infinity, using that 1/p tends to
-- 0 from the right (so it eventually avoids 0).
  have h := (tendsto_weighted_power_zero s _ x hm).comp
    (tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsGT_le_nhdsNE 0))
  simpa [Function.comp_def, mean, one_div] using h

end Geometric

section Intervals

variable (α : Scale A) (β : Scale B) (f : A → B) {a b : A}

/-- The average is symmetric in its endpoints: reversing the interval flips the sign of both the
integral and the length, so the quotient is unchanged. -/
theorem average_symm (a b : A) : average α β f a b = average α β f b a := by
  unfold average
  rw [intervalIntegral.integral_symm (α.symm b) (α.symm a),
    ← neg_sub (α.symm a) (α.symm b), neg_div_neg_eq]

/-- Mean value theorem for the generated average: if the decoded function is continuous on the
closed coordinate interval and a < b in the order of alpha (that is, alpha.symm a < alpha.symm b),
the average equals f(c) for some c strictly between a and b in the order of alpha. In
coordinates it is the first mean value theorem for integrals. -/
theorem average_exists (hab : lt α a b)
    (hf : ContinuousOn (coord α β f) (Icc (α.symm a) (α.symm b))) :
    ∃ c : A, lt α a c ∧ lt α c b ∧ average α β f a b = f c := by
-- Set g(t) = beta.symm (f (alpha t)), the function in coordinates, and let G(x) be the integral
-- of g from alpha.symm a to x.
  unfold lt at hab
  let g := coord α β f
  let G (x : ℝ) := ∫ t in α.symm a..x, g t
-- g is integrable on the closed coordinate interval (it is continuous there), so its running
-- integral G is continuous on that interval.
  have hc : ContinuousOn G (Icc (α.symm a) (α.symm b)) := by
    rw [← uIcc_of_le hab.le] at hf ⊢
    exact intervalIntegral.continuousOn_primitive_interval hf.integrableOn_uIcc
-- On the open interval G has derivative g(x) at x: the fundamental theorem of calculus, which
-- applies because g is continuous at interior points.
  have hd : ∀ x ∈ Ioo (α.symm a) (α.symm b), HasDerivAt G (g x) x := by
    intro x hx
    have hn := Icc_mem_nhds hx.1 hx.2
    exact intervalIntegral.integral_hasDerivAt_right
      ((hf.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
      ⟨_, hn, hf.aestronglyMeasurable measurableSet_Icc⟩ (hf.continuousAt hn)
-- Let u = alpha.symm a and v = alpha.symm b. The ordinary mean value theorem gives a real t
-- strictly between u and v with g(t) = G'(t) = (G(v) - G(u)) / (v - u).
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope G g hab hc hd
-- Encode t back with alpha; it lies strictly between a and b in the order of alpha.
  refine ⟨α t, by simpa [lt] using ht.1, by simpa [lt] using ht.2, ?_⟩
-- G(u) is the integral from u to u, hence zero, so the slope is the decoded average. Equate it
-- with the decoded value of f (alpha t); beta.symm is injective.
  apply β.symm.injective
  simpa only [average, Equiv.symm_apply_apply, G, intervalIntegral.integral_same,
    sub_zero, g, coord] using he.symm

end Intervals

section Star

variable (α β : Scale A) {a b : A}

/-- The two-input star mean on a common type: the average, with input scale alpha and
output scale beta, of the identity function over [a, b]. Its intended domain consists of
distinct arguments. -/
def starMean (a b : A) := average α β id a b

/-- The star mean is symmetric: it is an average, and averages are symmetric in the endpoints
(`average_symm`). -/
theorem starMean_symm (a b : A) : starMean α β a b = starMean α β b a :=
  average_symm α β id a b

/-- If a precedes b in the order of alpha and the coordinate function of the identity is continuous
on the closed coordinate interval, the star mean lies strictly between a and b in that order.
Apply `average_exists` to the identity. -/
theorem starMean_strict (hab : lt α a b)
    (hc : ContinuousOn (coord α β id) (Icc (α.symm a) (α.symm b))) :
    lt α a (starMean α β a b) ∧ lt α (starMean α β a b) b := by
  obtain ⟨c, ha, hb, he⟩ := average_exists α β id hab hc
  unfold starMean
  rw [he]
  exact ⟨ha, hb⟩

/-- An ordinary-order mean value theorem for distinct input and output types. Let a < b in a
densely ordered, conditionally complete linear order A with its order topology. If alpha.symm
and gamma.symm composed with f are continuous on [a, b], the average equals f(c) for some c
strictly between a and b in the *ordinary* order of A,
even when the input generator reverses the order there (either orientation of the coordinate
endpoints is handled). Compared with `average_exists`, the interval is now fixed in A rather than
in coordinates. -/
theorem average_exists_original [ConditionallyCompleteLinearOrder A]
    [TopologicalSpace A] [OrderTopology A] [DenselyOrdered A]
    (γ : Scale B) (f : A → B) (hab : a < b)
    (hα : ContinuousOn α.symm (Icc a b)) (hf : ContinuousOn (γ.symm ∘ f) (Icc a b)) :
    ∃ c ∈ Ioo a b, average α γ f a b = f c := by
  -- Step 1: f is continuous in coordinates on the image of [a, b] under alpha.symm. It is
  -- gamma.symm composed with f composed with alpha, so it is enough that alpha is continuous on
  -- that image.
  have hcomp : ContinuousOn (coord α γ f) (α.symm '' Icc a b) := by
-- A continuous bijection from the compact set [a, b] onto its image in the real line, which is
-- Hausdorff, has a continuous inverse; that inverse is alpha on the image.
    have hres : Continuous (α.symm.image (Icc a b)) :=
      hα.restrict.subtype_mk fun x => ⟨x.val, x.property, rfl⟩
    have hinv : ContinuousOn α (α.symm '' Icc a b) :=
      continuousOn_iff_continuous_restrict.mpr
        hres.continuous_symm_of_equiv_compact_to_t2.subtype_val
    exact hf.comp hinv (by rintro _ ⟨x, hx, rfl⟩; simpa using hx)
  -- Step 2: the images of a and b differ, so there are two orientations. In each, apply the
  -- coordinate theorem `average_exists`, and pull the intermediate point back into (a, b): the
  -- continuous alpha.symm takes every value strictly between its endpoint values at some point of
  -- (a, b) (intermediate value theorem), and alpha.symm is injective, so that point is c.
  rcases lt_or_gt_of_ne (α.symm.injective.ne hab.ne) with hp | hp
  -- If alpha.symm a < alpha.symm b, the intermediate value theorem puts every coordinate between
  -- those endpoint values in the image of [a, b]; restrict continuity to that interval.
  · obtain ⟨c, h₁, h₂, he⟩ := average_exists α γ f hp
      (hcomp.mono (intermediate_value_Icc hab.le hα))
    obtain ⟨t, ht, heq⟩ := intermediate_value_Ioo hab.le hα
      (show α.symm c ∈ Ioo (α.symm a) (α.symm b) from ⟨h₁, h₂⟩)
    exact ⟨t, ht, (α.symm.injective heq).symm ▸ he⟩
  -- Orientation alpha.symm b < alpha.symm a: the same, with the endpoints swapped, then use
  -- `average_symm`.
  · obtain ⟨c, h₁, h₂, he⟩ := average_exists α γ f hp
      (hcomp.mono (intermediate_value_Icc' hab.le hα))
    obtain ⟨t, ht, heq⟩ := intermediate_value_Ioo' hab.le hα
      (show α.symm c ∈ Ioo (α.symm b) (α.symm a) from ⟨h₁, h₂⟩)
    rw [average_symm]
    exact ⟨t, ht, (α.symm.injective heq).symm ▸ he⟩

/-- Strict internality in the ordinary order: on a densely ordered, conditionally complete linear
order with its order topology, let a < b. If both decoding maps are continuous on [a, b], the star mean
lies strictly between a and b, by `average_exists_original` applied to the identity. -/
theorem starMean_mem_Ioo [ConditionallyCompleteLinearOrder A]
    [TopologicalSpace A] [OrderTopology A] [DenselyOrdered A]
    (hab : a < b) (hα : ContinuousOn α.symm (Icc a b))
    (hβ : ContinuousOn β.symm (Icc a b)) :
    starMean α β a b ∈ Ioo a b := by
  obtain ⟨c, hc, he⟩ := average_exists_original α β id hab hα hβ
  unfold starMean
  rw [he]
  exact hc

/-- If the input and output scales coincide, the star mean of distinct a and b is alpha of the
midpoint of the decoded values: decode both endpoints with alpha.symm, take their arithmetic
midpoint, and encode it with alpha. This is the quasi-arithmetic mean with generator alpha.symm
(when that map is continuous and injective on the interval of observations). In coordinates the
identity is t, whose average over an interval is its midpoint. -/
theorem starMean_same (hab : a ≠ b) :
    starMean α α a b = α ((α.symm a + α.symm b) / 2) := by
-- The decoded endpoints differ, so the interval length is nonzero.
  have hn := sub_ne_zero.mpr (α.symm.injective.ne hab.symm)
  have hid : coord α α id = fun t => t := by funext t; simp [coord]
  unfold starMean average
-- In coordinates the function is t |-> t, whose integral over [u, v] is (v^2 - u^2)/2.
  rw [hid, integral_id]
  congr 1
-- Dividing (v^2 - u^2)/2 by v - u gives (u + v)/2: an identity of rational expressions, checked
-- by field_simp and ring, using that v - u is nonzero.
  field_simp
  ring

end Star

section Pairs

/-- The arithmetic mean (x + y) / 2 of distinct reals is the star mean with both scales classical,
the average of the identity function: the case alpha = classical of `starMean_same`. -/
theorem arithmetic_pair {x y : ℝ} (h : x ≠ y) :
    starMean classical classical x y = (x + y) / 2 :=
  starMean_same classical h

/-- The geometric mean sqrt (x y) of distinct positive reals is the star mean with both scales
geometric, the average of the identity in log-log coordinates: exp of the midpoint of log x and
log y. -/
theorem bigeometric_pair {x y : Pos} (h : x ≠ y) :
    (starMean geometric geometric x y).val = Real.sqrt (x.val * y.val) := by
-- The star mean is exp ((log x + log y) / 2). Rewrite sqrt (x y) as (x y)^(1/2) = exp (log (x y) /
-- 2) and log (x y) = log x + log y; the remaining goal is the same exponent up to ring.
  rw [starMean_same geometric h, geometric_apply, geometric_symm, geometric_symm,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos (mul_pos x.property y.property),
    Real.log_mul x.property.ne' y.property.ne']
  congr 1
  ring

/-- For distinct positive x and y, the logarithmic mean (y - x) / (log y - log x) is the average
with geometric input and classical output (the anageometric average) of the identity
`Subtype.val`: in coordinates the integrand is exp, so the numerator is y - x and the denominator
is log y - log x. At equal endpoints this Lean formula evaluates to 0 because 0 / 0 is defined as
0; the usual logarithmic mean is extended continuously by setting L(x, x) = x. -/
theorem logarithmic_pair (x y : Pos) :
    average geometric classical Subtype.val x y =
      (y.val - x.val) / (Real.log y.val - Real.log x.val) := by
-- In coordinates the function is exp on [log x, log y]; its integral is exp (log y) - exp (log x),
-- which is y - x.
  change (∫ t in Real.log x.val..Real.log y.val, Real.exp t) / (Real.log y.val - Real.log x.val) = _
  rw [integral_exp, Real.exp_log x.property, Real.exp_log y.property]

/-- The identity on the positive reals, extended to all reals by sending nonpositive numbers to 1.
It is needed because the output scale (geometric) has only positive values, while the input
is a real interval. Only its values at positive points are used. -/
def positivePart (x : ℝ) : Pos := if h : 0 < x then ⟨x, h⟩ else ⟨1, one_pos⟩

/-- At a positive number, `positivePart` returns that number. -/
@[simp] theorem positivePart_val {x : ℝ} (h : 0 < x) : (positivePart x).val = x := by
  simp [positivePart, h]

/-- The identric mean of distinct positive reals is the average, with classical input and
geometric output, of the identity: exp (the average of log over [x, y]), which has the closed form
exp ((y log y - x log x) / (y - x) - 1). The closed form uses that t log t - t is an antiderivative
of log. -/
theorem identric_pair {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≠ y) :
    (average classical geometric positivePart x y).val =
      Real.exp ((y * Real.log y - x * Real.log x) / (y - x) - 1) := by
-- Every point between min x y and max x y is positive. There positivePart returns the input
-- unchanged, and decoding into the geometric scale takes its logarithm.
  have he : EqOn (coord classical geometric positivePart) Real.log (uIcc x y) := by
    intro t ht
    have hp : 0 < t := (lt_min hx hy).trans_le ht.1
    simp [coord, hp]
-- Replace the integrand by log and use the antiderivative t log t - t. Compare the exponents of
-- the two exponential expressions, then simplify using y - x different from zero.
  unfold average
  rw [geometric_apply, classical_symm, classical_symm,
    intervalIntegral.integral_congr he, integral_log]
  congr 1
-- The antiderivative difference is y * log y - x * log x - (y - x). Since y - x is nonzero,
-- dividing by it gives the stated exponent.
  have hn : y - x ≠ 0 := sub_ne_zero.mpr h.symm
  field_simp
  ring

end Pairs

/-! ## Characterization by constants, monotonicity and concatenation

The three postulates in §§1.2, 1.5, 4.2 and 4.5 determine the average.
In coordinates, the proof works for any positive additive interval mass.
Uniform continuity compares two candidates on short intervals. Bisection
then transfers that bound back to an arbitrary interval. No linearity or
regularity of the candidates is assumed. The section numbers above were recorded when the file
was written; we did not check them against the book. The uniqueness proved below is for a fixed
positive additive mass, on continuous functions and intervals a < b.
-/

section Characterization

/-- A candidate rule for averaging: it takes a real function and two endpoints and returns a real
number. -/
abbrev Operator := (ℝ → ℝ) → ℝ → ℝ → ℝ

/-- The three laws of an average with interval mass mu, on nondegenerate, positively oriented
intervals. (constant) For a < b the rule returns k on the constant function k. (monotone) For
a < b it respects pointwise inequalities between functions continuous on [a, b]. (paste) For
a < b < c and f continuous on [a, c], the values on [a, b] and [b, c], multiplied by their
masses, sum to the value on [a, c] multiplied by its mass. -/
structure IsAverage (μ : ℝ → ℝ → ℝ) (M : Operator) : Prop where
  constant : ∀ {a b : ℝ}, a < b → ∀ k : ℝ, M (fun _ => k) a b = k
  monotone : ∀ {a b : ℝ} {f g : ℝ → ℝ}, a < b →
    ContinuousOn f (Icc a b) → ContinuousOn g (Icc a b) →
    (∀ t ∈ Icc a b, f t ≤ g t) → M f a b ≤ M g a b
  paste : ∀ {a b c : ℝ} {f : ℝ → ℝ}, a < b → b < c → ContinuousOn f (Icc a c) →
    μ a b * M f a b + μ b c * M f b c = μ a c * M f a c

variable {μ : ℝ → ℝ → ℝ} {M N : Operator} {a b : ℝ} {f : ℝ → ℝ}

/-- If a < b and f is continuous on [a, b] with values in [l, u], then M f a b is in [l, u]:
compare f with the constant functions l and u; the monotone and constant laws then give the two
bounds. -/
theorem IsAverage.bounds (hM : IsAverage μ M) (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) {l u : ℝ}
    (h : ∀ t ∈ Icc a b, f t ∈ Icc l u) : M f a b ∈ Icc l u := by
  have hl := hM.monotone (f := fun _ => l) hab continuousOn_const hf
    (fun t ht => (h t ht).1)
  have hu := hM.monotone (g := fun _ => u) hab hf continuousOn_const
    (fun t ht => (h t ht).2)
  rw [hM.constant hab] at hl hu
  exact ⟨hl, hu⟩

/-- On a < b, two operators satisfying the laws for the same positive additive mass mu obey
M f a b <= N f a b whenever f is continuous on [a, b]. This is one half of uniqueness, proved by
an epsilon argument; swapping M and N gives the other half. -/
private theorem IsAverage.compare (hM : IsAverage μ M) (hN : IsAverage μ N)
    (hp : ∀ {r s}, r < s → 0 < μ r s)
    (ha : ∀ {r t s}, r < t → t < s → μ r t + μ t s = μ r s)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    M f a b ≤ N f a b := by
-- To prove M <= N it suffices to prove M <= N + eps for every eps > 0.
  refine le_of_forall_pos_le_add fun ε hε => ?_
-- Uniform continuity of f on the compact interval [a, b]: there is delta > 0 such that points
-- closer than delta have f values closer than eps / 2.
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / 2) (half_pos hε)
-- Claim for every n: M f r s <= N f r s + eps whenever a <= r < s <= b and s - r < 2^n * delta.
-- Induction on n.
  have step (n : ℕ) : ∀ r s : ℝ, a ≤ r → r < s → s ≤ b → s - r < 2 ^ n * δ →
      M f r s ≤ N f r s + ε := by
    induction n with
    -- Base: a subinterval shorter than delta. f stays within eps / 2 of its left value f r.
    | zero =>
      intro r s har hrs hsb hlen
      rw [pow_zero, one_mul] at hlen
      have hsub := Icc_subset_Icc har hsb
      have hlocal : ∀ t ∈ Icc r s, f t ∈ Icc (f r - ε / 2) (f r + ε / 2) := by
        intro t ht
        have hdist : dist t r < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          exact (sub_le_sub_right ht.2 r).trans_lt hlen
        have hdiff := hu t (hsub ht) r (hsub (left_mem_Icc.mpr hrs.le)) hdist
        rw [Real.dist_eq, abs_lt] at hdiff
        constructor <;> linarith
      -- M f r s <= f r + eps / 2 and N f r s >= f r - eps / 2 (`bounds`), so M <= N + eps; linarith
      -- adds the two bounds.
      have hm := (hM.bounds hrs (hf.mono hsub) hlocal).2
      have hn := (hN.bounds hrs (hf.mono hsub) hlocal).1
      linarith
    -- Step: split [r, s] at the midpoint t. Each half is shorter than 2^n * delta, so the
    -- induction hypothesis applies to both.
    | succ n ih =>
      intro r s har hrs hsb hlen
      let t := (r + s) / 2
      have hrt : r < t := by unfold t; linarith
      have hts : t < s := by unfold t; linarith
      rw [pow_succ] at hlen
      have hleft := ih r t har hrt (hts.le.trans hsb) (by unfold t; linarith)
      have hright := ih t s (har.trans hrt.le) hts hsb (by unfold t; linarith)
      have hc := hf.mono (Icc_subset_Icc har hsb)
      -- Multiply by the positive mass mu r s, and use the paste law for M and for N, and the
      -- additivity of mu, to express both sides through the two halves.
      apply le_of_mul_le_mul_left _ (hp hrs)
      rw [mul_add, ← hM.paste hrt hts hc, ← hN.paste hrt hts hc, ← ha hrt hts]
      -- The goal is the sum of the two half inequalities, each multiplied by its nonnegative mass:
      -- mu r t * (M left) <= mu r t * (N left + eps) and the same for the right half. The tactic
      -- checks the sum equals the goal by ring normalisation.
      linear_combination (mul_le_mul_of_nonneg_left hleft (hp hrt).le) +
        (mul_le_mul_of_nonneg_left hright (hp hts).le)
-- Pick n with 2^n > (b - a) / delta, so the whole interval [a, b] is shorter than 2^n * delta,
-- and apply the claim with r = a and s = b.
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((b - a) / δ) (by norm_num : (1 : ℝ) < 2)
  exact step n a b le_rfl hab le_rfl ((div_lt_iff₀ hδ).mp hn)

/-- Uniqueness: for a < b, two operators satisfying the laws for the same positive additive mass
agree on every function continuous on [a, b], by `compare` in both directions. No linearity of
the operators is assumed. -/
theorem IsAverage.unique (hM : IsAverage μ M) (hN : IsAverage μ N)
    (hp : ∀ {r s}, r < s → 0 < μ r s)
    (ha : ∀ {r t s}, r < t → t < s → μ r t + μ t s = μ r s)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    M f a b = N f a b :=
  le_antisymm (hM.compare hN hp ha hab hf) (hN.compare hM hp ha hab hf)

/-- The mass of a positive continuous weight over a nondegenerate interval is positive: an
integral of a positive continuous function over a < b is positive: the integrand is nonnegative on
[a, b] and strictly positive at a, hence bounded below by a positive number near a. -/
private theorem mass_positive (u : Weight) (hab : a < b) : 0 < u.mass a b :=
  intervalIntegral.integral_pos hab u.cont.continuousOn (fun x _ => (u.pos x).le)
    ⟨a, left_mem_Icc.mpr hab.le, u.pos a⟩

/-- The weighted average by a weight u satisfies the three laws, with mass equal to the integral
of u. It satisfies the constant and monotone laws; its value times the mass is the integral of
u * f, and these integrals add over adjacent intervals, which gives the paste law. -/
theorem weighted_average_laws (u : Weight) : IsAverage u.mass u.average where
  -- Constant law: the integral of u * k is k times the mass; dividing by the (positive) mass leaves k.
  constant {a b} hab k := by
    unfold Weight.average Weight.integral
    rw [intervalIntegral.integral_mul_const]
    exact mul_div_cancel_left₀ k (mass_positive u hab).ne'
  -- Monotone law: integrate u * f <= u * g, valid since u > 0 and f <= g; divide by the mass.
  monotone {a b f g} hab hf hg hfg := by
    apply div_le_div_of_nonneg_right _ (mass_positive u hab).le
    exact intervalIntegral.integral_mono_on hab.le
      ((u.cont.continuousOn.mul hf).intervalIntegrable_of_Icc hab.le)
      ((u.cont.continuousOn.mul hg).intervalIntegrable_of_Icc hab.le)
      (fun t ht => mul_le_mul_of_nonneg_left (hfg t ht) (u.pos t).le)
  -- Paste law: multiplying each average by its mass undoes the division, leaving integrals of
  -- u * f, and integrals over [a, b] and [b, c] add up to the integral over [a, c].
  paste {a b c f} hab hbc hf := by
    unfold Weight.average
    rw [mul_div_cancel₀ _ (mass_positive u hab).ne',
      mul_div_cancel₀ _ (mass_positive u hbc).ne',
      mul_div_cancel₀ _ (mass_positive u (hab.trans hbc)).ne']
    have hc := u.cont.continuousOn.mul hf
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono (Icc_subset_Icc_right hbc.le)).intervalIntegrable_of_Icc hab.le)
      ((hc.mono (Icc_subset_Icc_left hab.le)).intervalIntegrable_of_Icc hbc.le)

/-- Characterization of the weighted average: for a < b and f continuous on [a, b], any operator
satisfying the laws for the mass of u agrees with the integral of u * f divided by the mass of u. -/
theorem weighted_average_unique (u : Weight) (hM : IsAverage u.mass M)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) : M f a b = u.average f a b :=
  hM.unique (weighted_average_laws u) (mass_positive u)
    (fun {_ _ _} _ _ => intervalIntegral.integral_add_adjacent_intervals
      (u.cont.intervalIntegrable _ _) (u.cont.intervalIntegrable _ _)) hab hf

/-- The unweighted case: for a < b and f continuous on [a, b], the three laws with the interval
length as mass force the value to be the integral of f divided by b - a. It is the weighted result
for weight 1, whose mass is b - a. -/
theorem arithmetic_average_unique (hM : IsAverage (fun r s => s - r) M)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    M f a b = (∫ t in a..b, f t) / (b - a) := by
  have hu : Weight.unit.mass = fun r s => s - r := by
    funext r s
    simp [Weight.mass, Weight.unit, smul_eq_mul]
  rw [← hu] at hM
  simpa [Weight.average, Weight.integral, hu, Weight.unit, Weight.mass, smul_eq_mul] using
    weighted_average_unique Weight.unit hM hab hf

/-- Decode an arbitrary candidate averaging rule T for comparison with the three laws: apply T to
the lift of a real function g, between encoded endpoints, and decode the answer. Every function
from A to B arises as such a lift, since lifting its coordinate function recovers it
(`lift_coord`). -/
def decodeOperator (α : Scale A) (β : Scale B) (T : (A → B) → A → A → B) : Operator :=
  fun g r s => β.symm (T (lift α β g) (α r) (α s))

/-- The generated average is the only rule T whose decoded version satisfies the three laws with
mass b - a, on a positively oriented coordinate interval: T g r s = average alpha beta g r s
whenever r < s in the order of alpha and the decoded function is continuous on the coordinate
interval. The laws leave the value at equal endpoints free. -/
theorem generated_average_unique (α : Scale A) (β : Scale B)
    (T : (A → B) → A → A → B)
    (hT : IsAverage (fun r s => s - r) (decodeOperator α β T))
    {g : A → B} {r s : A} (hrs : lt α r s)
    (hg : ContinuousOn (coord α β g) (Icc (α.symm r) (α.symm s))) :
    T g r s = average α β g r s := by
-- Decode both sides, where T becomes the operator of the laws; the unweighted characterization
-- identifies it with the ordinary average, which is the decoded `average`.
  apply β.symm.injective
  simpa [decodeOperator, average] using arithmetic_average_unique hT hrs hg

/-- Weighted version: suppose r precedes s in the order of alpha and the coordinate function of g
is continuous on the decoded interval. If the decoded rule satisfies the three laws for the mass
of u, then T g r s is beta applied to the integral of u times the coordinate function of g,
divided by the integral of u over that interval. -/
theorem generated_weighted_average_unique (α : Scale A) (β : Scale B)
    (u : Weight) (T : (A → B) → A → A → B)
    (hT : IsAverage u.mass (decodeOperator α β T))
    {g : A → B} {r s : A} (hrs : lt α r s)
    (hg : ContinuousOn (coord α β g) (Icc (α.symm r) (α.symm s))) :
    T g r s = β (u.average (coord α β g) (α.symm r) (α.symm s)) := by
-- Decode both sides, then apply the weighted characterization to the decoded operator.
  apply β.symm.injective
  simpa [decodeOperator] using weighted_average_unique u hT hrs hg

end Characterization

end GK.Means
