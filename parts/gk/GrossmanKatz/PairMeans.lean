import GrossmanKatz.Averages
import GrossmanKatz.Scales

/-!
# The power rows of the table of two-input means

*Averages*, §6.4, printed pages 55–56. The four elementary cases and the
strict internality theorem are in `Averages`. This file proves the other
seven rows for nonzero parameters, allowing negative exponents on
positive data. Here `p` is the power used to **decode** observations.
In the two-parameter row, the table's `s` equals `p + q`.
The section and page numbers come from this library's own source map; the book was not opened
and they were not checked against it.

## What this file proves

Notation: for nonzero `p`, `rootScale p` decodes a nonnegative value x as x^p and encodes a
nonnegative coordinate t as t^(1/p); for a negative argument each map takes the corresponding
power of the absolute value and restores the minus sign. `starMean alpha beta x y` is the average of
the identity function over the interval from `x` to `y`, taken with input generator `alpha` and
output generator `beta` (defined in `Averages`). The two-input formulas below concern the average
of the identity function, or of a map that keeps the underlying real value, between distinct
positive endpoints; some of them need the endpoints in increasing order. The finite-sample
formulas concern `mean`.

* Finite power means: `mean_power` proves the expression ((sum of f^p)/count)^(1/p) for the
  natural average with generator `rootScale p` of nonnegative data and nonzero p. For a
  nonempty sample it is the usual power mean when p > 0, or when p < 0 and every observation is
  positive. `mean_quadratic` and `mean_harmonic` are the cases p = 2 and p = -1.
* Same power in and out (`power_pair`): ((x^p + y^p)/2)^(1/p).
* Logarithm on one side: `log_power_pair` (logarithmic input, power output, for a < b in the
  positive reals) gives ((b^p - a^p)/(p (log b - log a)))^(1/p); `power_log_pair` (power
  input, logarithmic output) gives exp((y^p log y - x^p log x)/(y^p - x^p) - 1/p).
* Two powers (`power_power_pair`): ((y^(p+q) - x^(p+q))/(y^p - x^p) * p/(p+q))^(1/q), for p, q
  and p + q nonzero. Special cases: `linear_power_pair` (p = 1), `power_linear_pair` (q = 1),
  and `opposite_power_pair` (q = -p, where the formula degenerates and a logarithm appears).
* The last row (`harmonic_linear_pair`): x y (log y - log x)/(y - x), for reciprocal input and
  ordinary output.

## Idea of the argument

For the integral formulas the steps are the same. Decode the input endpoints, and write the
identity function in coordinates: power input p with power output q gives t^(q/p); logarithmic
input with power output p gives exp(t p); power input p with logarithmic output gives
(1/p) log t; opposite powers give 1/t. Integrate with a Mathlib primitive (`integral_rpow`,
`integral_log`, `integral_inv_of_pos`, `integral_exp`) from the first decoded endpoint to the
second, and divide by their signed difference. Encode the quotient with the output scale: a
(1/q)-th power for power output, `exp` for geometric output, nothing for the identity. The
power-output proofs raise the mean to the power q first, so the integral appears directly,
and at the end recover the mean from its power with `Real.rpow_rpow_inv`, which needs a
nonnegative base and a nonzero exponent. Positivity of the mean comes from `starMean_mem_Ioo`
for the power star means, and from `average_exists` in `log_power_pair`, which identifies the
average with a positive real. The same-scale formula `power_pair` instead encodes the midpoint
of the decoded endpoints.

## How the route compares with the literature

Statement. Classically these rows are Stolarsky means, also called extended means, a
two-parameter family of means of two positive numbers. [WikiStolarsky2026] (sections on the
definition and special cases) gives the one-parameter form ((x^p - y^p)/(p (x - y)))^(1/(p-1)),
lists the logarithmic mean as the limit p -> 0 and the identric mean as the limit p -> 1, and
describes a two-parameter form whose exponent is 1/(a - b) for indices a and b. Our
`power_power_pair` has exponent 1/q and we read it as the case a = p + q, b = p of that family;
a separate source check recorded the prefactor of the page's two-parameter form as b/a; for
a = p + q, b = p that is p/(p+q), as in `power_power_pair`. The page credits the family to a 1975 paper
of Stolarsky, which we could not
open. In the two-index notation write D(r) = (y^r - x^r)/r, with D(0) = log y - log x; the mean
with indices a and b has (a - b)-th power D(a)/D(b). Then `log_power_pair` and
`opposite_power_pair` are the cases with indices p and 0, in either order, and `power_log_pair`
is the diagonal case with both indices p; for distinct positive endpoints in either order its
logarithm is the derivative at p of log |D(r)|, namely
(y^p log y - x^p log x)/(y^p - x^p) - 1/p.
At p = 1 it is the identric mean, which the page obtains with f = x log x. For f(s) = s log s,
solving f'(c) = (f(y) - f(x))/(y - x) gives c = exp((y log y - x log x)/(y - x) - 1), and the
`Averages` module proves this closed form by evaluating the integral representation recorded
in [QiZhangLi2013], Eq. (1.14). The
power-mean identities for `mean_power`, `mean_quadratic` and `mean_harmonic` (exponents 1, 2 and
-1 are the arithmetic, quadratic and harmonic means) are in [WikiGeneralizedMean2026] (table of
special cases).

Route. [WikiStolarsky2026] (section on the derivation) obtains the mean from the ordinary mean
value theorem: the secant slope of f(x) = x^p equals f'(xi) for some xi between x and y, and xi
is the mean; the logarithmic and identric means come from f = log and f = x log x. We obtain it
differently, as an average of the identity function in coordinates plus the power rule for
integrals. In the case corresponding to Lean's p = 1 the page applies the ordinary mean value
theorem to s^(q+1), while Lean integrates s^q and takes the q-th root; the two calculations are
related by the fundamental theorem of calculus. For general p, substituting t = s^p in Lean's
integral and cancelling the common factor p gives the quotient (F(y) - F(x))/(G(y) - G(x))
with F(s) = s^(p+q)/(p+q) and G(s) = s^p/p. Cauchy's mean value theorem ([WikiMVT2026],
section on Cauchy's theorem) identifies it with F'(c)/G'(c) = c^q for some c between x and y,
since G'(c) = c^(p-1) > 0. We call the route a variant: same family, but the proof we read is
for the one-parameter form, and we did not read a published proof of the two-parameter
formula.

## References

* [GrossmanGrossmanKatz1983] J. Grossman, M. Grossman and R. Katz, "Averages: A New Approach",
  Archimedes Foundation, 1983 (catalogue entry only; the book was not read).
* [WikiStolarsky2026] Wikipedia contributors, "Stolarsky mean", Wikipedia, 2026.
* [WikiGeneralizedMean2026] Wikipedia contributors, "Generalized mean", Wikipedia, 2026.
* [WikiMVT2026] Wikipedia contributors, "Mean value theorem", Wikipedia, 2026.
* [QiZhangLi2013] F. Qi, X.-J. Zhang and W.-H. Li, "Integral representations of the weighted
  geometric mean and the logarithmic mean", arXiv:1303.3122 (2013).
-/
noncomputable section
open Set MeasureTheory
namespace GK.Means

variable {p q x y : ℝ}

/-- The library's source map labels this generator h with subscript p on page 55 of *Averages*. It is the
inverse of `power p hp`, so it decodes by the signed power p and encodes by the signed power 1/p. -/
def rootScale (p : ℝ) (hp : p ≠ 0) : Scale ℝ := (power p hp).symm

/-- Encoding with `rootScale p` is the (1/p)-th power on nonnegative numbers. The signed power
used for negative arguments is not needed here. -/
theorem rootScale_apply (hp : p ≠ 0) (hx : 0 ≤ x) :
    rootScale p hp x = x ^ p⁻¹ := signedPow_of_nonneg _ hx

/-- Decoding with `rootScale p` is the p-th power on nonnegative numbers. -/
theorem rootScale_decode (hp : p ≠ 0) (hx : 0 ≤ x) :
    (rootScale p hp).symm x = x ^ p := signedPow_of_nonneg _ hx

/-- On an interval [x, y] with x > 0 the decoding map of `rootScale p` is continuous. This is
the hypothesis `starMean_mem_Ioo` needs, and it holds because the signed power is differentiable
away from 0. -/
theorem rootScale_decode_continuous (hp : p ≠ 0) (hx : 0 < x) (y : ℝ) :
    ContinuousOn (rootScale p hp).symm (Icc x y) := by
  -- Every t in [x, y] is at least x > 0, hence nonzero; there the signed p-th power has a
  -- derivative (`hasDerivAt_signedPow`), and a function with a derivative at a point is continuous
  -- there.
  intro t ht
  exact (hasDerivAt_signedPow p (hx.trans_le ht.1).ne').continuousAt.continuousWithinAt

/-- With p = 1 the power generator is the identity generator `classical`. -/
theorem rootScale_one : rootScale 1 one_ne_zero = classical := by
  rw [rootScale, power_one_eq_classical]
  rfl

/-! ## Finite power means -/

/-- The natural average with generator `rootScale p` equals ((sum of f^p)/count)^(1/p) for nonnegative
data
and nonzero p. For a nonempty sample this agrees with the classical power mean when p > 0 or all data
are positive. Lean returns zero for an empty sample and uses 0^p = 0 for nonzero p, so for p < 0 a
sample containing zero can differ from the classical power mean extended by continuity: for p = -1, Lean
gives 4 on the sample {0, 2}, while the continuous extension gives 0. -/
theorem mean_power {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hp : p ≠ 0) :
    mean (rootScale p hp) s f = ((∑ i ∈ s, f i ^ p) / s.card) ^ p⁻¹ := by
  -- Decoding the natural average gives the ordinary average of the decoded values.
  have hm := decode_mean (rootScale p hp) s f
  -- The data are nonnegative, so each decoded value is the plain power `f i ^ p`.
  rw [Finset.sum_congr rfl (fun i hi => rootScale_decode hp (hf i hi))] at hm
  -- Write the mean as the encoding of its own decoding, then insert the value of the
  -- decoding found above.
  rw [← (rootScale p hp).apply_symm_apply (mean _ s f), hm]
  -- The average of nonnegative numbers is nonnegative, so encoding is the plain
  -- (1/p)-th power.
  exact rootScale_apply hp (div_nonneg (Finset.sum_nonneg fun i hi =>
    Real.rpow_nonneg (hf i hi) p) (Nat.cast_nonneg _))

/-- The case p = 2 of the power mean: for nonnegative data the natural average with the quadratic
generator
is sqrt((sum of f^2)/count); for a nonempty sample this is the root mean square. -/
theorem mean_quadratic {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    mean quadratic s f = Real.sqrt ((∑ i ∈ s, f i ^ 2) / s.card) := by
  -- Same three steps as `mean_power`: decode the average, replace each decoded value by
  -- the square, encode the nonnegative result with the square root.
  have hm := decode_mean quadratic s f
  rw [Finset.sum_congr rfl (fun i hi => quadratic_symm_of_nonneg (hf i hi))] at hm
  rw [← quadratic.apply_symm_apply (mean _ s f), hm]
  exact quadratic_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg _))

/-- The natural average with the reciprocal generator is the count divided by the sum of reciprocals. For
nonempty positive data this is the harmonic mean. No hypothesis is needed because encoding and decoding
are both x |-> 1/x; Lean uses 1/0 = 0 for individual reciprocals and returns zero if the sum of
reciprocals is zero. -/
theorem mean_harmonic {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    mean harmonic s f = (s.card : ℝ) / ∑ i ∈ s, (f i)⁻¹ := by
  have hm := decode_mean harmonic s f
  -- Decoding is the reciprocal, so the mean is the reciprocal of the average of reciprocals;
  -- `simp` then turns the reciprocal of a quotient into the inverted quotient (`inv_div`).
  rw [← harmonic.apply_symm_apply (mean _ s f), hm]
  simp [inv_div]

/-! ## Means obtained by averaging the identity -/

/-- With the same power generator in and out, the star mean of distinct positive x and y is the
power mean ((x^p + y^p)/2)^(1/p). -/
theorem power_pair (hp : p ≠ 0) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    starMean (rootScale p hp) (rootScale p hp) x y =
      ((x ^ p + y ^ p) / 2) ^ p⁻¹ := by
  -- For equal input and output scales the star mean is the encoding of the midpoint of the
  -- decoded endpoints (`starMean_same`), and decoding x and y gives x^p and y^p.
  rw [starMean_same _ hxy, rootScale_decode hp hx.le, rootScale_decode hp hy.le]
  -- The midpoint is positive, so encoding is the (1/p)-th power; `positivity` checks that
  -- (x^p + y^p)/2 is nonnegative, since each power of a positive number is positive.
  exact rootScale_apply hp (by positivity)

/-- Logarithmic input and power output: for 0 < a < b the generated average of `Subtype.val`, which reads
the underlying real value of a positive number, is ((b^p - a^p)/(p (log b - log a)))^(1/p). For p = 1
this is the logarithmic mean. The mean is the p-th root of the average of exp(t p) over [log a, log b].
-/
theorem log_power_pair (hp : p ≠ 0) {a b : Pos} (hab : a.val < b.val) :
    average geometric (rootScale p hp) Subtype.val a b =
      ((b.val ^ p - a.val ^ p) / (p * (Real.log b.val - Real.log a.val))) ^ p⁻¹ := by
  -- Coordinates: the input generator is exp, so the point with coordinate t is exp t, and the
  -- output decodes with the p-th power. Hence the coordinate function of `Subtype.val` is
  -- t |-> (exp t)^p = exp(t p).
  have he : coord geometric (rootScale p hp) Subtype.val = fun t => Real.exp (t * p) := by
    funext t
    rw [coord, geometric_apply, rootScale_decode hp (Real.exp_pos t).le, Real.exp_mul]
  -- a < b gives log a < log b, because the logarithm is strictly increasing on positive
  -- numbers; this is the order hypothesis of the mean value theorem below.
  have hlt : lt geometric a b := Real.log_lt_log a.property hab
  -- The coordinate function exp(t p) is continuous (`fun_prop`).
  have hc : Continuous (coord geometric (rootScale p hp) Subtype.val) := by
    rw [he]
    fun_prop
  -- The mean value theorem for generated averages (`average_exists`) says the average equals
  -- a point of the positive reals, so the average is positive. This is needed to undo the p-th
  -- power at the end.
  obtain ⟨c, _, _, hval⟩ := average_exists geometric (rootScale p hp) Subtype.val
    hlt hc.continuousOn
  have hpos : 0 < average geometric (rootScale p hp) Subtype.val a b := hval.symm ▸ c.property
  -- Main computation. Raise the average to the power p (decoding) and unfold it as the
  -- integral of exp(t p) over [log a, log b] divided by log b - log a. A constant-factor change
  -- of variable (`intervalIntegral.integral_comp_mul_right`) brings out a factor 1/p, the
  -- exponential integrates to itself (`integral_exp`), and exp(log b) = b, exp(log a) = a.
  have heq : (average geometric (rootScale p hp) Subtype.val a b) ^ p =
      (b.val ^ p - a.val ^ p) / (p * (Real.log b.val - Real.log a.val)) := by
    rw [← rootScale_decode hp hpos.le, average, Equiv.symm_apply_apply, he,
      geometric_symm, geometric_symm, intervalIntegral.integral_comp_mul_right Real.exp hp,
      integral_exp, Real.exp_mul, Real.exp_mul, Real.exp_log a.property,
      Real.exp_log b.property, smul_eq_mul]
    -- What is left is rearranging a quotient: (b^p - a^p) times 1/p times 1/(log b - log a)
    -- against (b^p - a^p)/(p (log b - log a)). `ring` checks this identity, which needs no side
    -- condition.
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  -- Undo the power: the average is positive, so it equals (average^p)^(1/p), and average^p is
  -- the closed form just proved.
  rw [← heq, Real.rpow_rpow_inv hpos.le hp]

/-- Power input and logarithmic output: for distinct positive x, y the real value of the generated
average
of `positivePart` is exp((y^p log y - x^p log x)/(y^p - x^p) - 1/p). For p = 1 this is the identric
mean. The total extension `positivePart` of the identity is evaluated only on positive arguments, where
it is the identity. -/
theorem power_log_pair (hp : p ≠ 0) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    (average (rootScale p hp) geometric positivePart x y).val =
      Real.exp ((y ^ p * Real.log y - x ^ p * Real.log x) / (y ^ p - x ^ p) - p⁻¹) := by
  -- Coordinates: the input coordinate interval is the closed interval between x^p and y^p, in either
  -- order; a point t in it is encoded as t^(1/p) and the output generator decodes with the logarithm. So
  -- the coordinate function is log(t^(1/p)) = (1/p) log t, on the whole interval.
  have he : EqOn (coord (rootScale p hp) geometric positivePart)
      (fun t => p⁻¹ * Real.log t) (uIcc (x ^ p) (y ^ p)) := by
    -- Every t in the interval is at least the smaller endpoint, which is positive, so t > 0
    -- and `positivePart` leaves t^(1/p) unchanged.
    intro t ht
    have ht' := (lt_min (Real.rpow_pos_of_pos hx p) (Real.rpow_pos_of_pos hy p)).trans_le ht.1
    rw [coord, rootScale_apply hp ht'.le, geometric_symm,
      positivePart_val (Real.rpow_pos_of_pos ht' _), Real.log_rpow ht']
  -- The decoded endpoints x^p and y^p differ, because decoding is injective and x != y.
  have hn := (rootScale p hp).symm.injective.ne hxy.symm
  rw [rootScale_decode hp hx.le, rootScale_decode hp hy.le] at hn
  -- Injectivity gave y^p - x^p != 0 above; `field_simp` uses it and p != 0 to clear denominators, and
  -- `ring` finishes the identity (1/p)(p y^p log y - y^p - p x^p log x + x^p)/(y^p - x^p) = (y^p log y -
  -- x^p log x)/(y^p - x^p) - 1/p. Hence the signed difference y^p - x^p of the decoded endpoints is
  -- nonzero, which `field_simp` below needs.
  have hd := sub_ne_zero.mpr hn
  -- Unfold the average and replace the coordinate function by (1/p) log t on the interval.
  -- Pull out the constant 1/p, integrate the logarithm (`integral_log` gives t log t - t), and
  -- turn log(x^p) into p log x (`Real.log_rpow`).
  rw [average, geometric_apply, rootScale_decode hp hx.le, rootScale_decode hp hy.le,
    intervalIntegral.integral_congr he, intervalIntegral.integral_const_mul,
    integral_log, Real.log_rpow hx, Real.log_rpow hy]
  -- Both sides are exp of something, so equate the exponents. After the integral is evaluated, the left
  -- exponent is (1/p)(p (y^p log y - x^p log x) - (y^p - x^p)) divided by y^p - x^p, which is the target
  -- exponent.
  congr 1
  field_simp
  ring

/-- The two-parameter power family, including negative powers where defined: for 0 < x < y and p, q, p +
q
nonzero, the star mean with input `rootScale p` and output `rootScale q` is (((y^(p+q) - x^(p+q))/(y^p -
x^p)) * (p/(p+q)))^(1/q). In the classical literature this is a Stolarsky mean. The proof raises the
mean to the power q and integrates t^(q/p) from x^p to y^p. -/
theorem power_power_pair (hp : p ≠ 0) (hq : q ≠ 0) (hs : p + q ≠ 0)
    (hx : 0 < x) (hxy : x < y) :
    starMean (rootScale p hp) (rootScale q hq) x y =
      (((y ^ (p + q) - x ^ (p + q)) / (y ^ p - x ^ p)) * (p / (p + q))) ^ q⁻¹ := by
  -- Positivity: y > x > 0, hence x^p > 0 and y^p > 0.
  have hy := hx.trans hxy
  have hx' := Real.rpow_pos_of_pos hx p
  have hy' := Real.rpow_pos_of_pos hy p
  -- Coordinates: the input coordinate interval is the closed interval between x^p and y^p, in either
  -- order; a point t in it is encoded as t^(1/p) and decoded by the output generator as (t^(1/p))^q =
  -- t^(q/p). So the coordinate function of the identity is the power t |-> t^(q/p) on the interval.
  have he : EqOn (coord (rootScale p hp) (rootScale q hq) id)
      (fun t => t ^ (p⁻¹ * q)) (uIcc (x ^ p) (y ^ p)) := by
    intro t ht
    have ht' := (lt_min hx' hy').trans_le ht.1
    rw [coord, id_eq, rootScale_apply hp ht'.le, rootScale_decode hq
      (Real.rpow_nonneg ht'.le _), ← Real.rpow_mul ht'.le]
  -- The star mean lies strictly between x and y (`starMean_mem_Ioo`, using continuity of the
  -- two decoding maps on [x, y]); in particular it is positive.
  have hm := starMean_mem_Ioo (rootScale p hp) (rootScale q hq) hxy
    (rootScale_decode_continuous hp hx y) (rootScale_decode_continuous hq hx y)
  have hpos := hx.trans hm.1
  -- The exponent after integrating: q/p + 1 = (p+q)/p.
  have hexp : p⁻¹ * q + 1 = (p + q) / p := by field_simp; ring
  -- The power rule for integrals needs the exponent r = q/p to differ from -1 (otherwise the
  -- antiderivative is a logarithm). r = -1 would force p + q = 0, which is excluded.
  have hneq : p⁻¹ * q ≠ -1 := by
    intro h
    rw [h, neg_add_cancel] at hexp
    exact (div_ne_zero hs hp) hexp.symm
  -- Both endpoints are positive, so the closed interval between them avoids 0. This supplies the
  -- zero-exclusion condition for the power rule used below.
  have hn : (0 : ℝ) ∉ uIcc (x ^ p) (y ^ p) := fun h => not_le_of_gt (lt_min hx' hy') h.1
  -- p times (p+q)/p is p + q, since p is nonzero.
  have hc : p * ((p + q) / p) = p + q := mul_div_cancel₀ _ hp
  -- Main computation. Raise the mean to the power q (decoding) and unfold it as the integral of t^(q/p)
  -- from x^p to y^p, divided by the signed difference y^p - x^p. The power rule (`integral_rpow`) with X
  -- = x^p, Y = y^p and r = q/p gives (Y^(r+1) - X^(r+1))/(r+1). Since r + 1 = (p+q)/p, X^(r+1) =
  -- (x^p)^((p+q)/p) = x^(p+q) by the rule (a^b)^c = a^(b c) for a > 0, and the same holds for Y.
  have heq : (starMean (rootScale p hp) (rootScale q hq) x y) ^ q =
      ((y ^ (p + q) - x ^ (p + q)) / (y ^ p - x ^ p)) * (p / (p + q)) := by
    rw [← rootScale_decode hq hpos.le, starMean, average, Equiv.symm_apply_apply,
      rootScale_decode hp hx.le, rootScale_decode hp hy.le, intervalIntegral.integral_congr he,
      integral_rpow (Or.inr ⟨hneq, hn⟩), hexp, ← Real.rpow_mul hy.le, ← Real.rpow_mul hx.le, hc]
    -- Final algebra: after turning a quotient of a quotient into a product, `ring` checks that
    -- both sides are the same rational expression in x^p, y^p, x^(p+q), y^(p+q), p and p + q.
    rw [div_div_eq_mul_div]
    ring
  -- Undo the power q: the mean is positive, so it equals (mean^q)^(1/q).
  rw [← heq, Real.rpow_rpow_inv hpos.le hq]

/-- The uniformly sampled power family is the special case p = 1 of the preceding result:
for 0 < x < y, q != 0 and q != -1, with the identity generator on input and `rootScale q` on
output, the star mean is ((y^(q+1) - x^(q+1))/((q+1)(y - x)))^(1/q). -/
theorem linear_power_pair (hq : q ≠ 0) (hne : q ≠ -1)
    (hx : 0 < x) (hxy : x < y) :
    starMean classical (rootScale q hq) x y =
      ((y ^ (q + 1) - x ^ (q + 1)) / ((q + 1) * (y - x))) ^ q⁻¹ := by
  have hs : 1 + q ≠ 0 := by intro h; apply hne; linarith
  -- Replace the identity generator by `rootScale 1` and apply `power_power_pair` with p = 1;
  -- `Real.rpow_one` simplifies x^1 to x and y^1 to y.
  rw [← rootScale_one, power_power_pair one_ne_zero hq hs hx hxy, add_comm 1 q,
    Real.rpow_one, Real.rpow_one]
  -- Compare the bases of the two sides. They are the same quotient written in two ways:
  -- (1/(q+1)) (y^(q+1) - x^(q+1))/(y - x) against (y^(q+1) - x^(q+1))/((q+1)(y - x)).
  -- `ring` checks this.
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The penultimate row of the table, with a linear output: for 0 < x < y, p != 0 and
p != -1 the star mean with input `rootScale p` and identity output is
p/(p+1) * (y^(p+1) - x^(p+1))/(y^p - x^p). This is `power_power_pair` with q = 1. -/
theorem power_linear_pair (hp : p ≠ 0) (hne : p ≠ -1)
    (hx : 0 < x) (hxy : x < y) :
    starMean (rootScale p hp) classical x y =
      p / (p + 1) * ((y ^ (p + 1) - x ^ (p + 1)) / (y ^ p - x ^ p)) := by
  have hs : p + 1 ≠ 0 := by intro h; apply hne; linarith
  -- Replace the identity output by `rootScale 1` and apply `power_power_pair` with q = 1; the
  -- outer exponent 1/1 disappears, and the factor p/(p+1) is moved to the front.
  rw [← rootScale_one, power_power_pair hp one_ne_zero hs hx hxy, inv_one,
    Real.rpow_one, mul_comm]

/-- Opposite powers give a logarithm in the intermediate integral. This covers the
otherwise excluded case p + q = 0. For 0 < x < y the star mean with input `rootScale p` and
output `rootScale (-p)` is ((p (log y - log x))/(y^p - x^p))^(-1/p). -/
theorem opposite_power_pair (hp : p ≠ 0) (hx : 0 < x) (hxy : x < y) :
    starMean (rootScale p hp) (rootScale (-p) (neg_ne_zero.mpr hp)) x y =
      ((p * (Real.log y - Real.log x)) / (y ^ p - x ^ p)) ^ (-p)⁻¹ := by
  -- Positivity: y > x > 0, hence x^p > 0 and y^p > 0; and -p is nonzero.
  have hy := hx.trans hxy
  have hx' := Real.rpow_pos_of_pos hx p
  have hy' := Real.rpow_pos_of_pos hy p
  have hn := neg_ne_zero.mpr hp
  -- Coordinates: as in `power_power_pair` the coordinate function is t^(q/p), but with q = -p this is
  -- t^(-1) = 1/t on the closed interval between x^p and y^p.
  have he : EqOn (coord (rootScale p hp) (rootScale (-p) hn) id)
      (fun t => t⁻¹) (uIcc (x ^ p) (y ^ p)) := by
    intro t ht
    have ht' := (lt_min hx' hy').trans_le ht.1
    rw [coord, id_eq, rootScale_apply hp ht'.le, rootScale_decode hn
      (Real.rpow_nonneg ht'.le _), ← Real.rpow_mul ht'.le, mul_neg,
      inv_mul_cancel₀ hp, Real.rpow_neg_one]
  -- The star mean lies strictly between x and y, so it is positive.
  have hm := starMean_mem_Ioo (rootScale p hp) (rootScale (-p) hn) hxy
    (rootScale_decode_continuous hp hx y) (rootScale_decode_continuous hn hx y)
  have hpos := hx.trans hm.1
  -- Main computation. Raise the mean to the power -p and unfold it as the integral of 1/t from x^p to
  -- y^p, divided by the signed difference y^p - x^p. Both endpoints are positive, so the integral of 1/t
  -- is log(y^p/x^p) (`integral_inv_of_pos`), which equals p (log y - log x).
  have heq : (starMean (rootScale p hp) (rootScale (-p) hn) x y) ^ (-p) =
      (p * (Real.log y - Real.log x)) / (y ^ p - x ^ p) := by
    rw [← rootScale_decode hn hpos.le, starMean, average, Equiv.symm_apply_apply,
      rootScale_decode hp hx.le, rootScale_decode hp hy.le, intervalIntegral.integral_congr he,
      integral_inv_of_pos hx' hy', Real.log_div hy'.ne' hx'.ne',
      Real.log_rpow hx, Real.log_rpow hy, mul_sub]
  -- Undo the power -p: the mean is positive, so it equals (mean^(-p))^(1/(-p)).
  rw [← heq, Real.rpow_rpow_inv hpos.le hn]

/-- The last row of the table: for 0 < x < y the star mean with reciprocal input and identity output is
x y
(log y - log x)/(y - x), the product x y divided by the logarithmic mean. The reciprocal reverses the
order (the coordinate interval runs from 1/x down to 1/y), and the formula survives because reversing
the endpoints negates both the integral and the signed endpoint difference. -/
theorem harmonic_linear_pair (hx : 0 < x) (hxy : x < y) :
    starMean harmonic classical x y =
      x * y * ((Real.log y - Real.log x) / (y - x)) := by
  have hy := hx.trans hxy
  -- 1/y - 1/x = -(y - x)/(x y): the signed coordinate difference is negative.
  have hrec : y⁻¹ - x⁻¹ = -((y - x) / (x * y)) := by
    rw [inv_sub_inv hy.ne' hx.ne', ← neg_div, neg_sub, mul_comm x y]
  -- -log y - (-log x) = -(log y - log x).
  have hlog : -Real.log y - -Real.log x = -(Real.log y - Real.log x) := by ring
  -- Unfold the star mean: with reciprocal input the coordinate function of the identity is
  -- t |-> 1/t, and the identity output decodes trivially. So the mean is the integral of 1/t
  -- from 1/x to 1/y divided by 1/y - 1/x.
  change (∫ t in x⁻¹..y⁻¹, t⁻¹) / (y⁻¹ - x⁻¹) = _
  -- Integrate 1/t (`integral_inv_of_pos`, both endpoints positive): log(1/y) - log(1/x)
  -- = -log y + log x. Substitute `hrec` and `hlog`; numerator and denominator each carry a minus
  -- sign, which cancels (`neg_div_neg_eq`), so the reversed orientation does not matter.
  rw [integral_inv_of_pos (inv_pos.mpr hx) (inv_pos.mpr hy),
    Real.log_div (inv_ne_zero hy.ne') (inv_ne_zero hx.ne'),
    Real.log_inv, Real.log_inv, hrec, hlog, neg_div_neg_eq, div_div_eq_mul_div]
  ring

end GK.Means
