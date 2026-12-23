import GrossmanKatz.Base

/-! # Signed powers, quadratic, harmonic and sigmoidal arithmetic

[GrossmanGrossmanKatz1983], Sections 3.8-3.9, pp. 30-32, gives signed powers
and a sigmoidal generator. Here `power p` decodes with exponent 1/p. Both
quadratic and harmonic scales use the whole real line, including zero.

## What this file proves

One family of signed powers and three particular scales have the following properties.
(1) The signed power `power
p` (`p` nonzero): encode with `x |-> sign(x) |x|^p`, decode with the exponent `1/p`. Its generated
product and quotient are the ordinary ones (`power_mul`, `power_div`); its sum and difference add or
subtract the decoded coordinates and encode the result; for `p > 0` it is continuous and strictly
increasing; its derivative is `p |x|^(p-1)` away from zero (`hasDerivAt_signedPow`); and a generated
derivative between any two power scales exists exactly when the function is classically
differentiable, away from the coordinate singularities (`hasD_power_iff`). (2) The quadratic scale
`quadratic` is the signed square root, with inverse `x |-> x |x|`. Its derivative formulas, the
three quadratic calculi (classical to quadratic, quadratic to classical, quadratic to quadratic),
and its integral and average are proved (for `a < b`, `f` nonnegative and `f^2` integrable the
average is the root mean square, `average_quadratic`), together with the example
`quadratic_derivative_at_zero`. (3) The harmonic scale `harmonic` (`x |-> 1/x`, with `1/0 = 0` as in
Lean) gives the parallel-resistance sum for positive arguments (`harmonic_parallel`), reversed order
on positive numbers (`harmonic_lt_iff`), the harmonic calculi, and the harmonic average, the
reciprocal of the mean reciprocal (`average_harmonic`). (4) The sigmoidal scale maps the reals onto
the open interval (-1, 1); its sum is the relativistic velocity addition law with light speed one
(`sigmoidal_add`). For this scale we treat only the classical-to-sigmoidal derivative.
The result `hasD_sigmoidal` computes this derivative of a
realm-valued function from the ordinary derivative of its underlying real-valued function. Nothing
here is claimed at the endpoints `-1`, `1` of the sigmoidal realm: they are not points of it.
Several theorems assume `a != 0` or `f a != 0` so that the relevant signed-power derivative is taken
at a nonzero argument; behaviour at zero depends on the scale and on the direction of the change of
coordinates.

## Idea of the argument

Write `coord alpha beta f t = beta.symm (f (alpha t))`. To get the generated derivative at `a`,
take the ordinary derivative of this coordinate function at `alpha.symm a` and encode it with
`beta`. The chain rule for `alpha`, `f` and `beta.symm` gives `hasD_of_scale_derivs` when
the three derivatives exist. For the signed power the real power rule applies on either
side of zero. For the quadratic
inverse `x |x|` the derivative at zero is computed from the slope limit. Away from zero
the inverse function rule gives the derivative of the quadratic scale. At zero the scale
has no ordinary derivative (`quadratic_derivative_at_zero`). Integrals and averages
reduce to the identity `coord classical quadratic f = f^2` on nonnegative data. The sigmoidal
sum is a computation with the exponential: with `E(x) = (1+x)/(1-x)` the decoding exponentiates
to `E`, sums multiply `E`, and `(E-1)/(E+1)` returns `(x+y)/(1+xy)`.

## How the route compares with the published one

Statements. [GrossmanKatz1972], Section 7.1, p. 52, defines the signed square
root and its signed-square inverse. Section 8.1, p. 59, assigns zero to the
harmonic generator at zero and notes its discontinuity there. This agrees
with Lean's reciprocal at zero. [GrossmanGrossmanKatz1983], Section 3.8,
p. 30, already defines the signed extension for every nonzero exponent,
with zero mapped to zero and reciprocal exponent for the inverse.
For a nonempty finite sample of positive reals and r nonzero, the generator
with exponent 1/r gives the power mean of order r. Taking r = -1, 1, 2 gives
the harmonic, arithmetic and quadratic means [WikiGeneralizedMean2026].
For nonzero r, a < b, f positive on [a,b] and f^r interval-integrable there,
decode each f(t) to f(t)^r, take the ordinary interval average of those values
and encode the result by raising it to 1/r. The interval results here treat the quadratic and
harmonic cases. The comparison of the derivative
equivalence `hasD_power_iff` for an arbitrary power with published results
remains open. [Torres2021] (Section 2) sets up a general generator arithmetic
but then fixes the exponential generator and defines the derivative for it alone.
That the collinear velocity law is the addition law of the hyperbolic tangent, with tanh of the
rapidity equal to signed velocity over light speed, is stated on [WikiVelocityAddition2026] (sections
"Hyperbolic geometry" and "With rapidity"); that page gives no step-by-step algebra for it, but
its section "Special relativity" gives the equivalent form in which `(1-u)/(1+u)` multiplies,
while our proof multiplies the reciprocal ratio `(1+x)/(1-x)` through `exp` of the coordinate
sum. Our generator is `tanh(t/2)`, so
the coordinate `t` is twice the rapidity. The product-over-sum rule for two parallel resistors
is on [WikiSeriesParallel2026] (section Parallel circuits, Resistance, derived there from a
shared voltage and currents adding; section Combining conductances); Lean takes the
reciprocal-sum expression as the definition of harmonic addition and proves the product-over-sum
formula by clearing denominators. The derivative of an
inverse function (used for `hasDerivAt_quadratic`) appears in [WikiInverseFunctionRule2026].
Its short derivation differentiates `f(g(y)) = y` and assumes `g` differentiable.
In contrast, Mathlib's
`HasDerivAt.of_local_left_inverse` used here needs only continuity of the inverse at the point,
a nonzero derivative of the other function and a local inverse relation, and proves
differentiability. The preface to [GrossmanKatz1972], p. vi, explains the omission
of proofs. We did not compare published proofs of the generated-derivative formulas.

## References

* [GrossmanGrossmanKatz1983] J. Grossman, M. Grossman and R. Katz, Averages: A New Approach,
  Archimedes Foundation, first printing, 1983.
* [GrossmanKatz1972] M. Grossman and R. Katz, "Non-Newtonian Calculus", Lee Press, 1972
  (fourth printing, July 1978), ISBN 0912938013.
* [Torres2021] D. F. M. Torres, "On a Non-Newtonian Calculus of Variations", arXiv:2107.14152
  (2021), Section 2 (definition of the derivative for the exponential generator; first part read).
* [WikiGeneralizedMean2026] Wikipedia, "Generalized mean", special cases.
  https://en.wikipedia.org/wiki/Special:PermanentLink/1387417049#Special_cases
* [WikiVelocityAddition2026] Wikipedia, "Velocity-addition formula", special relativity
  and the treatment of rapidity. https://en.wikipedia.org/wiki/Special:PermanentLink/1386008014
* [WikiSeriesParallel2026] Wikipedia, "Series and parallel circuits", parallel circuits.
  https://en.wikipedia.org/wiki/Special:PermanentLink/1389530460#Resistance_2
* [WikiInverseFunctionRule2026] Wikipedia, "Inverse function rule", lead and short derivation.
  https://en.wikipedia.org/wiki/Special:PermanentLink/1389736804#Derivation
-/

noncomputable section
open Set Filter Topology
namespace GK

/-! ## Power generators -/

/-- For `p != 0`, the odd extension of the real power on positive numbers: `x^p` for `x >= 0` and
`-((-x)^p)` for `x < 0`. The power family uses only nonzero exponents, for which the value at zero
is zero (Lean's total power gives `0^p = 0` for every `p != 0`), so the function is odd. For `p = 1`
it is the identity, for `p = 1/2` the signed square root, for `p = -1` the reciprocal. -/
def signedPow (p x : ℝ) : ℝ := if x < 0 then -((-x) ^ p) else x ^ p

variable {x y p : ℝ}

/-- On nonnegative arguments the signed power is the real power (the `if` takes its else branch). -/
theorem signedPow_of_nonneg (p : ℝ) (hx : 0 ≤ x) : signedPow p x = x ^ p :=
  if_neg (not_lt.mpr hx)

/-- On negative arguments it is minus the real power of the absolute value. -/
theorem signedPow_of_neg (p : ℝ) (hx : x < 0) : signedPow p x = -((-x) ^ p) :=
  if_pos hx

/-- For a nonzero exponent the signed power fixes zero, since `0^p = 0` for `p != 0`. -/
@[simp] theorem signedPow_zero (hp : p ≠ 0) : signedPow p 0 = 0 := by
  rw [signedPow_of_nonneg p le_rfl, Real.zero_rpow hp]

/-- For `p != 0` the signed power is odd: `signedPow p (-x) = - signedPow p x`. Checked by the
sign of `x`. -/
theorem signedPow_neg (hp : p ≠ 0) (x : ℝ) : signedPow p (-x) = -signedPow p x := by
  -- split into x < 0, x = 0, x > 0; for x < 0 and x > 0 the formula swaps the two branches of
  -- the definition and `neg_neg` cancels the double sign, at 0 both sides are 0
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signedPow_of_nonneg p (neg_nonneg.mpr hx.le), signedPow_of_neg p hx, neg_neg]
  · simp [hp]
  · rw [signedPow_of_neg p (neg_neg_of_pos hx), neg_neg, signedPow_of_nonneg p hx.le]

/-- For nonzero `p`, decoding with exponent `1/p` undoes encoding with exponent `p`.
The identity `(|x|^p)^(1/p) = |x|` handles magnitudes. Oddness preserves the sign.
This supplies `left_inv` for `power`. -/
theorem signedPow_leftInverse (hp : p ≠ 0) :
    Function.LeftInverse (signedPow p⁻¹) (signedPow p) := by
  intro x
  rcases lt_or_ge x 0 with hx | hx
  · rw [signedPow_of_neg p hx, signedPow_neg (inv_ne_zero hp),
      signedPow_of_nonneg _ (Real.rpow_nonneg (neg_nonneg.mpr hx.le) p),
      Real.rpow_rpow_inv (neg_nonneg.mpr hx.le) hp, neg_neg]
  · rw [signedPow_of_nonneg p hx, signedPow_of_nonneg _ (Real.rpow_nonneg hx p),
      Real.rpow_rpow_inv hx hp]

/-- Encode with the signed p-th power and decode with the signed (1/p)-th power. `left_inv` is
`signedPow_leftInverse`; `right_inv` is the same statement with `1/p` in place of `p`, using
`(p^-1)^-1 = p`. -/
def power (p : ℝ) (hp : p ≠ 0) : Scale ℝ where
  toFun := signedPow p
  invFun := signedPow p⁻¹
  left_inv := signedPow_leftInverse hp
  right_inv := by
    simpa only [inv_inv] using signedPow_leftInverse (inv_ne_zero hp)

/-- Encoding by `power p` is `signedPow p`, by definition. -/
theorem power_apply (hp : p ≠ 0) (x : ℝ) : power p hp x = signedPow p x := rfl

/-- The inverse of the scale with exponent `p` is the scale with exponent `1/p`. -/
theorem power_symm (hp : p ≠ 0) :
    (power p hp).symm = power p⁻¹ (inv_ne_zero hp) := by
  apply Equiv.ext
  intro x
  rfl

/-- Zero is fixed by every power scale: the generated zero of this arithmetic is the real zero. -/
@[simp] theorem power_zero (hp : p ≠ 0) : power p hp 0 = 0 := signedPow_zero hp
/-- One is fixed by every power scale, since `1^p = 1`. -/
@[simp] theorem power_one (hp : p ≠ 0) : power p hp 1 = 1 := by
  rw [power_apply, signedPow_of_nonneg _ zero_le_one, Real.one_rpow]

/-- With exponent one the power scale is the identity scale, so its calculus is the classical one. -/
theorem power_one_eq_classical : power 1 one_ne_zero = classical := by
  apply Equiv.ext
  intro x
  simp [power_apply, signedPow]

/-- For `p != 0` the signed power is multiplicative. The real rule `(xy)^p = x^p y^p` for
nonnegative numbers (`Real.mul_rpow`) is applied to the absolute values, and the sign of a
product is the product of the signs. -/
theorem signedPow_mul (hp : p ≠ 0) (x y : ℝ) :
    signedPow p (x * y) = signedPow p x * signedPow p y := by
  -- four sign cases for (x, y); in each, rewrite the signed power through the real power of
  -- the absolute values; two negative inputs give two cancelling signs, exactly one negative
  -- input leaves one minus sign
  rcases lt_or_ge x 0 with hx | hx <;> rcases lt_or_ge y 0 with hy | hy
  · rw [signedPow_of_nonneg _ (mul_pos_of_neg_of_neg hx hy).le,
      signedPow_of_neg _ hx, signedPow_of_neg _ hy, neg_mul_neg,
      ← Real.mul_rpow (neg_nonneg.mpr hx.le) (neg_nonneg.mpr hy.le), neg_mul_neg]
  · have h := neg_nonneg.mpr hx.le
    rw [← neg_neg (x * y), ← neg_mul, signedPow_neg hp,
      signedPow_of_nonneg _ (mul_nonneg h hy), Real.mul_rpow h hy,
      signedPow_of_neg _ hx, signedPow_of_nonneg _ hy, neg_mul]
  · have h := neg_nonneg.mpr hy.le
    rw [← neg_neg (x * y), ← mul_neg, signedPow_neg hp,
      signedPow_of_nonneg _ (mul_nonneg hx h), Real.mul_rpow hx h,
      signedPow_of_neg _ hy, signedPow_of_nonneg _ hx, mul_neg]
  · rw [signedPow_of_nonneg _ (mul_nonneg hx hy), Real.mul_rpow hx hy,
      signedPow_of_nonneg _ hx, signedPow_of_nonneg _ hy]

/-- The signed power commutes with the reciprocal (Lean's total reciprocal): `signedPow p (1/x)`
is `1/(signedPow p x)`. For nonnegative `x` this is `Real.inv_rpow`; for negative `x` the
reciprocal keeps the minus sign of the signed power. -/
theorem signedPow_inv (p x : ℝ) : signedPow p x⁻¹ = (signedPow p x)⁻¹ := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [signedPow_of_neg _ (inv_lt_zero.mpr hx), ← inv_neg, Real.inv_rpow
      (neg_nonneg.mpr hx.le), signedPow_of_neg _ hx, inv_neg]
  · rw [signedPow_of_nonneg _ (inv_nonneg.mpr hx), Real.inv_rpow hx,
      signedPow_of_nonneg _ hx]

/-- In a power scale the generated product is the ordinary product: the decoding of `x * y` is
the product of the decodings (the decoding power `1/p` is multiplicative), so encoding that
product returns `x * y`. -/
theorem power_mul (hp : p ≠ 0) (x y : ℝ) : mul (power p hp) x y = x * y := by
  -- compare the decodings: the decode of the generated product is the product of the decodes,
  -- and the decode of `x * y` is the same by multiplicativity of the decoding power `1/p`
  apply (power p hp).symm.injective
  rw [mul, Equiv.symm_apply_apply]
  exact (signedPow_mul (inv_ne_zero hp) x y).symm

/-- Likewise the generated quotient is Lean's total real quotient (a zero divisor included). The
decoding power is
multiplicative and commutes with reciprocals, so it commutes with division. -/
theorem power_div (hp : p ≠ 0) (x y : ℝ) : div (power p hp) x y = x / y := by
  -- compare decodings as in `power_mul`; here the decode of `x / y` is the quotient of the
  -- decodes by `signedPow_mul` and `signedPow_inv`
  apply (power p hp).symm.injective
  rw [div, Equiv.symm_apply_apply]
  change signedPow p⁻¹ x / signedPow p⁻¹ y = signedPow p⁻¹ (x / y)
  rw [div_eq_mul_inv, div_eq_mul_inv, signedPow_mul (inv_ne_zero hp), signedPow_inv]

/-- For a positive exponent the power scale is strictly increasing: the real power is increasing
on nonnegative numbers; on negative numbers the two negations reverse the comparison twice;
and across zero a negative input has negative image while a nonnegative input has nonnegative
image. -/
theorem strictMono_power (hp : 0 < p) : StrictMono (power p hp.ne') := by
  intro x y h
  change signedPow p x < signedPow p y
  -- case on the sign of x, then of y; x < 0 <= y is immediate (negative below nonnegative),
  -- x, y both negative uses `|y| < |x|` and `Real.rpow_lt_rpow`, both nonnegative uses it directly
  rcases lt_or_ge x 0 with hx | hx
  · rw [signedPow_of_neg p hx]
    rcases lt_or_ge y 0 with hy | hy
    · rw [signedPow_of_neg p hy, neg_lt_neg_iff]
      exact Real.rpow_lt_rpow (neg_nonneg.mpr hy.le) (neg_lt_neg h) hp
    · rw [signedPow_of_nonneg p hy]
      exact lt_of_lt_of_le (neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hx) p))
        (Real.rpow_nonneg hy p)
  · rw [signedPow_of_nonneg p hx, signedPow_of_nonneg p (hx.trans h.le)]
    exact Real.rpow_lt_rpow hx h hp

/-- For a positive exponent the power scale is continuous: it is strictly increasing and onto the
reals. To bound the outputs near `x`, take preimages of `f(x) - eps` and `f(x) + eps`; they lie
on opposite sides of `x`, and monotonicity keeps the outputs between the two bounds on that
interval. (Mathlib packages this as an order isomorphism, which is continuous.) -/
theorem continuous_power (hp : 0 < p) : Continuous (power p hp.ne') := by
  exact (StrictMono.orderIsoOfSurjective _ (strictMono_power hp)
    (power p hp.ne').surjective).continuous

/-- At either sign away from zero the two minus signs on the negative
branch cancel in the derivative. Precisely: for `x != 0` the signed power has derivative
`p * |x|^(p-1)`. For `x > 0` this is the real power rule; for `x < 0` the function is locally
`-((-x)^p)`, and the chain rule gives `p * (-x)^(p-1)` with `-x = |x|`. -/
theorem hasDerivAt_signedPow (p : ℝ) (hx : x ≠ 0) :
    HasDerivAt (signedPow p) (p * |x| ^ (p - 1)) x := by
  -- split on the sign of x; near x the signed power coincides with one explicit formula,
  -- so its derivative is that formula's (`congr_of_eventuallyEq` transfers it)
  rcases lt_or_gt_of_ne hx with hx | hx
  · rw [abs_of_neg hx]
    -- x < 0: differentiate `-((-t)^p)` by the chain rule, the inner map `t |-> -t` having
    -- derivative -1; the two minus signs cancel
    have h := ((hasDerivAt_id' x).neg.rpow_const (p := p) (Or.inl (neg_ne_zero.mpr hx.ne))).neg
    simp only [one_mul, neg_mul, neg_neg] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] using fun _ ht => signedPow_of_neg p ht
  · rw [abs_of_pos hx]
    -- x > 0: the ordinary real power rule, valid since the base is nonzero
    apply (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] using fun _ ht => signedPow_of_nonneg p (le_of_lt ht)

/-- A chain rule for a change of input and output coordinates. Neither
scale derivative is required to be nonzero. If `f` has ordinary derivative `d` at `a`, the
encoder `alpha` has derivative `i` at the coordinate `alpha.symm a`, and the decoder `beta.symm`
has derivative `o` at `f a`, then the generated derivative from `alpha` to `beta` exists and is the
encoding of the product `o * d * i`. The coordinate function is `beta.symm o f o alpha`, so this
is the chain rule for a composite of three maps. -/
theorem hasD_of_scale_derivs {α β : Scale ℝ} {f : ℝ → ℝ} {d a i o : ℝ}
    (hf : HasDerivAt f d a) (hi : HasDerivAt α i (α.symm a))
    (ho : HasDerivAt β.symm o (f a)) :
    HasD α β f (β (o * d * i)) a := by
  -- `coord alpha beta f = beta.symm o f o alpha`; the claimed value decodes back to `o * d * i`,
  -- and the chain rule is applied twice: first `beta.symm o f` is differentiated at `a`, then
  -- composed with `alpha` at `alpha.symm a`, whose image is `alpha (alpha.symm a) = a`
  rw [HasD, Equiv.symm_apply_apply]
  exact (ho.comp a hf).comp_of_eq _ hi (α.apply_symm_apply a).symm

/-- Differential transport for all pairs of powers, including negative
exponents. At zero use a separate argument for the appropriate scale. Hypotheses: `f` has
ordinary derivative `d` at `a`, `a != 0` and `f a != 0`; these keep both signed powers away
from zero, where their derivatives are given by `hasDerivAt_signedPow`. The conclusion
is `hasD_of_scale_derivs` with `i` the derivative of the input scale and `o` that of the
inverse of the output scale. -/
theorem hasD_power {q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) {f : ℝ → ℝ} {d a : ℝ}
    (hf : HasDerivAt f d a) (ha : a ≠ 0) (hfa : f a ≠ 0) :
    HasD (power p hp) (power q hq) f
      (power q hq (q⁻¹ * |f a| ^ (q⁻¹ - 1) * d * (p * |(power p hp).symm a| ^ (p - 1)))) a := by
  -- the derivatives needed by the chain rule: of `f` at `a` (given), of the input encoder at
  -- the decoded value of `a` (nonzero because `a` is), and of the output decoder at `f a`
  -- (nonzero by assumption)
  apply hasD_of_scale_derivs hf
  · apply hasDerivAt_signedPow
    -- if the decoded point were 0 then `a` itself would be 0, since the power scale fixes 0
    intro he
    apply ha
    rw [← (power p hp).apply_symm_apply a, he, power_zero]
  · exact hasDerivAt_signedPow _ hfa

/-- Recover an ordinary derivative from a generated derivative. Differentiability
of the inverse changes of coordinates suffices. Hypotheses: `f` has generated derivative `d`
from `alpha` to `beta` at `a`, `alpha.symm` has derivative `i` at `a`, and `beta` has derivative
`o` at the decoded value `beta.symm (f a)`. Then `f` has ordinary derivative `o * beta.symm d * i`.
It is the converse chain rule: `f = beta o coord o alpha.symm`. -/
theorem HasD.to_derivAt_of_scale_derivs {α β : Scale ℝ} {f : ℝ → ℝ} {d a i o : ℝ}
    (hf : HasD α β f d a) (hi : HasDerivAt α.symm i a)
    (ho : HasDerivAt β o (β.symm (f a))) :
    HasDerivAt f (o * β.symm d * i) a := by
  -- write `f = beta o coord o alpha.symm` and differentiate: `coord` has derivative
  -- `beta.symm d` at the decoded point (that is `hf`), `beta` has derivative `o`, and
  -- `alpha.symm` has derivative `i`
  have h := (ho.comp_of_eq _ (show HasDerivAt _ _ _ from hf) (coord_symm α β f a).symm).comp a hi
  simpa only [Function.comp_def, coord, Equiv.apply_symm_apply] using h

/-- Away from the coordinate singularities, existence of a generated
derivative for any pair of powers is equivalent to classical differentiability. Hypotheses:
`a != 0` and `f a != 0`, nonzero exponents `p`, `q`. Forward direction: `to_derivAt_of_scale_derivs`
with the two signed-power derivatives. Backward: `hasD_power`. -/
theorem hasD_power_iff {q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) {f : ℝ → ℝ} {a : ℝ}
    (ha : a ≠ 0) (hfa : f a ≠ 0) :
    (∃ d, HasD (power p hp) (power q hq) f d a) ↔ DifferentiableAt ℝ f a := by
  constructor
  · rintro ⟨d, hd⟩
    -- the decoded value of `f a` is nonzero because `f a` is, so the derivative formula for
    -- the signed power applies there
    have he : (power q hq).symm (f a) ≠ 0 := by
      intro h
      apply hfa
      rw [← (power q hq).apply_symm_apply (f a), h, power_zero]
    exact (hd.to_derivAt_of_scale_derivs (hasDerivAt_signedPow p⁻¹ ha)
      (hasDerivAt_signedPow q he)).differentiableAt
  · intro hd
    exact ⟨_, hasD_power hp hq hd.hasDerivAt ha hfa⟩

/-! ## Quadratic scale and the three quadratic calculi -/

-- The signed square root is `sign(x) sqrt |x|`. Its inverse is `x |-> x |x|` (`quadratic_symm`),
-- so for nonnegative values the inverse squares them before averaging and the encoding takes
-- the square root afterward.
/-- The signed square root, defined on all of ℝ. -/
def quadratic : Scale ℝ := power (1 / 2) (by norm_num)

/-- On nonnegative numbers the quadratic scale is the square root. -/
theorem quadratic_of_nonneg (hx : 0 ≤ x) : quadratic x = Real.sqrt x := by
  rw [quadratic, power_apply, signedPow_of_nonneg _ hx, Real.sqrt_eq_rpow]

/-- On negative numbers it is minus the square root of the absolute value. -/
theorem quadratic_of_neg (hx : x < 0) : quadratic x = -Real.sqrt (-x) := by
  rw [quadratic, power_apply, signedPow_of_neg _ hx, Real.sqrt_eq_rpow]

/-- The inverse of the signed square root is the signed square: the power scale of exponent 2. -/
theorem quadratic_symm_power : quadratic.symm = power 2 (by norm_num) := by
  rw [quadratic, power_symm]
  norm_num

/-- The inverse of the quadratic scale is `x |-> x * |x|`, the square that keeps the sign. -/
@[simp] theorem quadratic_symm (x : ℝ) : quadratic.symm x = x * |x| := by
  rw [quadratic_symm_power, power_apply]
  -- two cases by the sign of x; each reduces the signed square to `x * |x|` by `ring` or `sq`
  rcases lt_or_ge x 0 with hx | hx
  · rw [signedPow_of_neg _ hx, Real.rpow_two, abs_of_neg hx]
    ring
  · rw [signedPow_of_nonneg _ hx, Real.rpow_two, abs_of_nonneg hx, sq]

/-- On nonnegative numbers the inverse is the ordinary square. -/
theorem quadratic_symm_of_nonneg (hx : 0 ≤ x) : quadratic.symm x = x ^ 2 := by
  rw [quadratic_symm, abs_of_nonneg hx, sq]

/-- The quadratic order is the usual order: the scale is increasing (its inverse, the signed
square, is strictly increasing by `strictMono_power`). -/
theorem quadratic_lt_iff : lt quadratic x y ↔ x < y := by
  rw [lt, quadratic_symm_power]
  exact (strictMono_power (p := 2) (by norm_num)).lt_iff_lt

/-- The signed square root is continuous (`continuous_power` with exponent `1/2`). -/
theorem quadratic_continuous : Continuous quadratic :=
  continuous_power (p := 1 / 2) (by norm_num)

/-- For nonnegative `x`, `y` the quadratic sum is the Pythagorean sum `sqrt (x^2 + y^2)`. -/
theorem quadratic_add (hx : 0 ≤ x) (hy : 0 ≤ y) :
    add quadratic x y = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [add, quadratic_symm_of_nonneg hx, quadratic_symm_of_nonneg hy]
  exact quadratic_of_nonneg (by positivity)

/-- The inverse scale is differentiable even at zero, despite the
absolute value in its formula. The derivative of `x |-> x |x|` is `2 |x|` at every point. Away
from zero this is the power rule of `hasDerivAt_signedPow` with exponent 2. At zero the slope
`(t |t| - 0) / t` equals `|t|`, which tends to 0 as `t -> 0` by continuity of the absolute value,
so the derivative at zero is `0 = 2 |0|`. -/
theorem hasDerivAt_quadratic_symm (x : ℝ) :
    HasDerivAt quadratic.symm (2 * |x|) x := by
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    -- the absolute value is continuous, so |t| -> |0| = 0 as t -> 0
    have h : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 |(0 : ℝ)|) :=
      continuous_abs.continuousAt.continuousWithinAt
    simp only [abs_zero, mul_zero] at h ⊢
    apply h.congr'
    -- for t != 0 the slope `t^-1 * (t |t|)` equals `|t|`, so the two limits agree
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp [← mul_assoc, inv_mul_cancel₀ ht']
  · rw [quadratic_symm_power]
    change HasDerivAt (signedPow 2) _ _
    have h := hasDerivAt_signedPow 2 hx
    norm_num at h
    exact h

/-- The quadratic scale has derivative `(2 |x|)^-1` at the point `x |x|`, for `x != 0`. This is
the inverse function rule [WikiInverseFunctionRule2026]: the signed square `x |-> x |x|` has the
nonzero derivative `2 |x|` at `x`, the scale is continuous at `x |x|`, and applying the signed
square after the scale gives back `t` for `t` near `x |x|`. -/
theorem hasDerivAt_quadratic (hx : x ≠ 0) :
    HasDerivAt quadratic (2 * |x|)⁻¹ (quadratic.symm x) := by
  -- Mathlib's inverse function rule needs: continuity of `quadratic` at `quadratic.symm x`, the
  -- nonzero derivative of `quadratic.symm` at `x`, and `quadratic.symm (quadratic t) = t`
  -- near `quadratic.symm x`
  apply HasDerivAt.of_local_left_inverse quadratic_continuous.continuousAt
    (f := quadratic.symm)
  · rw [Equiv.apply_symm_apply]
    exact hasDerivAt_quadratic_symm _
  · exact mul_ne_zero two_ne_zero (abs_ne_zero.mpr hx)
  · exact Eventually.of_forall quadratic.symm_apply_apply

/-- A function with ordinary derivative `d` at `a` has a derivative from the classical to the
quadratic calculus, namely the signed square root of `2 |f a| d`. Its coordinate function is
`t |-> f t * |f t|`, whose derivative at `a` is `2 |f a| d` by the chain rule with
`hasDerivAt_quadratic_symm`. -/
theorem hasD_quadratic {f : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a) :
    HasD classical quadratic f (quadratic (2 * |f a| * d)) a := by
  rw [HasD, Equiv.symm_apply_apply]
  exact (hasDerivAt_quadratic_symm _).comp _ hf

/-- From the quadratic to the classical calculus: if `f` has ordinary derivative `d` at `a != 0`,
the derivative is `d / (2 |a|)`. Chain rule for `t |-> f (quadratic t)`, using
`hasDerivAt_quadratic` for the inner map. -/
theorem hasD_anaquadratic {f : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a)
    (ha : a ≠ 0) : HasD quadratic classical f (d / (2 * |a|)) a := by
  rw [HasD, classical_symm, div_eq_mul_inv]
  exact hf.comp_of_eq _ (hasDerivAt_quadratic ha) (quadratic.apply_symm_apply a).symm

/-- Quadratic to quadratic: if `f` has ordinary derivative `d` at `a != 0`, the derivative is the
signed square root of `|f a| * d / |a|`. The coordinate function is `quadratic.symm o f o
quadratic`, whose derivative `2 |f a| * d * (2 |a|)^-1` simplifies to `|f a| * d / |a|`. -/
theorem hasD_biquadratic {f : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a)
    (ha : a ≠ 0) : HasD quadratic quadratic f (quadratic (|f a| * d / |a|)) a := by
  -- the common factor 2 cancels (`mul_div_mul_left`), which turns the chain-rule product
  -- into the stated expression
  have he : |f a| * d / |a| = 2 * |f a| * d * (2 * |a|)⁻¹ := by
    rw [← div_eq_mul_inv, mul_assoc, mul_div_mul_left _ _ two_ne_zero]
  rw [he]
  exact hasD_of_scale_derivs hf (hasDerivAt_quadratic ha) (hasDerivAt_quadratic_symm _)

/-- If `f a != 0` and `f` has a classical-to-quadratic derivative `d`, then `f` has the ordinary
derivative `quadratic.symm d / (2 |f a|)`. It inverts `hasD_quadratic`: the coordinate function
`F = f |f|` has derivative `quadratic.symm d` at `a`; since `f = quadratic o F`, the chain rule
multiplies by the derivative of `quadratic` at `F a`, namely `1 / (2 |f a|)`. -/
theorem HasD.derivAt_of_quadratic {f : ℝ → ℝ} {d a : ℝ}
    (hf : HasD classical quadratic f d a) (hfa : f a ≠ 0) :
    HasDerivAt f ((2 * |f a|)⁻¹ * quadratic.symm d) a := by
  simpa only [mul_one] using
    hf.to_derivAt_of_scale_derivs (hasDerivAt_id' a) (hasDerivAt_quadratic hfa)

/-- An anaquadratic derivative always implies a classical derivative.
At the origin this forces the classical derivative to be zero. Precisely: if the derivative
from the quadratic to the classical calculus is `d` at `a`, then `f` has ordinary derivative
`d * (2 |a|)`, which is 0 at `a = 0`. Here the scale `quadratic.symm` has derivative `2 |a|`
(`hasDerivAt_quadratic_symm`), and no restriction `a != 0` is needed. -/
theorem HasD.derivAt_of_anaquadratic {f : ℝ → ℝ} {d a : ℝ}
    (hf : HasD quadratic classical f d a) : HasDerivAt f (d * (2 * |a|)) a := by
  simpa only [one_mul, classical_symm] using
    hf.to_derivAt_of_scale_derivs (hasDerivAt_quadratic_symm a) (hasDerivAt_id' (f a))

-- With classical input and quadratic output, the coordinate function of `quadratic` is the
-- identity, which gives the generated derivative 1 at zero.
/-- The signed square root has a quadratic derivative at zero but no
ordinary derivative there. Compare the nonzero hypothesis in `HasD.derivAt_of_quadratic`. -/
theorem quadratic_derivative_at_zero :
    HasD classical quadratic quadratic 1 0 ∧ ¬ DifferentiableAt ℝ quadratic 0 := by
  -- decoding after encoding is the identity, so the coordinate function is `t |-> t`
  have he : coord classical quadratic quadratic = fun t => t := by
    funext t
    exact quadratic.symm_apply_apply t
  constructor
  · rw [HasD, he, quadratic_symm, abs_one, mul_one, classical_symm]
    exact hasDerivAt_id' 0
  · intro hd
    -- a classical derivative would force the identity to have derivative 0 at 0, against 1
    have h := hasD_quadratic hd.hasDerivAt
    rw [HasD, he, Equiv.symm_apply_apply, classical_symm, quadratic_of_nonneg le_rfl,
        Real.sqrt_zero, abs_zero, mul_zero, zero_mul] at h
    exact zero_ne_one (h.unique (hasDerivAt_id' _))

/-- For `a <= b` and `f >= 0` on `[a, b]` the quadratic integral is the square root of Lean's
interval integral of `f^2` (that integral is zero if `f^2` is not integrable). Hypotheses:
`a <= b` and `f t >= 0` on `[a, b]`. On that interval the coordinate function
`t |-> f t * |f t|` equals `f t ^ 2`, so the integrals agree. That integral is nonnegative
since `a <= b`, and encoding it with `quadratic` takes its square root. -/
theorem integral_quadratic {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, 0 ≤ f t) :
    integral classical quadratic f a b = Real.sqrt (∫ t in a..b, f t ^ 2) := by
  -- on the interval, nonnegativity of f turns `f |f|` into `f^2`
  have he : EqOn (coord classical quadratic f) (fun t => f t ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun t ht => quadratic_symm_of_nonneg (hf t ht)
  rw [integral, classical_symm, classical_symm, intervalIntegral.integral_congr he]
  exact quadratic_of_nonneg (intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _)

/-- For `a < b` and `f >= 0` on `[a, b]`, the quadratic average is the square root of the mean of
`f^2` over `[a, b]`. If `f^2` is interval integrable this is the usual root mean square, the
power mean of exponent 2 [WikiGeneralizedMean2026], here with the generator `quadratic` of
exponent `1/2`; Lean assigns the integral the value zero in the nonintegrable case. -/
theorem average_quadratic {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ t ∈ Icc a b, 0 ≤ f t) :
    average classical quadratic f a b = Real.sqrt ((∫ t in a..b, f t ^ 2) / (b - a)) := by
  -- as in `integral_quadratic`: on the interval the coordinate function is `f^2`
  have he : EqOn (coord classical quadratic f) (fun t => f t ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact fun t ht => quadratic_symm_of_nonneg (hf t ht)
  rw [average, classical_symm, classical_symm, intervalIntegral.integral_congr he]
  exact quadratic_of_nonneg (div_nonneg
    (intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _) (sub_nonneg.mpr hab.le))

/-! ## Harmonic scale and its three calculi -/

/-- The harmonic scale is `x |-> 1/x` on the real line with Lean's convention `1/0 = 0`.
It is its own inverse (`inv_inv`). It is discontinuous at zero
since its values at `1/n` grow without bound (`not_continuousAt_harmonic_zero`). -/
def harmonic : Scale ℝ where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv

/-- Encoding by the harmonic scale is the reciprocal. -/
@[simp] theorem harmonic_apply (x : ℝ) : harmonic x = x⁻¹ := rfl
/-- Decoding is the reciprocal too, since the scale is its own inverse. -/
@[simp] theorem harmonic_symm (x : ℝ) : harmonic.symm x = x⁻¹ := rfl

/-- The power scale of exponent `-1` is the harmonic scale: the signed power of `-1` is the
reciprocal on negatives and on nonnegatives alike. -/
theorem power_neg_one_eq_harmonic : power (-1) (by norm_num) = harmonic := by
  apply Equiv.ext
  intro x
  rcases lt_or_ge x 0 with hx | hx
  · rw [power_apply, signedPow_of_neg _ hx, Real.rpow_neg_one, inv_neg, neg_neg, harmonic_apply]
  · rw [power_apply, signedPow_of_nonneg _ hx, Real.rpow_neg_one, harmonic_apply]

/-- The harmonic sum of `x` and `y` is `(1/x + 1/y)^-1`, by definition. -/
theorem harmonic_add (x y : ℝ) : add harmonic x y = (x⁻¹ + y⁻¹)⁻¹ := rfl

/-- Parallel resistance, with the nonsingularity conditions explicit. For positive `x`, `y`
the harmonic sum is `x y / (x + y)`: the product-over-sum rule for two resistors in parallel
[WikiSeriesParallel2026]. Since `1/x + 1/y = (x + y) / (x y) > 0`, taking the reciprocal gives
`x y / (x + y)`; `field_simp` clears the denominators using `x > 0`, `y > 0`, `x + y > 0`, and
`ring` checks the resulting polynomial identity. -/
theorem harmonic_parallel (hx : 0 < x) (hy : 0 < y) :
    add harmonic x y = x * y / (x + y) := by
  rw [harmonic_add, inv_eq_one_div]
  have h : 0 < x + y := add_pos hx hy
  field_simp
  ring

/-- The harmonic order reverses the usual one on positive numbers: `x` is below `y` in the
harmonic order iff `y < x`. -/
theorem harmonic_lt_iff (hx : 0 < x) (hy : 0 < y) : lt harmonic x y ↔ y < x :=
  inv_lt_inv₀ hx hy

/-- The natural numbers converge harmonically to zero and have no classical
finite limit. Both claims use the same sequence. The sequence `n` converges to zero in harmonic
coordinates because `1/n -> 0`; in ordinary coordinates it tends to infinity, so it has no
finite limit. -/
theorem harmonic_nat_limit :
    Tendsto (fun n : ℕ => harmonic.symm (n : ℝ)) atTop (𝓝 (harmonic.symm 0)) ∧
      ∀ a : ℝ, ¬ Tendsto (fun n : ℕ => (n : ℝ)) atTop (𝓝 a) := by
  constructor
  · simpa only [harmonic_symm, inv_zero] using tendsto_inverse_atTop_nhds_zero_nat
  · exact fun a => not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop a

/-- The harmonic scale is not continuous at 0. Along the sequence `1/n -> 0` its values are `n`,
which tend to infinity, while `harmonic 0 = 0`; a continuous map would carry the convergent
sequence to one converging to `0`, contradicting `harmonic_nat_limit`. -/
theorem not_continuousAt_harmonic_zero : ¬ ContinuousAt harmonic 0 := by
  intro hc
  have h := hc.tendsto.comp tendsto_inverse_atTop_nhds_zero_nat
  exact harmonic_nat_limit.2 0 (by simpa [Function.comp_def] using h)

/-- At the point `x^-1` the harmonic scale has derivative `-(x^2)`, for `x != 0`. It is the
derivative of `t |-> t^-1`, which at `t = x^-1` is `-t^-2 = -x^2`. -/
theorem hasDerivAt_harmonic (hx : x ≠ 0) :
    HasDerivAt harmonic (-(x ^ 2)) (harmonic.symm x) := by
  simpa only [inv_pow, inv_inv] using hasDerivAt_inv (inv_ne_zero hx)

/-- Classical to harmonic: if `f` has derivative `d` at `a` and `f a != 0`, the generated
derivative is `(-d / f(a)^2)^-1`. The coordinate function is `1/f`, whose derivative is
`-d / f(a)^2` by the reciprocal rule; the encoding is the reciprocal. -/
theorem hasD_harmonic {f : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a)
    (hfa : f a ≠ 0) : HasD classical harmonic f (-d / f a ^ 2)⁻¹ a := by
  rw [HasD, harmonic_symm, inv_inv]
  exact hf.inv hfa

/-- Harmonic to classical: if `f` has ordinary derivative `d` at `a != 0`, the derivative is
`d * (-(a^2))`. Chain rule through
the scale `t |-> t^-1`, which has derivative `-(a^2)` at the coordinate of `a`
(`hasDerivAt_harmonic`). -/
theorem hasD_anaharmonic {f : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a)
    (ha : a ≠ 0) : HasD harmonic classical f (d * -(a ^ 2)) a := by
  exact hf.comp_of_eq _ (hasDerivAt_harmonic ha) (harmonic.apply_symm_apply a).symm

/-- Harmonic to harmonic: if `f` has ordinary derivative `d` at `a`, with `a != 0` and
`f a != 0`, the derivative is
`(d * a^2 / f(a)^2)^-1`. The two factors `-d / f(a)^2` and `-(a^2)` multiply to
`d * a^2 / f(a)^2`, the minus signs cancelling (checked by `ring`). -/
theorem hasD_biharmonic {f : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a)
    (ha : a ≠ 0) (hfa : f a ≠ 0) : HasD harmonic harmonic f (d * a ^ 2 / f a ^ 2)⁻¹ a := by
  rw [HasD, harmonic_symm, inv_inv]
  -- the derivative of `1/f` at `a` is `-d / f(a)^2` and the input encoder has derivative
  -- `-(a^2)`; multiplying cancels the two minus signs
  have he : d * a ^ 2 / f a ^ 2 = (-d / f a ^ 2) * -(a ^ 2) := by ring
  rw [he]
  exact (hf.inv hfa).comp_of_eq _ (hasDerivAt_harmonic ha) (harmonic.apply_symm_apply a).symm

/-- If `f a != 0` and `f` has a classical-to-harmonic derivative `d`, then `f` has the ordinary
derivative `-(f a)^2 * d^-1`. The coordinate function `1/f` has derivative `d^-1`, and `f` is
recovered by composing with the reciprocal. -/
theorem HasD.derivAt_of_harmonic {f : ℝ → ℝ} {d a : ℝ}
    (hf : HasD classical harmonic f d a) (hfa : f a ≠ 0) :
    HasDerivAt f (-(f a ^ 2) * d⁻¹) a := by
  simpa only [mul_one, harmonic_symm] using
    hf.to_derivAt_of_scale_derivs (hasDerivAt_id' a) (hasDerivAt_harmonic hfa)

/-- If `f` has a harmonic-to-classical derivative `d` at `a != 0`, then `f` has the ordinary
derivative `d * (-(a^2)^-1)`, that is `d` times minus the reciprocal of `a^2`. Write
`F(t) = f(1/t)`; since `f(x) = F(1/x)`, the chain rule multiplies `F'(1/a) = d` by the derivative
of the reciprocal at `a`, which is `-1/a^2`. -/
theorem HasD.derivAt_of_anaharmonic {f : ℝ → ℝ} {d a : ℝ}
    (hf : HasD harmonic classical f d a) (ha : a ≠ 0) :
    HasDerivAt f (d * -(a ^ 2)⁻¹) a := by
  simpa only [one_mul, classical_symm] using
    hf.to_derivAt_of_scale_derivs (hasDerivAt_inv ha) (hasDerivAt_id' (f a))

/-- The harmonic integral is the reciprocal of the integral of the reciprocal, by definition. -/
theorem integral_harmonic (f : ℝ → ℝ) (a b : ℝ) :
    integral classical harmonic f a b = (∫ t in a..b, (f t)⁻¹)⁻¹ := rfl

/-- The harmonic average is the reciprocal of the mean of the reciprocals over `[a, b]`. For
positive data with integrable reciprocals and `a < b` this is the continuous analogue of the
power mean of exponent `-1` [WikiGeneralizedMean2026]; as a Lean formula it is total, and is
zero for `a = b`. -/
theorem average_harmonic (f : ℝ → ℝ) (a b : ℝ) :
    average classical harmonic f a b = ((∫ t in a..b, (f t)⁻¹) / (b - a))⁻¹ := rfl

/-- This example separates ordinary and harmonic differentiability at zero. The harmonic scale
has a classical-to-harmonic derivative 1 at 0: its coordinate function is the identity. But it
is not continuous at 0, hence not differentiable there in the ordinary sense. -/
theorem harmonic_derivative_at_zero :
    HasD classical harmonic harmonic 1 0 ∧ ¬ DifferentiableAt ℝ harmonic 0 := by
  constructor
  · have h : coord classical harmonic harmonic = fun t => t := by
      funext t
      exact harmonic.symm_apply_apply t
    rw [HasD, h, harmonic_symm, inv_one, classical_symm]
    exact hasDerivAt_id' 0
  · exact fun h => not_continuousAt_harmonic_zero h.continuousAt

/-! ## Sigmoidal arithmetic

The two endpoints are excluded from the field. They have no finite
preimages under the generator. -/

/-- The open interval (-1, 1) as a type, the realm of the sigmoidal arithmetic. The endpoints
`-1` and `1` are excluded: they are not images of any real number. -/
abbrev SigmoidRealm := {x : ℝ // x ∈ Ioo (-1 : ℝ) 1}

/-- For `y` in (-1, 1) the ratio `(1 + y) / (1 - y)` is positive, so its logarithm exists. -/
theorem sigmoidal_ratio_pos (y : SigmoidRealm) : 0 < (1 + y.val) / (1 - y.val) :=
  div_pos (by linarith [y.property.1]) (sub_pos.mpr y.property.2)

/-- The sigmoidal generator `t |-> (e^t - 1) / (e^t + 1)`, which equals `tanh (t / 2)`, with
inverse `y |-> log ((1 + y) / (1 - y))` (twice the inverse hyperbolic tangent). The first field
proves the value lies in (-1, 1); `left_inv` and `right_inv` solve for `e^t` and for `y`. -/
def sigmoidal : Scale SigmoidRealm where
  toFun t := ⟨(Real.exp t - 1) / (Real.exp t + 1), by
    -- with e = exp t > 0 we have -1 < (e-1)/(e+1) < 1, since -(e+1) < e-1 < e+1
    have h := Real.exp_pos t
    have h' : 0 < Real.exp t + 1 := by positivity
    exact ⟨(lt_div_iff₀ h').mpr (by linarith), (div_lt_iff₀ h').mpr (by linarith)⟩⟩
  invFun y := Real.log ((1 + y.val) / (1 - y.val))
  left_inv t := by
    -- show `log ((1+s)/(1-s)) = t` for `s = (e-1)/(e+1)`: the ratio equals `e = exp t`,
    -- because `1+s = 2e/(e+1)` and `1-s = 2/(e+1)`
    dsimp
    have h := Real.exp_pos t
    have h' : 0 < Real.exp t + 1 := by positivity
    have h'' : (Real.exp t - 1) / (Real.exp t + 1) < 1 :=
      (div_lt_iff₀ h').mpr (by linarith)
    suffices he : (1 + (Real.exp t - 1) / (Real.exp t + 1)) /
        (1 - (Real.exp t - 1) / (Real.exp t + 1)) = Real.exp t by
      rw [he, Real.log_exp]
    rw [div_eq_iff (sub_pos.mpr h'').ne']
    field_simp
    ring
  right_inv y := by
    -- show `(e-1)/(e+1) = y` where `e = exp (log ((1+y)/(1-y))) = (1+y)/(1-y)`; clearing
    -- denominators leaves a polynomial identity, checked by `ring`
    apply Subtype.ext
    dsimp
    have h := sigmoidal_ratio_pos y
    have hh := sub_pos.mpr y.property.2
    rw [Real.exp_log h, div_eq_iff (by positivity)]
    field_simp
    ring

/-- The value of the sigmoidal scale at `t` is `(e^t - 1) / (e^t + 1)`, by definition. -/
@[simp] theorem sigmoidal_val (t : ℝ) :
    (sigmoidal t).val = (Real.exp t - 1) / (Real.exp t + 1) := rfl

/-- The inverse of the sigmoidal scale is `log ((1 + y) / (1 - y))`, by definition. -/
theorem sigmoidal_symm (y : SigmoidRealm) :
    sigmoidal.symm y = Real.log ((1 + y.val) / (1 - y.val)) := rfl

/-- Exponentiating the decoding gives the ratio `(1 + y) / (1 - y)` (the logarithm of a
positive number is undone by the exponential). -/
theorem exp_sigmoidal_symm (y : SigmoidRealm) :
    Real.exp (sigmoidal.symm y) = (1 + y.val) / (1 - y.val) :=
  Real.exp_log (sigmoidal_ratio_pos y)

/-- The relativistic velocity addition law in units with light speed one. The sigmoidal sum of
`x`, `y` in (-1, 1) is `(x + y) / (1 + x y)`, the collinear velocity law, which is the addition
law of the hyperbolic tangent [WikiVelocityAddition2026]. Proof: `exp` of the decoded sum is the
product `E(x) E(y)` with `E(x) = (1+x)/(1-x)`, so the sum equals `(E-1)/(E+1)` with
`E = E(x) E(y)`; clearing denominators, the numerator
`(1+x)(1+y) - (1-x)(1-y)` is `2 (x + y)` and the denominator `(1+x)(1+y) + (1-x)(1-y)`
is `2 (1 + x y)`. Positivity of `1 + x y` follows from `(1-x)(1-y) > 0` and
`(1+x)(1+y) > 0`, whose sum is `2 + 2 x y`. -/
theorem sigmoidal_add (x y : SigmoidRealm) :
    (add sigmoidal x y).val = (x.val + y.val) / (1 + x.val * y.val) := by
  have hx := sub_pos.mpr x.property.2
  have hy := sub_pos.mpr y.property.2
  have htx : 0 < 1 + x.val := by linarith [x.property.1]
  have hty : 0 < 1 + y.val := by linarith [y.property.1]
  have hden : 0 < 1 + x.val * y.val := by
    nlinarith [mul_pos hx hy, mul_pos htx hty]
  rw [add, sigmoidal_val, Real.exp_add, exp_sigmoidal_symm, exp_sigmoidal_symm,
    div_eq_div_iff (by positivity) hden.ne']
  field_simp
  ring

/-- The sigmoidal difference is `(x - y) / (1 - x y)`. Same computation as `sigmoidal_add` with
a quotient of the exponentials; the denominator is positive because
`(1-x)(1+y) + (1+x)(1-y) = 2 - 2 x y` is a sum of positive products. -/
theorem sigmoidal_sub (x y : SigmoidRealm) :
    (sub sigmoidal x y).val = (x.val - y.val) / (1 - x.val * y.val) := by
  have hx := sub_pos.mpr x.property.2
  have hy := sub_pos.mpr y.property.2
  have htx : 0 < 1 + x.val := by linarith [x.property.1]
  have hty : 0 < 1 + y.val := by linarith [y.property.1]
  have hden : 0 < 1 - x.val * y.val := by
    nlinarith [mul_pos hx hty, mul_pos htx hy]
  rw [sub, sigmoidal_val, Real.exp_sub, exp_sigmoidal_symm, exp_sigmoidal_symm,
    div_eq_div_iff (by positivity) hden.ne']
  field_simp
  ring

/-- The real function `t |-> (sigmoidal t).val` has derivative `(1 - s^2) / 2` where `s` is its
value at `x` (the identity `tanh (t/2)' = (1 - tanh^2) / 2`). Quotient rule applied to
`(e^t - 1) / (e^t + 1)`, giving `2 e / (e+1)^2`, which equals `(1 - s^2)/2`. -/
theorem hasDerivAt_sigmoidal_val (x : ℝ) :
    HasDerivAt (fun t => (sigmoidal t).val) ((1 - (sigmoidal x).val ^ 2) / 2) x := by
  have h := Real.hasDerivAt_exp x
  have hx : 0 < Real.exp x + 1 := by positivity
  have h' := (h.sub_const 1).div (h.add_const 1) hx.ne'
  -- the quotient rule gives `2e / (e+1)^2`; to match `(1 - s^2)/2` with `s = (e-1)/(e+1)`,
  -- `field_simp` clears the nonzero denominator (`e > 0`) and `ring` checks
  -- `(e+1)^2 - (e-1)^2 = 4e`
  convert h' using 1
  rw [sigmoidal_val]
  field_simp
  ring

/-- Classical to sigmoidal: for `f` with values in (-1, 1) and real derivative `d` of
`t |-> (f t).val` at `a`, the generated derivative is the encoding of `2 d / (1 - (f a)^2)`.
The coordinate function is `log ((1 + f) / (1 - f))`, whose derivative is
`f' / (1 + f) + f' / (1 - f) = 2 f' / (1 - f^2)` (logarithm of a positive quotient). -/
theorem hasD_sigmoidal {f : ℝ → SigmoidRealm} {d a : ℝ}
    (hf : HasDerivAt (fun t => (f t).val) d a) :
    HasD classical sigmoidal f (sigmoidal (2 * d / (1 - (f a).val ^ 2))) a := by
  rw [HasD, Equiv.symm_apply_apply, classical_symm]
  have hu : 0 < 1 - (f a).val := sub_pos.mpr (f a).property.2
  have hv : 0 < 1 + (f a).val := by linarith [(f a).property.1]
  -- derivative of `log ((1 + f) / (1 - f))` by the quotient rule and the logarithm rule; the
  -- ratio is positive, and `1 - f^2 = (1 - f)(1 + f)` lets `field_simp` and `ring` match it
  -- with `2 d / (1 - f^2)`
  have h := ((hf.const_add 1).fun_div ((hasDerivAt_const a (1 : ℝ)).fun_sub hf) hu.ne').log
    (sigmoidal_ratio_pos (f a)).ne'
  have he : 1 - (f a).val ^ 2 = (1 - (f a).val) * (1 + (f a).val) := by ring
  convert h using 1
  rw [he]
  field_simp
  ring

end GK
