import GrossmanKatz.Differential

/-! # Integration and the Basic Theorem
Non-Newtonian Calculus §§6.4–6.7. All integrals use the oriented interval
integral in real coordinates. Reversed bounds are allowed, and equal bounds
give the generated zero. Statements about genuine averages require distinct
endpoints. The discrete theorem uses n subintervals, hence n + 1 nodes.
The corresponding statements appear on pp. 41-44 of [GrossmanKatz1972].

## What this file proves

The generated integral is the real interval integral of the coordinate function
`t |-> beta.symm (f (alpha t))` (read the input through `alpha`, the output through `beta`),
encoded back by `beta`. The generated average divides that real integral by the signed length
`alpha.symm b - alpha.symm a` before encoding; at equal endpoints Lean gives the generated zero
for both. The file proves, in the arithmetic of `B`: for the
integral and the average, the rules for reversed bounds, constants, sums and constant factors;
for the integral, additivity across two successive spans (`integral_adjacent`); and
monotonicity of both for increasing coordinate bounds, under the stated integrability and
pointwise-order hypotheses. It then proves the two fundamental theorems (`firstFTC_local`,
`firstFTC`, `firstFTC_interior`, `secondFTC`) and the Basic Theorem `basic`: if `f` has
derivative `g` at every point of the closed coordinate interval between `a` and `b`, both
endpoints included, and `g` is integrable there, then the generated average of `g` over
`[a, b]` equals the generated gradient (a coordinate difference quotient) of `f` between `a`
and `b`. `reconstruct` solves the Basic Problem (recover `f b`
from `f a` and the derivative). `const_derivative_iff` shows that the functions with constant
generated derivative `beta m` everywhere are exactly the generated lines
`uniform alpha beta m c` for real `c`. For distinct endpoints, `average_uniform` gives the
average of a generated line as its value at the point whose coordinate is the mean of the two
endpoint coordinates. `discrete_basic` is the finite analogue: on `n` steps of equal signed
coordinate length the mean of the decoded step slopes, encoded by `beta`, is the gradient over
all `n` steps. That Lean equality is total: it also covers `n = 0` and a zero step, where both
sides are `beta 0` by Lean's convention for division.

The idea of the argument is conjugation. After decoding, the integral, average, derivative and
fundamental-theorem statements are the classical ones for `coord alpha beta f` on an interval of
the real line, and Mathlib's interval-integral theorems are used directly. The only generated
work is bookkeeping: the encodings cancel (`Equiv.symm_apply_apply`), and a quotient by the
coordinate length is undone when the two endpoints differ. The gradient is a coordinate
difference quotient, and the discrete theorem uses telescoping finite sums.

## How the route compares with the literature

Statement and route. The classical theorems behind this file are the two parts of the
fundamental theorem of calculus. [WikiFTC2026] (sections "First part", "Corollary" and "Second
part") says, for a continuous integrand, that its accumulated integral is differentiable on the
open interval with derivative equal to the integrand (first part); that a continuous function
with an antiderivative has integral equal to the difference of the antiderivative at the two
ends (corollary); and, for an integrable derivative of a function continuous on the closed
interval and differentiable inside, the same integral formula (second part). The Basic Theorem
is the second part divided by the interval length: the average of `g` is the integral over the
length, and the integral is the difference `f b - f a`. The page does not state that average
form itself. [Jerison2010] divides the integral-of-the-derivative identity (which it calls the
first fundamental theorem) by the interval length and calls the result the average value of the
derivative, with no hypotheses stated. Our proof is the same two-line reduction: `secondFTC`
rewrites the numerator of a quotient that is already defined (Lean's total division), so a
zero length needs no separate case. So the route is the classical one transported through
`coord`. The cited Wikipedia formulation assumes a Riemann-integrable derivative on an ordered
interval. The Lean result uses interval integrability in coordinates, allows either
orientation, and asks for a two-sided derivative at the endpoints as well as inside, which is
stronger than continuity at the endpoints plus a derivative inside. `firstFTC_interior` is the
open-interval statement, while `firstFTC_local` also covers an endpoint under extra local
hypotheses.

[GrossmanKatz1972], Sections 6.4-6.7, pp. 41-44, states the uniform-function average,
both Basic Theorems, the Basic Problem and the two fundamental theorems. The discrete
theorem on p. 42 averages the successive gradients on a generated partition with n
nodes. Lean proves the result by telescoping, counts n steps with n+1 nodes, and uses
total division for degenerate cases. The book takes a continuous generated derivative
in the Basic Theorem. Sections 6.6 and 6.8, pp. 43-45, relate the definition by extent
times average to the coordinate integral that Lean uses directly. The preface, p. vi,
explains the omission of proofs.

## References

* [GrossmanKatz1972] M. Grossman and R. Katz, "Non-Newtonian Calculus", Lee Press, 1972
  (fourth printing, 1978), ISBN 0912938013.
* [Jerison2010] D. Jerison and H. Burgiel, "The Fundamental Theorem and the Mean Value Theorem",
  MIT OpenCourseWare 18.01SC Single Variable Calculus, Fall 2010, session 50b (lecture note, no
  identifier; read in full).
* [WikiFTC2026] Wikipedia, "Fundamental theorem of calculus", sections First part, Corollary and
  Second part (opened 2026-12).
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace GK
variable {A B : Type*} {α : Scale A} {β : Scale B}
  {f g : A → B} {a b c : A}

/-- `f` is integrable between `a` and `b`: decode the output of `f` at each real input
coordinate; the resulting real function must be Lebesgue integrable on the interval between the
coordinates of `a` and `b`. The condition is the same in either order of the endpoints. -/
def IntegrableOnScale (α : Scale A) (β : Scale B) (f : A → B) (a b : A) : Prop :=
  IntervalIntegrable (coord α β f) volume (α.symm a) (α.symm b)

/-- A function continuous between `a` and `b` is integrable there: a continuous real function on
a closed interval is interval integrable. -/
theorem ContOn.integrable (h : ContOn α β f a b) : IntegrableOnScale α β f a b :=
  ContinuousOn.intervalIntegrable h

/-- The interval extent, expressed in the output arithmetic. -/
def extent (α : Scale A) (β : Scale B) (a b : A) : B := β (α.symm b - α.symm a)

/-- The extent is the generated difference `b - a` in the realm of `A`, carried to `B` with the
same coordinate. -/
theorem extent_eq (α : Scale A) (β : Scale B) (a b : A) :
    extent α β a b = convert α β (sub α b a) := by simp [extent, convert, sub]

/-- The gradient is the generated quotient of the change of `f` by the extent of the interval. -/
theorem gradient_eq (α : Scale A) (β : Scale B) (f : A → B) (a b : A) :
    gradient α β f a b = div β (sub β (f b) (f a)) (extent α β a b) := by
  simp [div, sub, extent, gradient]

/-- The integral over an interval with equal endpoints is the zero `beta 0` of `B`. -/
@[simp] theorem integral_same (α : Scale A) (β : Scale B) (f : A → B) (a : A) :
    integral α β f a a = β 0 := by simp [integral]

/-- Reversing the bounds negates the integral: the integral from `b` to `a` is the generated
difference `0 - (integral from a to b)`. -/
theorem integral_symm (α : Scale A) (β : Scale B) (f : A → B) (a b : A) :
    integral α β f b a = sub β (β 0) (integral α β f a b) := by
  -- decode both sides; `beta 0` decodes to the real number 0, so the right side is the negative
  -- of the real integral, which is the real rule for swapped bounds
  simp only [integral, sub, Equiv.symm_apply_apply, zero_sub]
  rw [intervalIntegral.integral_symm]

/-- The average does not depend on the orientation: swapping the bounds changes the sign of both
the integral and the length, and the two signs cancel in the quotient. -/
theorem average_symm (α : Scale A) (β : Scale B) (f : A → B) (a b : A) :
    average α β f a b = average α β f b a := by
  -- the integral over reversed bounds is the negative of the original (`integral_symm`), and
  -- a - b = -(b - a); then (-u) / (-v) = u / v
  unfold average
  rw [intervalIntegral.integral_symm, ← neg_sub (α.symm a), neg_div_neg_eq]

/-- The integral is the extent times the average, with the product taken in `B`. If `a = b` both
sides are zero. Otherwise the coordinate length is nonzero and cancels: `L * (I / L) = I`. -/
theorem integral_eq_extent_mul_average (α : Scale A) (β : Scale B) (f : A → B) (a b : A) :
    integral α β f a b = mul β (extent α β a b) (average α β f a b) := by
  by_cases he : a = b
  · subst b; simp [extent, mul]
  have hn := sub_ne_zero.mpr (α.symm.injective.ne (Ne.symm he))
  simp [integral, mul, extent, average, mul_div_cancel₀ _ hn]

/-- The integral of a constant `k` is the extent times `k`. With decoded endpoints `a0`, `b0` and
decoded constant `c`, the real integral is `c * (b0 - a0)`. -/
theorem integral_const (α : Scale A) (β : Scale B) (k : B) (a b : A) :
    integral α β (fun _ => k) a b = mul β (extent α β a b) k := by
  simp [integral, coord, intervalIntegral.integral_const, smul_eq_mul, mul, extent]

/-- The average of a constant `k` over an interval with distinct endpoints is `k`: the integral
is `k` times the length, which cancels against the length. -/
theorem average_const (α : Scale A) (β : Scale B) (k : B) (hne : a ≠ b) :
    average α β (fun _ => k) a b = k := by
  -- the coordinate length is nonzero because the endpoints differ, so it can be cancelled
  have hn := sub_ne_zero.mpr (α.symm.injective.ne hne.symm)
  simp [average, coord, intervalIntegral.integral_const, smul_eq_mul, mul_div_cancel_left₀ _ hn]

/-- The integral of a generated sum is the generated sum of the integrals, for functions
integrable between `a` and `b`. After decoding it is additivity of the real integral. -/
theorem integral_add (hf : IntegrableOnScale α β f a b) (hg : IntegrableOnScale α β g a b) :
    integral α β (fun x => add β (f x) (g x)) a b =
      add β (integral α β f a b) (integral α β g a b) := by
  simpa [integral, add, coord] using congrArg β (intervalIntegral.integral_add hf hg)

/-- The average of a generated sum is the generated sum of the averages, for functions integrable
between `a` and `b`: additivity of the integral, then division by the common length. -/
theorem average_add (hf : IntegrableOnScale α β f a b) (hg : IntegrableOnScale α β g a b) :
    average α β (fun x => add β (f x) (g x)) a b =
      add β (average α β f a b) (average α β g a b) := by
  have h := intervalIntegral.integral_add hf hg
  simpa [average, add, coord, add_div] using
    congrArg (fun y => β (y / (α.symm b - α.symm a))) h

/-- A constant factor (multiplication in `B`) comes out of the integral. -/
theorem integral_const_mul (α : Scale A) (β : Scale B) (k : B) (f : A → B) (a b : A) :
    integral α β (fun x => mul β k (f x)) a b = mul β k (integral α β f a b) := by
  simp [integral, coord, mul, intervalIntegral.integral_const_mul]

/-- A constant factor (multiplication in `B`) comes out of the average. -/
theorem average_const_mul (α : Scale A) (β : Scale B) (k : B) (f : A → B) (a b : A) :
    average α β (fun x => mul β k (f x)) a b = mul β k (average α β f a b) := by
  simp [average, coord, mul, intervalIntegral.integral_const_mul, mul_div_assoc]

/-- If `f` is integrable on both spans, adding the oriented integrals from `a` to `b` and from
`b` to `c` gives the integral from `a` to `c`. Any part traversed in both directions cancels, so
`b` need not lie between `a` and `c`. -/
theorem integral_adjacent (h₁ : IntegrableOnScale α β f a b) (h₂ : IntegrableOnScale α β f b c) :
    add β (integral α β f a b) (integral α β f b c) = integral α β f a c := by
  simp only [add, integral, Equiv.symm_apply_apply]
  exact congrArg β (intervalIntegral.integral_add_adjacent_intervals h₁ h₂)

/-- Monotonicity of the integral. If `a < b` in the order of `alpha`, both functions are
integrable, and the decoded values satisfy `f <= g` at every coordinate of the closed interval,
then the decoded integral of `f` is at most that of `g`. It is the real monotonicity of the
integral on `[alpha.symm a, alpha.symm b]` (`intervalIntegral.integral_mono_on`). -/
theorem integral_mono (hab : lt α a b) (hf : IntegrableOnScale α β f a b)
    (hg : IntegrableOnScale α β g a b)
    (h : ∀ t ∈ Icc (α.symm a) (α.symm b), β.symm (f (α t)) ≤ β.symm (g (α t))) :
    β.symm (integral α β f a b) ≤ β.symm (integral α β g a b) := by
  simp only [integral, Equiv.symm_apply_apply]
  exact intervalIntegral.integral_mono_on (le_of_lt hab) hf hg h

/-- Monotonicity of the average, under the hypotheses of `integral_mono`. The average is the
integral divided by the coordinate length, which is positive because `a < b`, so the inequality
is preserved. -/
theorem average_mono (hab : lt α a b) (hf : IntegrableOnScale α β f a b)
    (hg : IntegrableOnScale α β g a b)
    (h : ∀ t ∈ Icc (α.symm a) (α.symm b), β.symm (f (α t)) ≤ β.symm (g (α t))) :
    β.symm (average α β f a b) ≤ β.symm (average α β g a b) := by
  -- the integral inequality, divided by the nonnegative length b - a
  simp only [average, Equiv.symm_apply_apply]
  exact div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on (le_of_lt hab) hf hg h)
    (sub_nonneg.mpr (le_of_lt hab))

/-- The coordinate function of the generated integral from `a` is the real integral function
`x |-> integral of coord f from alpha.symm a to x`. It is what the first fundamental theorem
differentiates. -/
theorem coord_integral (α : Scale A) (β : Scale B) (f : A → B) (a : A) :
    coord α β (integral α β f a) = fun x => ∫ t in α.symm a..x, coord α β f t := by
  funext x; simp [coord, integral]

/-- FTC I with local hypotheses. Fix the lower limit `a` and vary the upper limit. At `b`, the
integral function has generated derivative `f b` if `f` is integrable between `a` and `b`, its
coordinate function satisfies Mathlib's local measurability condition
`StronglyMeasurableAtFilter` for Lebesgue measure near the coordinate of `b`, and `f` is
continuous at `b`. Continuity throughout a coordinate neighbourhood of `b` supplies the
measurability condition. The difference quotient of the integral function is an average of the
integrand over the short interval from `b` to the varied endpoint, so continuity makes it tend to
the value at `b`. The target `b` may lie on either side of `a`, or equal it. This is Mathlib's
`intervalIntegral.integral_hasDerivAt_right` for the coordinate function. -/
theorem firstFTC_local (hi : IntegrableOnScale α β f a b)
    (hm : StronglyMeasurableAtFilter (coord α β f) (𝓝 (α.symm b)) volume)
    (hc : ContAt α β f b) : HasD α β (integral α β f a) (f b) b := by
  -- unfold `HasD`: the coordinate function of the integral is the real integral function
  rw [HasD, coord_integral]
  -- the real first fundamental theorem gives the derivative `coord f (alpha.symm b)`, which is
  -- the decoded value of `f b`
  simpa only [coord_symm] using intervalIntegral.integral_hasDerivAt_right hi hm hc

/-- FTC I for a globally continuous coordinate function: for every `a` and `b`, the generated
integral from `a` is differentiable at `b` with derivative `f b`. The three local hypotheses of
`firstFTC_local` all follow from continuity. -/
theorem firstFTC (h : Continuous (coord α β f)) (a b : A) :
    HasD α β (integral α β f a) (f b) b :=
  firstFTC_local (h.intervalIntegrable _ _) (h.stronglyMeasurableAtFilter _ _) h.continuousAt

/-- FTC I at an interior point. If `f` is continuous on `[a, b]` and `a < c < b` in the order
of `alpha`, the integral from `a` has derivative `f c` at `c`. Only the increasing orientation
is stated. The integrand is continuous in a neighbourhood of `c` because `c` is inside. -/
theorem firstFTC_interior (h : ContOn α β f a b) (hac : lt α a c) (hcb : lt α c b) :
    HasD α β (integral α β f a) (f c) c := by
  -- read the order as inequalities of coordinates; on an increasing interval `uIcc` is `Icc`
  unfold lt at hac hcb
  rw [ContOn, uIcc_of_le (hac.trans hcb).le] at h
  apply firstFTC_local
  -- integrability on [a, c], from continuity on the smaller closed interval
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hac.le]
    exact h.mono (Icc_subset_Icc_right hcb.le)
  -- measurability near c: the open interval (a, b) is a neighbourhood of c on which the
  -- function is continuous
  · exact (h.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ ⟨hac, hcb⟩
  -- continuity at c: the closed interval contains a neighbourhood of c, since c is strictly inside
  · exact h.continuousAt (Icc_mem_nhds hac hcb)

/-- Interval-wide derivative data in the original realm: at every coordinate between those of
`a` and `b`, the endpoints included, `f` has generated derivative `g` there. -/
def HasDOn (α : Scale A) (β : Scale B) (f g : A → B) (a b : A) : Prop :=
  ∀ t ∈ uIcc (α.symm a) (α.symm b), HasD α β f (g (α t)) (α t)

/-- FTC II. If `f` has generated derivative `g` at every point between `a` and `b`, endpoints
included, and `g` is integrable there, then the integral of `g` from `a` to `b` is the generated
difference `f b - f a`. Hypotheses are stronger at the endpoints than in the usual real
statement ([WikiFTC2026], second part), which assumes an integrable derivative in the
Riemann sense and requires only continuity of `f` at the endpoints. -/
theorem secondFTC (h : HasDOn α β f g a b) (hi : IntegrableOnScale α β g a b) :
    integral α β g a b = sub β (f b) (f a) := by
  -- the hypothesis, read in coordinates: the real function coord f has derivative coord g t at
  -- every real t between the two coordinates
  have h' : ∀ t ∈ uIcc (α.symm a) (α.symm b), HasDerivAt (coord α β f) (coord α β g t) t := by
    intro t ht
    simpa only [HasD, Equiv.symm_apply_apply] using h t ht
  -- the real second fundamental theorem gives the real integral as the difference of values;
  -- encode both sides back into B
  simpa only [integral, sub, coord_symm] using
    congrArg β (intervalIntegral.integral_eq_sub_of_hasDerivAt h' hi)

/-- The Basic Theorem. The natural average of the derivative is the gradient. Hypotheses: `f` has
derivative `g` at every point of the closed coordinate interval between `a` and `b`, endpoints
included (`HasDOn`), and `g` is integrable there. Decode
the integral of `g` and the change in `f`; by `secondFTC` these two real numerators agree. The
average and the gradient divide them by the same signed coordinate length and encode with
`beta`. If `a = b`, Lean's total division gives `beta 0` on both sides. -/
theorem basic (h : HasDOn α β f g a b) (hi : IntegrableOnScale α β g a b) :
    average α β g a b = gradient α β f a b := by
  -- injectivity of beta turns `secondFTC` into the real equality between the coordinate integral
  -- and `beta.symm (f b) - beta.symm (f a)`
  have eq := β.injective (show β _ = β _ from secondFTC h hi)
  -- the average and the gradient have the same denominator; replace the numerator
  unfold average gradient
  rw [eq]

/-- The Basic Theorem for the generated derivative function `D`. If `f` is differentiable at
every point of the closed coordinate interval between `a` and `b`, endpoints included, and
`D f` is continuous there, the average of `D f` over `[a, b]` is the gradient of `f`. Continuity
makes `D f` integrable (`ContOn.integrable`). -/
theorem basic_D (h : ∀ t ∈ uIcc (α.symm a) (α.symm b), DiffAt α β f (α t))
    (hc : ContOn α β (D α β f) a b) :
    average α β (D α β f) a b = gradient α β f a b :=
  basic (fun t ht => (h t ht).hasD) hc.integrable

/-- The Basic Problem, with the initial value given at a. Under the hypotheses of `secondFTC`,
`f b` is the generated sum of `f a` and the integral of the derivative. It is `secondFTC` with
the difference moved to the other side. -/
theorem reconstruct (h : HasDOn α β f g a b) (hi : IntegrableOnScale α β g a b) :
    f b = add β (f a) (integral α β g a b) := by
  rw [secondFTC h hi]
  simp [add, sub]

/-- A function has the constant generated derivative `beta m` at every point exactly when it is
a generated line `uniform alpha beta m c` for some real `c`. Forward: reconstruct `f x` from
`f (alpha 0)` and the constant derivative; the integral of a constant is the extent times the
constant. With `x0 = alpha.symm x`, the decoded value `beta.symm (f x)` is `c + m * x0`, where
`c` is the decoded value at `alpha 0`. Backward: a generated line has derivative `beta m`
everywhere (`uniform_hasD`). -/
theorem const_derivative_iff (α : Scale A) (β : Scale B) (f : A → B) (m : ℝ) :
    (∀ a, HasD α β f (β m) a) ↔ ∃ c : ℝ, f = uniform α β m c := by
  constructor
  · intro h
    -- take c to be the decoded value of f at the coordinate 0
    refine ⟨β.symm (f (α 0)), ?_⟩
    funext x
    -- a constant function is continuous, hence integrable, between the coordinate 0 and x
    have hi : ContOn α β (fun _ => β m) (α 0) x := continuousOn_const
    have he := reconstruct (f := f) (fun t _ => h (α t)) hi.integrable
    rw [integral_const] at he
    -- decoded, with x0 = alpha.symm x, this reads beta.symm (f x) = c + m * x0, a line with slope
    -- m and intercept c
    simpa [uniform, lift, mul, extent, add, mul_comm, add_comm] using he
  · rintro ⟨c, rfl⟩ x
    exact uniform_hasD _ _ _ _ _

/-- For `a != b`, the average of the generated line `uniform alpha beta m c` over `[a, b]` is its
value at the input whose coordinate is the midpoint `(alpha.symm a + alpha.symm b) / 2`. Write
`a0 = alpha.symm a` and `b0 = alpha.symm b`. The integral of the coordinate line is
`m (b0^2 - a0^2) / 2 + c (b0 - a0)`; dividing by `b0 - a0` leaves `m (a0 + b0) / 2 + c`. The
midpoint is encoded with `alpha` to give the input of the generated line. -/
theorem average_uniform (α : Scale A) (β : Scale B) (m c : ℝ) (hne : a ≠ b) :
    average α β (uniform α β m c) a b = uniform α β m c (α ((α.symm a + α.symm b) / 2)) := by
  -- the coordinate length is nonzero, since the endpoints differ
  have hn := sub_ne_zero.mpr (α.symm.injective.ne hne.symm)
  -- both pieces of the integrand are continuous, hence integrable
  have h1 : IntervalIntegrable (fun t => m * t) volume (α.symm a) (α.symm b) :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun _ : ℝ => c) volume (α.symm a) (α.symm b) :=
    continuous_const.intervalIntegrable _ _
  -- integrate term by term, with a0, b0 the decoded endpoints: the integral of t is
  -- (b0^2 - a0^2) / 2 and of a constant c is (b0 - a0) c
  rw [average, coord_uniform, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp only [uniform, lift, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, smul_eq_mul]
  -- clear the division by the length; the rest is the polynomial identity
  -- m (b0^2 - a0^2) / 2 + (b0 - a0) c = (m (a0 + b0) / 2 + c) (b0 - a0), which `ring` checks
  apply (div_eq_iff hn).mpr
  ring

/-- Discrete Basic Theorem on n equal steps of signed coordinate length k. The nodes `p 0, ...,
p n` of `A` advance by the same coordinate step `k` (`hp`). For `n > 0` and `k != 0`, the mean of
the decoded step slopes, encoded with `beta`, is the gradient over the whole span from `p 0` to
`p n`. The Lean equality is total: it also covers `n = 0` and `k = 0`, where both sides are
`beta 0` by total division. The proof is a telescoping sum: the intermediate decoded outputs
cancel, so the numerators add up to `beta.symm (f (p n)) - beta.symm (f (p 0))`. The step
quotients share the denominator `k`, and averaging over `n` steps gives the whole-span
denominator `n k`. No limit is taken. -/
theorem discrete_basic (α : Scale A) (β : Scale B) (f : A → B) (p : ℕ → A)
    (n : ℕ) {k : ℝ} (hp : ∀ i < n, α.symm (p (i+1)) - α.symm (p i) = k) :
    β ((∑ i ∈ Finset.range n, β.symm (gradient α β f (p i) (p (i+1)))) / n) =
      gradient α β f (p 0) (p n) := by
  -- the total coordinate length is n k: the steps telescope, and each step is k
  have ht : α.symm (p n) - α.symm (p 0) = (n : ℝ) * k := by
    rw [← Finset.sum_range_sub (fun i => α.symm (p i))]
    rw [Finset.sum_congr rfl (fun i hi => hp i (Finset.mem_range.mp hi))]
    simp
  -- decode both sides: the claim becomes an equality of real numbers
  simp only [gradient, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
  rw [ht]
  -- every step has the same denominator k
  have he : (∑ i ∈ Finset.range n, (β.symm (f (p (i+1))) - β.symm (f (p i))) /
      (α.symm (p (i+1)) - α.symm (p i))) =
      ∑ i ∈ Finset.range n, (β.symm (f (p (i+1))) - β.symm (f (p i))) / k :=
    Finset.sum_congr rfl (fun i hi => by rw [hp i (Finset.mem_range.mp hi)])
  -- let S be the decoded final output minus the decoded initial output; the intermediate decoded
  -- outputs cancel in the sum. The mean is (S / k) / n = S / (n k), the same numerator and
  -- denominator as the whole-span gradient; total division makes this valid even for zeros
  rw [he, ← Finset.sum_div, Finset.sum_range_sub (fun i => β.symm (f (p i))), div_div, mul_comm k]
end GK
