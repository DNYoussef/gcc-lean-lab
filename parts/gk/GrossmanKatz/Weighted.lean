import GrossmanKatz.Base

/-!
# Weighted differential and integral calculus

Jane Grossman, Michael Grossman and Robert Katz, *The First Systems of
Weighted Differential and Integral Calculus*, §§2.1–3.13.
Page numbers below refer to the printing marked July 1980.

A density `u` is positive and continuous on the real line. The weighted
derivative measures change per unit of integrated density. Its limit
characterization is `GK.Weight.hasD_iff_tendsto_gradient`. For generated
arithmetics `u` always denotes the **decoded** weight (see
`GK.Weighted.density`). Only the reparametrization theorems require the
primitive to be onto. All integrals are oriented.

## What this file proves

Fix a weight `u`: a continuous, strictly positive function on the real line. Let
`U(x) = int_0^x u(t) dt` be its cumulative mass (Lean name `primitive`), so the mass of `[a, b]`
is `U b - U a`. The weighted derivative of `f` at `a` is `f'(a) / u(a)`: the rate of change of `f`
per unit of mass instead of per unit of length. The weighted integral of `f` is `int u f`, and the
weighted average is that integral divided by the mass. Main results:
* `hasD_iff_tendsto_gradient`: the weighted derivative is the limit of the gradient (change of `f`
  divided by change of mass) as the second endpoint tends to `a`.
* `meanValue` and `average_meanValue`: two mean value theorems.
* `firstFTC_interior`, `firstFTC`, `secondFTC`, `reconstruct`, `basic`: the two fundamental
  theorems for the weighted integral, and the Basic Theorem: if `f` has weighted derivative `g` at
  every point of the segment between the endpoints and `g` is continuous there, the weighted
  average of `g` is the gradient of `f`.
* `discrete_basic` and `discrete_basic_equal_mass`: for a finite increasing partition, the average of
  the gradients on the pieces, weighted by their masses (or plainly, when the masses are equal), is
  the gradient over the whole interval. No differentiability is needed.
* `hasD_const_iff`: a function has weighted derivative `m` at every point exactly when it has the
  form `m * U(x) + k` for a constant `k`.
* Under the stated hypotheses the integral and average are linear in the integrand and preserve
  pointwise order on forward intervals. Over adjacent intervals the integrals add, and the averages
  satisfy the corresponding identity after multiplication by their masses.
* When `U` is onto the real line, `hasD_iff_reparam` identifies weighted differentiation with ordinary
  differentiation in the variable `s = U(x)`. For `f` continuous on the closed segment between the
  endpoints, `integral_reparam` gives the corresponding change of variables for the integral.
* The same operators on generated scales (namespace `Weighted`), the weighted geometric calculus
  (section `Geometric`) and the worked example `quadratic_example`.

## The idea of the argument

Everything reduces to the ordinary calculus of one function. Three facts are used again and
again. First, `U' = u` (fundamental theorem of calculus, since `u` is continuous). Second,
`u > 0`, so `U` is strictly increasing and the mass of a nondegenerate interval is never zero;
this is what lets a mass cancel in a quotient. Third, a weighted derivative `d` of `f` at `x`
means `f'(x) = u(x) d`, which lets the derivative proofs use ordinary calculus. For instance the
weighted mean value theorem is Cauchy's mean value theorem for the pair `(f, U)` followed by
cancelling `u(c)`, and the Basic Theorem integrates `f' = u g` by the second fundamental theorem
and divides by the mass. Finite partitions use telescoping sums instead. The `Weighted` namespace
transfers results such as the fundamental theorems and the mean value theorems to generated scales
by the following recipe. Let `alpha` and `beta` be bijections from the real line to the input and
output types. The real function representing `f` sends `t` to `beta.symm (f (alpha t))` (see
`GK.coord`). Apply the real theorem to that function, then use `alpha` to encode input points and
`beta` to encode output values.

## How the route compares with the literature

The weighted difference quotient uses the oriented mass `U b - U a` in place of `b - a`. At a
differentiability point the weighted derivative divides the ordinary derivative by `u(x)`, and the
weighted integral integrates `u(x) * f(x)`. Cauchy's mean value theorem, applied to `f` and `U`,
is the standard way to compare the change of `f` with the change of a second function
[WikiMVT2026]. [Ghatasheh2023] studies a related derivative with respect to a strictly increasing
function `alpha`, for regulated functions, using increments on both sides of the point; here both
increments start at the point where the derivative is taken. For `f` continuous on the segment,
the weighted integral `int u f` agrees with the Riemann-Stieltjes integral of `f` against `U`,
because for a continuously differentiable integrator that integral equals `int f U'`
[WikiRiemannStieltjes2026] (we used only that identity, not a proof of it).

* `meanValue`: an application of Cauchy's theorem [WikiMVT2026] to `(f, U)`, then division by
  `u(c) > 0`. [GrossmanGrossmanKatz1980], pp. 20-21, states the weighted theorem and points
  out the Cauchy argument for its quotient form.
* `average_meanValue`: for continuous `f` and a continuous nonnegative weight, ProofWiki proves
  `int u f = f(c) * int u` for some `c` in the closed interval [ProofWikiWMVT2026]. Its proof treats
  zero mass separately and otherwise uses extrema and the intermediate value theorem. Here the proof
  applies Cauchy's theorem to the running weighted integral and `U`, giving an interior point.
* `firstFTC`, `firstFTC_interior`, `secondFTC` apply the classical fundamental theorems to the
  products with `u` [WikiFTC2026]. In `basic`, dividing the resulting net change by the mass
  parallels the calculation of the average of an ordinary derivative by dividing net change by
  length [Jerison2010]. See also [GrossmanGrossmanKatz1980], pp. 22 and 28, for the weighted
  Basic Theorem and the two weighted fundamental theorems.
* `hasD_const_iff`: the proof applies `secondFTC` to the constant weighted derivative `m` and obtains
  `f(x) - f(0) = m U(x)`. Another way to derive it is to observe that `f - m U` has zero derivative
  everywhere. [GrossmanGrossmanKatz1980], pp. 16 and 20, gives the affine form and states the
  constant derivative characterization.
* `hasD_iff_reparam`: the inverse derivative formula is stated in [WikiInverseFunctionRule2026]. Here
  inverse differentiability comes from Mathlib's local inverse theorem, and the equivalence is then
  proved by the chain rule with `U^(-1)` in one direction and with `U` in the other.
  `integral_reparam` uses Mathlib's definite-integral substitution theorem with `s = U(x)`
  [WikiSubstitution2026].
* `discrete_basic` and `discrete_basic_equal_mass` use telescoping. [GrossmanGrossmanKatz1980],
  section 2.7, p. 21, weights successive gradients by interval mass on an equally spaced grid.
  Lean allows any strictly increasing grid. The note on p. 22 gives the ordinary mean of the
  gradients for equal masses. See pp. 0 and 14 for the two partition conventions. The book
  counts points, while `n` in Lean counts pieces and can even be zero.

## References

* [GrossmanGrossmanKatz1980] J. Grossman, M. Grossman and R. Katz, "The First Systems of Weighted
  Differential and Integral Calculus", Archimedes Foundation, first printing July 1980.
  The scanned copy bears ISBN 0-9771170-1-4.
* [WikiMVT2026] Wikipedia contributors, "Mean value theorem", Wikipedia, 2026 (section on
  Cauchy's mean value theorem).
* [ProofWikiWMVT2026] ProofWiki contributors, "Mean Value Theorem for Integrals/Generalization",
  ProofWiki, 2026 (statement for continuous f and nonnegative continuous g, and its proof).
* [Ghatasheh2023] A. Ghatasheh, "Mean Value Theorems and L'Hospital-Type Rules for Regulated
  Functions", arXiv:2305.17572, 2023 (definition of the symmetric derivative with
  respect to alpha, and the Cauchy-type mean value theorem, Theorem 3.5).
* [WikiRiemannStieltjes2026] Wikipedia contributors, "Riemann-Stieltjes integral", Wikipedia, 2026
  (section Differentiable g).
* [WikiFTC2026] Wikipedia contributors, "Fundamental theorem of calculus", Wikipedia, 2026
  (first and second parts).
* [Jerison2010] D. Jerison and H. Burgiel, "The Fundamental Theorem and the Mean Value Theorem",
  MIT OpenCourseWare 18.01SC, 2010 (average value of a derivative).
* [WikiInverseFunctionRule2026] Wikipedia contributors, "Inverse function rule", Wikipedia, 2026
  (lead and section Derivation).
* [WikiSubstitution2026] Wikipedia contributors, "Integration by substitution", Wikipedia, 2026
  (sections 1.2 and 1.3).
-/

noncomputable section
open MeasureTheory Set Filter Topology
namespace GK
namespace Weight

variable (u : Weight) {a b c x d : ℝ} {f g : ℝ → ℝ}

/-- The cumulative mass `U(x) = int_0^x u`, the new independent coordinate, anchored at zero (`U 0
= 0`). By the fundamental theorem its derivative is `u`, and it is strictly increasing because `u
> 0`. -/
def primitive (x : ℝ) : ℝ := u.mass 0 x

/-- Average rate of change of `f` per unit of mass between `a` and `b`: `(f b - f a) / mass a b`.
Use distinct endpoints, since at `a = b` the mass is zero and Lean returns `0`. -/
def gradient (f : ℝ → ℝ) (a b : ℝ) : ℝ := (f b - f a) / u.mass a b

/-- `HasD f d a` says `f` has weighted derivative `d` at `a`: `f` is differentiable at `a` with
ordinary derivative `u a * d`, i.e. `d = f'(a) / u(a)`. It certifies existence and the value. -/
def HasD (f : ℝ → ℝ) (d a : ℝ) : Prop := HasDerivAt f (u a * d) a

/-- The weighted derivative `f'(a) / u(a)` as a total function. Where `f` is not differentiable
at `a` Lean's `deriv` is `0`, so this is `0` there; use `HasD` when existence matters. -/
def D (f : ℝ → ℝ) (a : ℝ) : ℝ := deriv f a / u a

/-- The functions `x |-> m * U(x) + k`, affine in the cumulative mass: the analogue of straight
lines (section 2.3, p. 16). Their weighted derivative is the constant `m`. -/
def uniform (m k : ℝ) (x : ℝ) : ℝ := m * u.primitive x + k

/-- The mass of a degenerate interval `[a, a]` is zero: an integral over no length. -/
@[simp] theorem mass_self (a : ℝ) : u.mass a a = 0 := intervalIntegral.integral_same

/-- Mass is additive over adjacent intervals, `[a, b]` then `[b, c]`. This is additivity of the
interval integral, valid for any order of `a, b, c` because `u` is continuous, hence integrable on
every bounded interval. -/
theorem mass_add (a b c : ℝ) : u.mass a b + u.mass b c = u.mass a c :=
  intervalIntegral.integral_add_adjacent_intervals
    (u.cont.intervalIntegrable a b) (u.cont.intervalIntegrable b c)

/-- The mass of `[a, b]` is the difference of cumulative masses, `U b - U a`. Proof: additivity
over `[0, a]` and `[a, b]` gives `mass 0 a + mass a b = mass 0 b`. -/
theorem mass_eq (a b : ℝ) : u.mass a b = u.primitive b - u.primitive a :=
  -- Additivity over the adjacent intervals [0, a] and [a, b]; rearranged it reads mass a b = U b
  -- - U a.
  eq_sub_of_add_eq' (u.mass_add 0 a b)

/-- A nondegenerate interval `a < b` has positive mass. Since `u` is continuous and `u a > 0`, `u`
stays above `u a / 2` on a short interval to the right of `a`; the integral there is positive, and
`u` is positive on the rest of `[a, b]`. -/
theorem mass_pos (hab : a < b) : 0 < u.mass a b :=
  intervalIntegral.integral_pos hab u.cont.continuousOn (fun t _ => (u.pos t).le)
    ⟨a, left_mem_Icc.mpr hab.le, u.pos a⟩

/-- The cumulative mass is strictly increasing: `a < b` gives `U b - U a = mass a b > 0`. This is
what makes `U` usable as a change of variable. -/
theorem strictMono_primitive : StrictMono u.primitive := by
  intro a b hab
  -- mass a b = U b - U a is positive, so U a < U b.
  exact sub_pos.mp ((u.mass_eq a b) ▸ u.mass_pos hab)

/-- Distinct points have nonzero mass (`U` is strictly increasing, hence injective). This is the
hypothesis under which a mass may be cancelled in every quotient below. -/
theorem mass_ne (hab : a ≠ b) : u.mass a b ≠ 0 := by
  rw [mass_eq]
  -- U b - U a is nonzero because U is injective and a is not b.
  exact sub_ne_zero.mpr (u.strictMono_primitive.injective.ne hab.symm)

/-- First fundamental theorem of calculus for the weight: `U' = u`. Global continuity of `u` gives
integrability from `0` to `x`, measurability near `x` and continuity at `x`, which is what the
theorem needs. -/
theorem hasDerivAt_primitive (x : ℝ) : HasDerivAt u.primitive (u x) x :=
  intervalIntegral.integral_hasDerivAt_right (u.cont.intervalIntegrable 0 x)
    (u.cont.stronglyMeasurableAtFilter _ _) u.cont.continuousAt

/-- The cumulative mass is continuous, because it is differentiable everywhere
(`hasDerivAt_primitive`). -/
theorem continuous_primitive : Continuous u.primitive :=
  continuous_iff_continuousAt.mpr fun x => (u.hasDerivAt_primitive x).continuousAt

/-- An ordinary derivative `d` at `a` is a weighted derivative `d / u a` there. The definition
asks for ordinary derivative `u a * (d / u a)`, which equals `d` since `u a > 0`. -/
theorem hasD_of_hasDerivAt (h : HasDerivAt f d a) : u.HasD f (d / u a) a := by
  unfold HasD
  -- u a * (d / u a) = d because u a is nonzero, so the hypothesis already says what HasD asks.
  rwa [mul_div_cancel₀ _ (u.pos a).ne']

/-- Where `f` is differentiable the total weighted derivative `D f a` is a valid weighted
derivative (existence certificate). -/
theorem hasD_D (h : DifferentiableAt ℝ f a) : u.HasD f (u.D f a) a :=
  u.hasD_of_hasDerivAt h.hasDerivAt

/-- A weighted derivative is unique and equals the total `D`: if `f'(a) = u a * d` then `D f a =
f'(a) / u a = d`. -/
theorem HasD.value {u : Weight} (h : u.HasD f d a) : u.D f a = d := by
  unfold HasD at h
  -- D f a = f'(a) / u a, and f'(a) = u a * d by hypothesis; cancel the nonzero u a.
  rw [D, h.deriv, mul_div_cancel_left₀ _ (u.pos a).ne']

/-- A weighted derivative exists at `a` exactly when `f` is ordinarily differentiable at `a`.
Since `u a > 0`, weighting never creates or destroys differentiability. -/
theorem exists_hasD_iff : (∃ d, u.HasD f d a) ↔ DifferentiableAt ℝ f a := by
  constructor
  · rintro ⟨d, h⟩
    exact HasDerivAt.differentiableAt h
  · intro h
    exact ⟨_, u.hasD_D h⟩

/-- Section 2.6, p. 19. The weighted derivative of `f` at `a` is `d` exactly when
the gradient `(f y - f a) / mass a y` tends to `d` as `y -> a`, `y != a`. So the definition by a
limit of relative increments (change of `f` per unit of mass) agrees in both directions with
differentiation followed by division by the weight. Proof idea: the gradient is the ordinary slope
of `f` divided by the ordinary slope of `U`, and the slope of `U` tends to `u a > 0`. -/
theorem hasD_iff_tendsto_gradient :
    u.HasD f d a ↔ Tendsto (u.gradient f a) (𝓝[≠] a) (𝓝 d) := by
  -- Since U' = u, the slope of U from a to y tends to u a as y -> a (y != a). Both directions use
  -- this.
  have hw := hasDerivAt_iff_tendsto_slope.mp (u.hasDerivAt_primitive a)
  -- Restate HasD (f' a = u a * d) as: the slope of f tends to u a * d.
  rw [HasD, hasDerivAt_iff_tendsto_slope]
  constructor
  -- (=>) Divide the two slope limits: slope f / slope U tends to (u a * d) / u a; the limit u a
  -- of the denominator is nonzero, as the quotient rule for limits requires.
  · intro hf
    have ht := hf.div hw (u.pos a).ne'
    rw [mul_div_cancel_left₀ _ (u.pos a).ne'] at ht
    -- It remains to see the quotient of slopes equals the gradient for y near a. Each slope is a
    -- difference over (y - a), the common factor (y - a) cancels, and the mass is U y - U a
    -- (mass_eq).
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ a := mem_compl_singleton_iff.mp hy
    rw [Pi.div_apply, slope_def_field, slope_def_field, gradient, mass_eq]
    exact div_div_div_cancel_right₀ (sub_ne_zero.mpr hy') _ _
  -- (<=) Multiply the limits: slope U times gradient tends to u a * d. This product is the slope
  -- of f, because the mass U y - U a cancels (it is nonzero for y != a by mass_ne).
  · intro h
    apply (hw.mul h).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ a := mem_compl_singleton_iff.mp hy
    rw [slope_def_field, slope_def_field, gradient, ← mass_eq]
    have hne := u.mass_ne hy'.symm
    rw [div_mul_div_comm, mul_comm (y - a), mul_div_mul_left _ _ hne]

/-- An affine function of the cumulative mass has constant weighted derivative `m`: the ordinary
derivative of `m * U + k` is `m * u`, by `U' = u` and the constant multiple and constant summand
rules. -/
theorem hasD_uniform (m k x : ℝ) : u.HasD (u.uniform m k) m x := by
  unfold HasD
  rw [mul_comm]
  exact ((u.hasDerivAt_primitive x).const_mul m).add_const k

/-- The gradient of `m * U + k` between distinct points is exactly `m`: the change of `f` is `m *
(U b - U a)`, which is `m` times the mass. Hence uniform functions have equal change per equal
mass, like straight lines. -/
theorem gradient_uniform (m k : ℝ) (hab : a ≠ b) :
    u.gradient (u.uniform m k) a b = m := by
  -- Clear the nonzero mass from the quotient, then write mass as U b - U a and expand both
  -- uniform values.
  rw [gradient, div_eq_iff (u.mass_ne hab), mass_eq, uniform, uniform]
  -- The goal is m * U b + k - (m * U a + k) = m * (U b - U a), a ring identity.
  ring

/-- The function `exp(U(t))` has weighted derivative `exp(U(x))` at `x`: the weighted analogue of
`exp' = exp`. The chain rule gives ordinary derivative `exp(U x) * u x`, which is `u x` times the
stated value. -/
theorem hasD_exp_primitive (x : ℝ) :
    u.HasD (fun t => Real.exp (u.primitive t)) (Real.exp (u.primitive x)) x := by
  rw [HasD, mul_comm]
  exact (u.hasDerivAt_primitive x).exp

/-- If the weight is differentiable at `a`, its own weighted derivative is the logarithmic
derivative: `D u a = u'(a) / u(a) = (log u)'(a)`, by the chain rule for `log` (`u a > 0`). -/
theorem D_weight_eq_log_deriv (h : DifferentiableAt ℝ u.w a) :
    u.D u.w a = deriv (fun x => Real.log (u x)) a :=
  (h.hasDerivAt.log (u.pos a).ne').deriv.symm

/-- Generalized mean value theorem, with differentiability needed only inside. If `a < b`, `f` is
continuous on `[a, b]` and has weighted derivative `g t` at each interior point `t`, then some
interior `c` has `g c = gradient f a b`: at one point the rate per unit of mass equals the average
rate over the whole interval. Proof: Cauchy's mean value theorem for the pair `(f, U)`, then
division by `u c > 0`. -/
theorem meanValue (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, u.HasD f (g t) t) :
    ∃ c ∈ Ioo a b, g c = u.gradient f a b := by
  -- Cauchy's mean value theorem (Mathlib `exists_ratio_hasDerivAt_eq_ratio_slope`) for f and U,
  -- whose ordinary derivatives are u t * g t and u t: some interior c has (U b - U a) * (u c * g
  -- c) = (f b - f a) * u c.
  obtain ⟨c, hc, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f
    (fun t => u t * g t) hab hf hd u.primitive u.w u.continuous_primitive.continuousOn
    (fun t _ => u.hasDerivAt_primitive t)
  -- Name U b - U a as the mass.
  rw [← mass_eq] at he
  refine ⟨c, hc, ?_⟩
  -- Clear the positive mass to get g c * mass = f b - f a. Since u c is nonzero, it suffices to
  -- prove the equality after multiplying both sides by u c; the result is Cauchy's identity after
  -- regrouping the factors, closed by ring.
  rw [gradient, eq_div_iff (u.mass_pos hab).ne']
  apply mul_right_cancel₀ (u.pos c).ne'
  rw [← he]
  ring

/-- The weighted integral is mass times weighted average. This is the definition of the average
rearranged; for `a = b` both sides are `0`, and otherwise the nonzero mass cancels. -/
theorem integral_eq_mass_mul_average (f : ℝ → ℝ) (a b : ℝ) :
    u.integral f a b = u.mass a b * u.average f a b := by
  -- Split on degenerate and nondegenerate interval, because only the second has nonzero mass.
  by_cases hab : a = b
  · subst b
    simp [integral]
  · exact (mul_div_cancel₀ _ (u.mass_ne hab)).symm

/-- First Fundamental Theorem, local form on the open interval. If `f` is continuous on `[a, b]`
and `x` is strictly inside, the weighted integral `t |-> int_a^t u f` has weighted derivative
`f x` at `x`. Reason: its ordinary derivative is `u x * f x` (the classical first fundamental
theorem for the continuous integrand `u f`), which is `u x` times `f x`. -/
theorem firstFTC_interior (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    u.HasD (u.integral f a) (f x) x := by
  -- The integrand u f is continuous on [a, b], being a product of continuous functions.
  have hc : ContinuousOn (fun t => u t * f t) (Icc a b) := u.cont.continuousOn.mul hf
  -- Since a < x < b, the closed segment from a to x lies inside [a, b], where u f is continuous
  -- and hence integrable.
  have hs : uIcc a x ⊆ Icc a b := by
    rw [uIcc_of_le hx.1.le]
    exact Icc_subset_Icc_right hx.2.le
  -- The open interval (a, b) contains a neighbourhood of x; continuity there gives measurability
  -- near x and continuity at x. With integrability from a to x, the first fundamental theorem
  -- gives the ordinary derivative u x * f x.
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.mono hs).intervalIntegrable
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hc.continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- First Fundamental Theorem for a globally continuous integrand, any basepoint `a`: the weighted
integral `t |-> int_a^t u f` has weighted derivative `f x` at every `x`. -/
theorem firstFTC (hf : Continuous f) (a x : ℝ) :
    u.HasD (u.integral f a) (f x) x := by
  have h := u.cont.mul hf
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable a x)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

/-- Second Fundamental Theorem. Here `g` supplies the weighted derivative
and its continuity only on the segment between the two endpoints. Conclusion: the weighted
integral of `g` is the net change `f b - f a`. Proof: `f' = u g` is continuous on the segment, so
the classical second fundamental theorem applies to `f`. -/
theorem secondFTC (hd : ∀ t ∈ uIcc a b, u.HasD f (g t) t)
    (hg : ContinuousOn g (uIcc a b)) : u.integral g a b = f b - f a :=
  -- Classical second fundamental theorem for f: the integral of the ordinary derivative u g
  -- (continuous, so integrable) is f b - f a.
  intervalIntegral.integral_eq_sub_of_hasDerivAt hd (u.cont.continuousOn.mul hg).intervalIntegrable

/-- Basic Theorem. If `f` has weighted derivative `g` on the segment between `a` and `b` and `g`
is continuous there, the weighted average of `g` equals the gradient of `f`: the average rate per
unit mass is the overall change per unit mass. By `secondFTC` the numerator of the average is `f b
- f a`, so the average and the gradient are the same quotient; for equal endpoints Lean evaluates
both to zero. -/
theorem basic (hd : ∀ t ∈ uIcc a b, u.HasD f (g t) t)
    (hg : ContinuousOn g (uIcc a b)) : u.average g a b = u.gradient f a b := by
  rw [average, u.secondFTC hd hg, gradient]

/-- Under the hypotheses of `secondFTC`, `f b` is `f a` plus the mass from `a` to `b` times the
weighted average of `g`. Write the weighted integral of `g` as mass times average and rearrange
`secondFTC`. -/
theorem reconstruct (hd : ∀ t ∈ uIcc a b, u.HasD f (g t) t)
    (hg : ContinuousOn g (uIcc a b)) : f b = f a + u.mass a b * u.average g a b := by
  rw [← integral_eq_mass_mul_average, u.secondFTC hd hg, add_sub_cancel]

/-- A function has weighted derivative `m` at every point exactly when it is affine in the
cumulative mass, `f = m * U + k`. (<=) is `hasD_uniform`. (=>) take `k = f 0` and apply
`secondFTC` to the oriented integral from `0` to `x` with constant `g = m`; this gives `f x - f 0
= m * U x` for positive, zero and negative `x`. -/
theorem hasD_const_iff (m : ℝ) :
    (∀ t, u.HasD f m t) ↔ ∃ k, f = u.uniform m k := by
  constructor
  · intro h
    -- Take k = f 0 and show f x = m * U x + f 0 for every x.
    refine ⟨f 0, ?_⟩
    funext x
    -- Second fundamental theorem for the oriented integral from 0 to x with the constant g = m:
    -- the weighted integral of m equals f x - f 0.
    have he := u.secondFTC (f := f) (g := fun _ => m) (a := 0) (b := x)
      (fun t _ => h t) continuousOn_const
    -- The weighted integral of the constant m is (the integral of u) * m, that is mass 0 x * m =
    -- U x * m. Then rearrange f x - f 0 = U x * m into f x = m * U x + f 0.
    rw [integral, intervalIntegral.integral_mul_const] at he
    rw [uniform, mul_comm, ← sub_eq_iff_eq_add]
    exact he.symm
  · rintro ⟨k, rfl⟩
    exact u.hasD_uniform m k

/-- Mean value theorem for the weighted average, with a point strictly between the endpoints, even
when the integrand is constant. If `a < b` and `f` is continuous on `[a, b]`, some `c` in `(a, b)`
has `f c` equal to the weighted average of `f`. Proof: apply `meanValue` to the running weighted
integral `F(t) = int_a^t u f`, whose weighted derivative is `f` at interior points; since `F a =
0`, the gradient of `F` is `F b / mass`, the average. -/
theorem average_meanValue (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    ∃ c ∈ Ioo a b, f c = u.average f a b := by
  -- The running integral F is continuous on [a, b], since an interval integral of an integrable
  -- integrand is continuous in its upper limit.
  have hc : ContinuousOn (u.integral f a) (Icc a b) := by
    have hit := (u.cont.continuousOn.mul hf).integrableOn_Icc (μ := volume)
    rw [← uIcc_of_le hab.le] at hit ⊢
    exact intervalIntegral.continuousOn_primitive_interval hit
  -- F has weighted derivative f at interior points (firstFTC_interior), so meanValue gives an
  -- interior c with f c = gradient F a b.
  obtain ⟨c, hc', he⟩ := u.meanValue (g := f) hab hc (fun _ ht => u.firstFTC_interior hf ht)
  refine ⟨c, hc', ?_⟩
  -- Unfold: F a = 0, so gradient F a b = (int_a^b u f) / mass = average f a b.
  simpa [gradient, average, integral] using he

/-! ### Positive rescaling, additivity, order and finite partitions -/

/-- Multiplying the weight by a positive constant `k` gives another weight (`k * u`, still
continuous and positive). Its masses are `k` times the old masses; see `mass_rescale`. -/
def rescale (k : ℝ) (hk : 0 < k) : Weight where
  w t := k * u t
  cont := continuous_const.mul u.cont
  pos t := mul_pos hk (u.pos t)

/-- The mass for the rescaled weight is `k` times the old mass: a constant factor comes out of the
integral. -/
theorem mass_rescale (k : ℝ) (hk : 0 < k) (a b : ℝ) :
    (u.rescale k hk).mass a b = k * u.mass a b :=
  intervalIntegral.integral_const_mul k u.w

/-- The weighted integral for the rescaled weight is `k` times the old one, again by pulling the
constant out of the integral (after regrouping `k * u * f` as `k * (u * f)`). -/
theorem integral_rescale (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (a b : ℝ) :
    (u.rescale k hk).integral f a b = k * u.integral f a b := by
  -- Regroup (k * u) * f as k * (u * f) so the constant is a factor of the whole integrand.
  simp only [integral, rescale, mul_assoc]
  exact intervalIntegral.integral_const_mul k (fun t => u t * f t)

/-- The weighted average does not change when the weight is multiplied by a positive constant:
integral and mass both scale by `k`, and the factor cancels (`k` is nonzero). -/
theorem average_rescale (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (a b : ℝ) :
    (u.rescale k hk).average f a b = u.average f a b := by
  -- Numerator and denominator both pick up the factor k (integral_rescale, mass_rescale); cancel
  -- it.
  rw [average, integral_rescale, mass_rescale, mul_div_mul_left _ _ hk.ne', average]

/-- The weighted integral is additive in the integrand when both are continuous on the segment:
`int u (f + g) = int u f + int u g`, since `u (f + g) = u f + u g` and each term is integrable. -/
theorem integral_add (hf : ContinuousOn f (uIcc a b)) (hg : ContinuousOn g (uIcc a b)) :
    u.integral (fun x => f x + g x) a b = u.integral f a b + u.integral g a b := by
  -- Distribute u over the sum so the integrand is u f + u g.
  simp only [integral, mul_add]
  exact intervalIntegral.integral_add (u.cont.continuousOn.mul hf).intervalIntegrable
    (u.cont.continuousOn.mul hg).intervalIntegrable

/-- A constant factor comes out of the weighted integral, `int u (k f) = k int u f`. Linearity of
the integral after reordering `u * (k * f)` as `k * (u * f)`. -/
theorem integral_const_mul (k : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    u.integral (fun t => k * f t) a b = k * u.integral f a b := by
  rw [integral, integral, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun t _ => mul_left_comm _ _ _)

/-- The weighted average of a constant function is that constant, on a nondegenerate interval: the
integral is `k * mass`, and dividing by the nonzero mass leaves `k`. (At `a = b` Lean's average is
`0`, which is why `a != b` is assumed.) -/
theorem average_const (k : ℝ) (hab : a ≠ b) :
    u.average (fun _ => k) a b = k := by
  rw [average, integral, intervalIntegral.integral_mul_const]
  exact mul_div_cancel_left₀ _ (u.mass_ne hab)

/-- For `f` and `g` continuous on the segment between the endpoints, the weighted average of `f +
g` is the sum of their weighted averages. Apply `integral_add` and distribute the division by the
common mass. -/
theorem average_add (hf : ContinuousOn f (uIcc a b)) (hg : ContinuousOn g (uIcc a b)) :
    u.average (fun t => f t + g t) a b = u.average f a b + u.average g a b := by
  rw [average, u.integral_add hf hg, add_div, average, average]

/-- A constant comes out of the weighted average: `average (k f) = k * average f`. Pull `k` out of
the integral with `integral_const_mul`, then use `(k * I) / M = k * (I / M)`. -/
theorem average_const_mul (k : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    u.average (fun t => k * f t) a b = k * u.average f a b := by
  rw [average, integral_const_mul, mul_div_assoc, average]

/-- If `a <= b`, both functions are continuous on `[a, b]` and `f <= g` there, then the weighted
integral of `f` is at most that of `g`. The products `u f` and `u g` are integrable, and
multiplication by `u > 0` preserves the pointwise inequality. -/
theorem integral_mono (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hle : ∀ t ∈ Icc a b, f t ≤ g t) :
    u.integral f a b ≤ u.integral g a b := by
  -- Restate continuity on [a, b] as continuity on the segment, which is what integrability lemmas
  -- expect.
  rw [← uIcc_of_le hab] at hf hg
  -- Monotonicity of the interval integral: u f <= u g pointwise on [a, b] (multiply f t <= g t by
  -- u t >= 0), with both integrands integrable.
  exact intervalIntegral.integral_mono_on hab (u.cont.continuousOn.mul hf).intervalIntegrable
    (u.cont.continuousOn.mul hg).intervalIntegrable
    (fun t ht => mul_le_mul_of_nonneg_left (hle t ht) (u.pos t).le)

/-- If `a < b`, both functions are continuous on `[a, b]` and `f <= g` there, then the weighted
average of `f` is at most that of `g`. Divide the inequality from `integral_mono` by the positive
mass. -/
theorem average_mono (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hle : ∀ t ∈ Icc a b, f t ≤ g t) :
    u.average f a b ≤ u.average g a b :=
  div_le_div_of_nonneg_right (u.integral_mono hab.le hf hg hle) (u.mass_pos hab).le

/-- The weighted integral is additive over adjacent intervals, `[a, b]` then `[b, c]`: additivity
of the interval integral for the integrable integrand `u f`. -/
theorem integral_adjacent (hab : ContinuousOn f (uIcc a b)) (hbc : ContinuousOn f (uIcc b c)) :
    u.integral f a b + u.integral f b c = u.integral f a c :=
  intervalIntegral.integral_add_adjacent_intervals
    (u.cont.continuousOn.mul hab).intervalIntegrable (u.cont.continuousOn.mul hbc).intervalIntegrable

/-- If `f` is continuous on the segment from `a` to `b` and on the segment from `b` to `c`, the
two mass-times-average products add to the mass-times-average product from `a` to `c`: `mass a b *
avg(a, b) + mass b c * avg(b, c) = mass a c * avg(a, c)`. This is `integral_adjacent` with each
integral written as mass times average. -/
theorem average_adjacent (hab : ContinuousOn f (uIcc a b)) (hbc : ContinuousOn f (uIcc b c)) :
    u.mass a b * u.average f a b + u.mass b c * u.average f b c =
      u.mass a c * u.average f a c := by
  -- Turn each mass-times-average product back into the weighted integral; the claim is then
  -- integral_adjacent.
  simp only [← integral_eq_mass_mul_average]
  exact u.integral_adjacent hab hbc

/-- The oriented masses along any finite point sequence `p 0, ..., p n` sum to the oriented mass
from `p 0` to `p n`. Each term is `U (p (i+1)) - U (p i)`, so the intermediate values cancel even
if the sequence backtracks. -/
theorem sum_mass (p : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, u.mass (p i) (p (i + 1))) = u.mass (p 0) (p n) := by
  -- Write each mass as a difference of cumulative masses.
  simp only [mass_eq]
  -- Telescoping sum: the sum of consecutive differences U (p (i+1)) - U (p i) is U (p n) - U (p
  -- 0).
  exact Finset.sum_range_sub (fun i => u.primitive (p i)) n

/-- Discrete Basic Theorem (compare section 2.7, p. 21). The partition may have unequal
widths: for strictly increasing points `p 0 < p 1 < ... < p n`, the mass-weighted average of the
gradients of `f` over the pieces equals the gradient of `f` over the whole interval. For `n > 0`
every piece has positive mass, so the quotient is a weighted average; for `n = 0` both sides are
`0` by Lean's division convention. Proof: each term `mass * gradient` is just the increase `f (p
(i+1)) - f (p i)`, and these telescope. -/
theorem discrete_basic (f : ℝ → ℝ) (p : ℕ → ℝ) (n : ℕ)
    (hp : ∀ i < n, p i < p (i + 1)) :
    (∑ i ∈ Finset.range n, u.mass (p i) (p (i + 1)) * u.gradient f (p i) (p (i + 1))) /
      (∑ i ∈ Finset.range n, u.mass (p i) (p (i + 1))) = u.gradient f (p 0) (p n) := by
  -- The denominator is the mass of the whole interval (sum_mass); unfold the right side's
  -- gradient.
  rw [sum_mass, gradient]
  -- Both sides now have the same denominator, so it suffices that the numerators agree: the sum
  -- of mass * gradient over the pieces is f (p n) - f (p 0).
  congr 1
  -- Telescoping: f (p n) - f (p 0) is the sum of the consecutive increases f (p (i+1)) - f (p i);
  -- compare term by term.
  refine Eq.trans ?_ (Finset.sum_range_sub (fun i => f (p i)) n)
  apply Finset.sum_congr rfl
  -- Termwise: mass * ((f (p (i+1)) - f (p i)) / mass) is f (p (i+1)) - f (p i), since the mass of
  -- a piece with p i < p (i+1) is positive, hence nonzero.
  intro i hi
  exact mul_div_cancel₀ _ (u.mass_pos (hp i (Finset.mem_range.mp hi))).ne'

/-- Equal-mass special case: if every piece of the partition has the same mass `k > 0`, the plain
(unweighted) average of the piece gradients equals the gradient over the whole interval. For `n >
0` this is the ordinary arithmetic mean of the piece gradients; for `n = 0` both sides are `0` by
Lean's division convention. This is `discrete_basic` with the equal weights `k` cancelled; the
total mass is `k * n`. -/
theorem discrete_basic_equal_mass (f : ℝ → ℝ) (p : ℕ → ℝ) (n : ℕ) {k : ℝ}
    (hk : 0 < k) (hp : ∀ i < n, p i < p (i + 1))
    (hm : ∀ i < n, u.mass (p i) (p (i + 1)) = k) :
    (∑ i ∈ Finset.range n, u.gradient f (p i) (p (i + 1))) / n =
      u.gradient f (p 0) (p n) := by
  -- Replace the right side by the mass-weighted average from discrete_basic.
  rw [← u.discrete_basic f p n hp]
  -- With all masses equal to k, the total mass is n copies of k.
  have hs : (∑ i ∈ Finset.range n, u.mass (p i) (p (i + 1))) = k * n := by
    rw [Finset.sum_congr rfl (g := fun _ => k) (fun i hi => hm i (Finset.mem_range.mp hi))]
    simp [mul_comm]
  -- Multiply numerator and denominator of the plain average by k (k is nonzero) and move k inside
  -- the sum.
  rw [hs, ← mul_div_mul_left _ _ hk.ne', Finset.mul_sum]
  -- Termwise, k * gradient equals mass * gradient because each mass is k (hm).
  congr 1
  exact Finset.sum_congr rfl fun i hi =>
    congrArg (fun v => v * u.gradient f (p i) (p (i + 1))) (hm i (Finset.mem_range.mp hi)).symm

end Weight

/-! ### Weighted operators on generated scales

The four operators take a classical weight in coordinates. A weight supplied
as a function in the original realms is accepted by `ofDensity`. -/
namespace Weighted

variable {A B : Type*} (α : Scale A) (β : Scale B) (u : Weight)
  {a b x : A} {f g : A → B}

/-- The weight `u` as a function from `A` to `B`: `density a = beta (u (alpha.symm a))`. A positive
coordinate density gives a `beta`-positive weight on `A` (`density_positive`). -/
def density : A → B := lift α β u.w

/-- Read a weight in the original realms. Positivity is in the `beta` order: `w t` must be above
`beta 0` for every `t`, and `w` must be continuous in coordinates. The resulting `Weight` is the
decoded real weight `coord alpha beta w`; `density_ofDensity` shows the round trip. -/
def ofDensity (w : A → B) (hc : Continuous (coord α β w))
    (hp : ∀ t, lt β (β 0) (w t)) : Weight where
  w := coord α β w
  cont := hc
  pos t := by simpa [lt, coord] using hp (α t)

/-- Round trip: `ofDensity` decodes the weight `w` of the original realms into real coordinates,
and `density` encodes it again, returning `w`. This is `lift_coord`. -/
theorem density_ofDensity (w : A → B) (hc : Continuous (coord α β w))
    (hp : ∀ t, lt β (β 0) (w t)) :
    density α β (ofDensity α β w hc hp) = w := lift_coord α β w

/-- The density of a weight is positive in the order of `beta`: above `beta 0`. Decoding, this is
`u > 0`. -/
theorem density_positive (t : A) : lt β (β 0) (density α β u t) := by
  -- Unfold the order and the encoding: the claim becomes 0 < u (alpha.symm t), the positivity
  -- field.
  simpa [lt, density, lift] using u.pos (α.symm t)

/-- The mass of the interval from `a` to `b` in the realm of `beta`: the real mass between the
coordinates of `a` and `b`, encoded by `beta`. -/
def mass (a b : A) : B := β (u.mass (α.symm a) (α.symm b))

/-- The gradient of `f` per unit of mass: the real weighted gradient of the coordinate function,
encoded by `beta`. It is `beta 0` at equal endpoints (division by zero). -/
def gradient (f : A → B) (a b : A) : B :=
  β (u.gradient (coord α β f) (α.symm a) (α.symm b))

/-- `f` has weighted derivative `d` at `x`: in coordinates, `coord alpha beta f` has real weighted
derivative `beta.symm d` at the coordinate of `x`. -/
def HasD (f : A → B) (d : B) (x : A) : Prop :=
  u.HasD (coord α β f) (β.symm d) (α.symm x)

/-- The weighted derivative as a function: the real total weighted derivative of the coordinate
function, lifted back. It is `beta 0` where no derivative exists. -/
def D (f : A → B) : A → B := lift α β (u.D (coord α β f))

/-- The weighted integral of `f` from `a` to `b`: the real weighted integral of the coordinate
function, encoded by `beta`. -/
def integral (f : A → B) (a b : A) : B :=
  β (u.integral (coord α β f) (α.symm a) (α.symm b))

/-- The weighted average of `f` on `[a, b]`: the real weighted average of the coordinate function,
encoded by `beta`; `beta 0` when `a` and `b` have the same coordinate. -/
def average (f : A → B) (a b : A) : B :=
  β (u.average (coord α β f) (α.symm a) (α.symm b))

/-- The functions affine in the cumulative mass, `x |-> beta (m * U (alpha.symm x) + k)`, on the
realms. -/
def uniform (m k : ℝ) : A → B := lift α β (u.uniform m k)

/-- If `a` precedes `b` in the order of `alpha`, their mass is above `beta 0` in the order of
`beta`. Its real coordinate is positive by `Weight.mass_pos`. -/
theorem mass_pos (hab : lt α a b) : lt β (β 0) (mass α β u a b) := by
  simpa [lt, mass] using u.mass_pos (a := α.symm a) (b := α.symm b) hab

/-- The gradient is the generated quotient of increments: `(f b - f a)` divided by the mass, with
subtraction and division of `beta`. In coordinates this is the real definition of the gradient. -/
theorem gradient_eq (f : A → B) (a b : A) :
    gradient α β u f a b = div β (sub β (f b) (f a)) (mass α β u a b) := by
  simp [gradient, Weight.gradient, div, sub, mass]

/-- `f` has weighted derivative `d` at `x` exactly when its ordinary generated derivative exists
there and equals the product, in `beta`, of the density at `x` and `d`. In coordinates this is the
real statement `f' = u * d`. -/
theorem hasD_iff (d : B) :
    HasD α β u f d x ↔ GK.HasD α β f (mul β (density α β u x) d) x := by
  simp [HasD, Weight.HasD, GK.HasD, density, lift, mul]

/-- The weighted derivative is the ordinary generated derivative divided (in `beta`) by the
density: the real `D = f' / u` in coordinates. -/
theorem D_eq (f : A → B) (x : A) :
    D α β u f x = div β (GK.D α β f x) (density α β u x) := by
  simp [D, Weight.D, GK.D, density, lift, div]

/-- A weighted derivative is unique and equals the total `D`; the real `HasD.value` in
coordinates. -/
theorem HasD.value {α : Scale A} {β : Scale B} {u : Weight} {d : B}
    (h : HasD α β u f d x) : D α β u f x = d := by
  unfold HasD at h
  -- Unfold D as the lifted real D, apply the real uniqueness statement to the decoded hypothesis,
  -- and re-encode: beta (beta.symm d) = d.
  rw [D, lift, h.value, Equiv.apply_symm_apply]

/-- Functions affine in the cumulative mass have constant weighted derivative `beta m` on the
realms; the real `hasD_uniform` in coordinates. -/
theorem hasD_uniform (m k : ℝ) (x : A) :
    HasD α β u (uniform α β u m k) (β m) x := by
  -- Read the coordinates of the lifted uniform function: they are the real uniform function, and
  -- the derivative value beta.symm (beta m) is m.
  rw [HasD, uniform, coord_lift, Equiv.symm_apply_apply]
  exact u.hasD_uniform m k _

/-- The weighted integral is the ordinary generated integral of `density * f`, with multiplication
in `beta`: the real `int u f` in coordinates. -/
theorem integral_eq (f : A → B) (a b : A) :
    integral α β u f a b = GK.integral α β (fun t => mul β (density α β u t) (f t)) a b := by
  simp [integral, Weight.integral, GK.integral, density, lift, coord, mul]

/-- The weighted average is the weighted integral divided by the mass, with division in `beta`. -/
theorem average_eq (f : A → B) (a b : A) :
    average α β u f a b = div β (integral α β u f a b) (mass α β u a b) := by
  simp [average, Weight.average, integral, mass, div]

/-- The weighted integral is mass times weighted average, with multiplication in `beta`; the real
statement of the same name. It needs no hypothesis because at equal endpoints both sides are `beta
0`. -/
theorem integral_eq_mass_mul_average (f : A → B) (a b : A) :
    integral α β u f a b = mul β (mass α β u a b) (average α β u f a b) := by
  -- Unfold everything to coordinates, where this is the real integral_eq_mass_mul_average.
  simp only [integral, mass, average, mul, Equiv.symm_apply_apply,
    Weight.integral_eq_mass_mul_average]

/-- First Fundamental Theorem on realms: if the coordinate function of `f` is continuous, the
running weighted integral `t |-> integral f a t` has weighted derivative `f x` at every `x`. This
is the real `firstFTC` after decoding. -/
theorem firstFTC (hf : Continuous (coord α β f)) (a x : A) :
    HasD α β u (integral α β u f a) (f x) x := by
  have he : integral α β u f a =
      lift α β (u.integral (coord α β f) (α.symm a)) := rfl
  -- Unfold HasD to the real weighted derivative of the lifted running integral; its coordinate
  -- function is the real running integral, and the target value beta.symm (f x) is the coordinate
  -- function at the coordinate of x.
  rw [HasD, he, coord_lift, ← coord_symm α β f x]
  exact u.firstFTC hf _ _

/-- Second Fundamental Theorem on realms: if `f` has weighted derivative `g` at every point of the
segment (coordinates between the endpoints) and `g` is continuous there in coordinates, the
weighted integral of `g` is `f b - f a` computed in `beta`. This is the real `secondFTC` after
decoding. -/
theorem secondFTC (hd : ∀ t ∈ uIcc (α.symm a) (α.symm b), HasD α β u f (g (α t)) (α t))
    (hg : ContinuousOn (coord α β g) (uIcc (α.symm a) (α.symm b))) :
    integral α β u g a b = sub β (f b) (f a) := by
  -- Decode the hypothesis: the real function coord f has real weighted derivative coord g t at
  -- each real point t of the segment.
  have hh : ∀ t ∈ uIcc (α.symm a) (α.symm b),
      u.HasD (coord α β f) (coord α β g t) t := by
    intro t ht
    simpa only [HasD, Equiv.symm_apply_apply] using hd t ht
  -- Apply the real second fundamental theorem to the coordinate functions, and re-encode: the
  -- result is the generated difference of f b and f a.
  rw [integral, u.secondFTC hh hg, coord_symm, coord_symm, sub]

/-- Basic Theorem on realms: under the hypotheses of `secondFTC` the weighted average of `g`
equals the gradient of `f`. The average is integral over mass, `secondFTC` supplies the integral
`f b - f a`, and that over the mass is the gradient. -/
theorem basic (hd : ∀ t ∈ uIcc (α.symm a) (α.symm b), HasD α β u f (g (α t)) (α t))
    (hg : ContinuousOn (coord α β g) (uIcc (α.symm a) (α.symm b))) :
    average α β u g a b = gradient α β u f a b := by
  -- Average = integral / mass (average_eq); the integral is f b - f a (secondFTC); that over the
  -- mass is the gradient (gradient_eq).
  rw [average_eq, secondFTC α β u hd hg, gradient_eq]

/-- Mean value theorem for the weighted average on realms: if `alpha.symm a < alpha.symm b` and
the coordinate function of `f` is continuous on the segment, some point strictly between `a` and
`b` has `f c` equal to the weighted average of `f`. This is the real `average_meanValue` decoded
and encoded. -/
theorem average_meanValue (hab : lt α a b)
    (hf : ContinuousOn (coord α β f) (Icc (α.symm a) (α.symm b))) :
    ∃ c, lt α a c ∧ lt α c b ∧ f c = average α β u f a b := by
  -- The real theorem gives a real coordinate t strictly between the endpoint coordinates; the
  -- point is c = alpha t.
  obtain ⟨t, ht, he⟩ := u.average_meanValue hab hf
  refine ⟨α t, ?_, ?_, ?_⟩
  · simpa [lt] using ht.1
  · simpa [lt] using ht.2
  · simpa [coord, average] using congrArg β he

/-- With coordinate density `1`, the mass is the difference of input coordinates, so the weighted
gradient equals the ordinary generated gradient. -/
@[simp] theorem gradient_unit (f : A → B) (a b : A) :
    gradient α β Weight.unit f a b = GK.gradient α β f a b := by
  simp [gradient, Weight.gradient, Weight.mass, Weight.unit, GK.gradient]

/-- With coordinate density `1`, the weighted derivative is the ordinary generated derivative: the
division by the density takes place in real coordinates, where the divisor is `1`. -/
@[simp] theorem D_unit (f : A → B) : D α β Weight.unit f = GK.D α β f := by
  funext t
  simp [D, lift, Weight.D, Weight.unit, GK.D]

/-- With the constant weight `1` the weighted integral is the ordinary generated integral. -/
@[simp] theorem integral_unit (f : A → B) (a b : A) :
    integral α β Weight.unit f a b = GK.integral α β f a b := by
  simp [integral, Weight.integral, Weight.unit, GK.integral]

/-- With coordinate density `1`, the weighted average is the ordinary generated average: the
decoded mass is `alpha.symm b - alpha.symm a`, the denominator of the ordinary generated average. -/
@[simp] theorem average_unit (f : A → B) (a b : A) :
    average α β Weight.unit f a b = GK.average α β f a b := by
  simp [average, Weight.average, Weight.integral, Weight.unit, Weight.mass, GK.average]

end Weighted

/-! ### Absorbing a weight into the input scale (§§2.11 and 3.12)

The cumulative mass need not map onto ℝ. In this section `hu` is the
extra assumption this library uses to exhibit a *global* generator. Compare the range
assumptions on pp. 29 and 49.
The integral and average equalities only need continuity on the segment.
-/

namespace Weight
variable (u : Weight) (hu : Function.Surjective u.primitive)

/-- The cumulative mass, promoted to an order isomorphism of the line. This needs `hu`: `U` is
onto, which is extra to `u > 0`. For example `u(x) = exp(-x)` has `U(x) = 1 - exp(-x)`, whose
values are all below `1`. `U` is already continuous and strictly increasing, so `hu` is all that
is missing for a bijection. -/
def primitiveIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective u.primitive u.strictMono_primitive hu

/-- The order isomorphism acts as the cumulative mass `U`. -/
@[simp] theorem primitiveIso_apply (x : ℝ) : u.primitiveIso hu x = u.primitive x := rfl

/-- Applying `U` after its inverse returns the point: `U (U^(-1) x) = x`. -/
@[simp] theorem primitive_inverse (x : ℝ) :
    u.primitive ((u.primitiveIso hu).symm x) = x := (u.primitiveIso hu).apply_symm_apply x

/-- Applying the inverse after `U` returns the point: `U^(-1) (U x) = x`. -/
@[simp] theorem inverse_primitive (x : ℝ) :
    (u.primitiveIso hu).symm (u.primitive x) = x := (u.primitiveIso hu).symm_apply_apply x

/-- The inverse of the cumulative mass has derivative `1 / u x` at `U x`. This is the rule for the
derivative of an inverse function [WikiInverseFunctionRule2026]: `U` has derivative `u x`, nonzero
because `u > 0`. The inverse is continuous because it is strictly monotone and onto: for `e > 0`,
inputs between `U (x - e)` and `U (x + e)` have inverse images between `x - e` and `x + e`. -/
theorem hasDerivAt_inverse (x : ℝ) :
    HasDerivAt (u.primitiveIso hu).symm (u x)⁻¹ (u.primitive x) := by
  -- Inverse function rule (Mathlib `HasDerivAt.of_local_left_inverse`): U has derivative u x != 0
  -- at the point U^(-1) (U x) = x, U^(-1) is continuous, and U (U^(-1) y) = y near U x; hence
  -- U^(-1) has derivative (u x)^(-1) at U x.
  have h := HasDerivAt.of_local_left_inverse
    ((u.primitiveIso hu).symm.continuous.continuousAt (x := u.primitive x))
    (u.hasDerivAt_primitive _) (u.pos _).ne' (Eventually.of_forall (u.primitive_inverse hu))
  simpa using h

/-- Under the change of variable `s = U(x)` the weighted derivative is the ordinary one: `f` has
weighted derivative `d` at `x` iff `f` composed with `U^(-1)` has ordinary derivative `d` at `U
x`. Needs `hu` (`U` onto). The two directions are the chain rule with `U^(-1)` and with `U`. -/
theorem hasD_iff_reparam {f : ℝ → ℝ} {d x : ℝ} :
    u.HasD f d x ↔ HasDerivAt (f ∘ (u.primitiveIso hu).symm) d (u.primitive x) := by
  unfold HasD
  constructor
  -- (=>) Chain rule with the inverse: f has derivative u x * d at x and U^(-1) has derivative (u
  -- x)^(-1) at U x, so f o U^(-1) has derivative (u x * d) * (u x)^(-1), which is d since u x is
  -- nonzero.
  · intro h
    have h' := h.comp_of_eq (u.primitive x) (u.hasDerivAt_inverse hu x)
      (u.inverse_primitive hu x).symm
    rw [mul_comm (u x) d, ← div_eq_mul_inv, mul_div_cancel_right₀ _ (u.pos x).ne'] at h'
    exact h'
  -- (<=) Chain rule with U: f o U^(-1) has derivative d at U x and U has derivative u x at x, so
  -- (f o U^(-1)) o U has derivative d * u x. But (f o U^(-1)) o U is f itself, giving f' x = u x
  -- * d, the definition of HasD.
  · intro h
    have h' := h.comp x (u.hasDerivAt_primitive x)
    have he : (f ∘ (u.primitiveIso hu).symm) ∘ u.primitive = f := by
      funext t
      simp
    rw [he, mul_comm] at h'
    exact h'

/-- Change of variables for the weighted integral: `int_a^b u f = int_{U a}^{U b} f (U^(-1) s)
ds`, for `f` continuous on the segment and `U` onto. This is the substitution rule for definite
integrals [WikiSubstitution2026] with `s = U(x)`, `U' = u`, applied to the integrand `(f o U^(-1))
(U x) * u x = u x * f x`. -/
theorem integral_reparam {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (uIcc a b)) :
    u.integral f a b =
      ∫ t in u.primitive a..u.primitive b, (f ∘ (u.primitiveIso hu).symm) t := by
  -- The new integrand f o U^(-1) is continuous on the image of the segment under U: U^(-1) is
  -- continuous and sends each U x (x in the segment) back to x, where f is continuous.
  have hc : ContinuousOn (f ∘ (u.primitiveIso hu).symm) (u.primitive '' uIcc a b) := by
    apply hf.comp (u.primitiveIso hu).symm.continuous.continuousOn
    rintro y ⟨x, hx, rfl⟩
    simpa using hx
  -- Substitution rule (Mathlib `intervalIntegral.integral_comp_mul_deriv'`) with inner function
  -- U, derivative u (continuous), outer function f o U^(-1): the right side equals the integral
  -- of (f o U^(-1)) (U x) * u x dx.
  rw [← intervalIntegral.integral_comp_mul_deriv' (f' := u.w)
    (fun t _ => u.hasDerivAt_primitive t) u.cont.continuousOn hc]
  -- The two integrands agree: (f o U^(-1)) (U x) = f x, so u x * f x equals f x * u x by
  -- commutativity.
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Function.comp_apply, inverse_primitive]
  exact mul_comm _ _

end Weight

namespace Weighted

variable {A B : Type*} (α : Scale A) (β : Scale B) (u : Weight)
  (hu : Function.Surjective u.primitive) {a b x : A} {f : A → B}

/-- Apply the inverse cumulative mass before the old input generator. The new coordinate of a
point `x` is `U (alpha.symm x)`, its cumulative mass, so the weight is absorbed into the input
scale. Needs `hu`: `U` onto. -/
def reparam : Scale A := (u.primitiveIso hu).symm.toEquiv.trans α

/-- The coordinate of `x` in the new input scale is the cumulative mass of its old coordinate. -/
@[simp] theorem reparam_symm (x : A) :
    (reparam α u hu).symm x = u.primitive (α.symm x) := rfl

/-- The coordinate function of `f` in the new scale is the old coordinate function composed with
`U^(-1)`. -/
theorem coord_reparam (f : A → B) :
    coord (reparam α u hu) β f = coord α β f ∘ (u.primitiveIso hu).symm := rfl

/-- The weighted gradient is the ordinary generated gradient in the new scale. The new coordinates
of `a` and `b` are `U (alpha.symm a)` and `U (alpha.symm b)`; their difference is the real mass
between the old coordinates (`Weight.mass_eq`), so both gradients encode the same quotient with
`beta`. -/
theorem gradient_reparam (f : A → B) (a b : A) :
    gradient α β u f a b = GK.gradient (reparam α u hu) β f a b := by
  simp [gradient, Weight.gradient, Weight.mass_eq, GK.gradient]

/-- The function `f` has weighted derivative `d` at `x` exactly when it has ordinary generated
derivative `d` at `x` in the new input scale. The real `hasD_iff_reparam`, after decoding. -/
theorem hasD_iff_reparam (d : B) :
    HasD α β u f d x ↔ GK.HasD (reparam α u hu) β f d x := by
  rw [HasD, GK.HasD, coord_reparam, reparam_symm, u.hasD_iff_reparam hu]

/-- The total weighted derivative of `f` is the ordinary generated derivative in the new scale, at
points where the coordinate function is differentiable. -/
theorem D_reparam (hf : DifferentiableAt ℝ (coord α β f) (α.symm x)) :
    D α β u f x = GK.D (reparam α u hu) β f x := by
  -- Differentiability gives a weighted derivative (hasD_D), which the reparametrization converts
  -- into an ordinary derivative in the new variable.
  have hd := (u.hasD_iff_reparam hu).mp (u.hasD_D hf)
  rw [GK.D, coord_reparam, reparam_symm, hd.deriv]
  rfl

/-- If the real coordinate function of `f` is continuous on the closed segment between the old
endpoint coordinates, the weighted integral equals the ordinary generated integral in the new
scale. The real `integral_reparam`, after decoding. -/
theorem integral_reparam (hf : ContinuousOn (coord α β f) (uIcc (α.symm a) (α.symm b))) :
    integral α β u f a b = GK.integral (reparam α u hu) β f a b := by
  rw [integral, GK.integral, coord_reparam, reparam_symm, reparam_symm,
    u.integral_reparam hu hf]

/-- If the real coordinate function of `f` is continuous on the closed segment between the old
endpoint coordinates, its weighted average equals the ordinary generated average in the new scale.
The integrals agree by `integral_reparam`, and `mass_eq` identifies the decoded mass with the
signed difference of the new endpoint coordinates. -/
theorem average_reparam (hf : ContinuousOn (coord α β f) (uIcc (α.symm a) (α.symm b))) :
    average α β u f a b = GK.average (reparam α u hu) β f a b := by
  rw [average, Weight.average, GK.average, coord_reparam, reparam_symm, reparam_symm,
    u.integral_reparam hu hf, Weight.mass_eq]

/-- The affine functions of cumulative mass are the ordinary generated uniform functions of the
new scale. -/
theorem uniform_reparam (m k : ℝ) :
    uniform α β u m k = GK.uniform (reparam α u hu) β m k := rfl

end Weighted

namespace Weighted

section Generated
variable {A B : Type*} (α : Scale A) (β : Scale B) (u : Weight)
  {a b x : A} {f g : A → B}

/-- Weighted derivative `d` iff the gradient tends to `d`, written in coordinates: the real
function `t |-> beta.symm (gradient f x (alpha t))` tends to `beta.symm d` as `t -> alpha.symm x`
through other points. This is the real `hasD_iff_tendsto_gradient` after unfolding. -/
theorem hasD_iff_tendsto_gradient (d : B) :
    HasD α β u f d x ↔
      Tendsto (fun t => β.symm (gradient α β u f x (α t)))
        (𝓝[≠] (α.symm x)) (𝓝 (β.symm d)) := by
  simp only [HasD, Weight.hasD_iff_tendsto_gradient, gradient, Equiv.symm_apply_apply]

/-- Mean value theorem on realms: suppose `alpha.symm a < alpha.symm b`, the coordinate function
of `f` is continuous on the closed interval between those coordinates, and `f` has weighted
derivative `g` at interior points. Then some point `c` strictly between `a` and `b` has `g c =
gradient f a b`. The real `meanValue` decoded and encoded. -/
theorem meanValue (hab : lt α a b)
    (hf : ContinuousOn (coord α β f) (Icc (α.symm a) (α.symm b)))
    (hd : ∀ t ∈ Ioo (α.symm a) (α.symm b), HasD α β u f (g (α t)) (α t)) :
    ∃ c, lt α a c ∧ lt α c b ∧ g c = gradient α β u f a b := by
  have hh : ∀ t ∈ Ioo (α.symm a) (α.symm b),
      u.HasD (coord α β f) (coord α β g t) t := by
    intro t ht
    simpa only [HasD, Equiv.symm_apply_apply] using hd t ht
  -- Apply the real mean value theorem to the coordinate functions; it gives a real interior
  -- coordinate t, and the point is alpha t.
  obtain ⟨t, ht, he⟩ := u.meanValue hab hf hh
  refine ⟨α t, ?_, ?_, ?_⟩
  · simpa [lt] using ht.1
  · simpa [lt] using ht.2
  · simpa [coord, gradient] using congrArg β he

/-- First Fundamental Theorem on realms, interior form: if the coordinate function of `f` is
continuous on the segment and `x` is strictly inside, the running weighted integral has weighted
derivative `f x` at `x`. -/
theorem firstFTC_interior
    (hf : ContinuousOn (coord α β f) (Icc (α.symm a) (α.symm b)))
    (hx : α.symm x ∈ Ioo (α.symm a) (α.symm b)) :
    HasD α β u (integral α β u f a) (f x) x := by
  have he : integral α β u f a =
      lift α β (u.integral (coord α β f) (α.symm a)) := rfl
  rw [HasD, he, coord_lift, ← coord_symm α β f x]
  exact u.firstFTC_interior hf hx

/-- Under the hypotheses of the generated `secondFTC`, add to `f a` the product of the mass from
`a` to `b` and the weighted average of `g`, using the operations of `beta`; the result is `f b`. -/
theorem reconstruct
    (hd : ∀ t ∈ uIcc (α.symm a) (α.symm b), HasD α β u f (g (α t)) (α t))
    (hg : ContinuousOn (coord α β g) (uIcc (α.symm a) (α.symm b))) :
    f b = add β (f a) (mul β (mass α β u a b) (average α β u g a b)) := by
  rw [← integral_eq_mass_mul_average, secondFTC α β u hd hg]
  -- Unfold the generated sum and difference: f a + (f b - f a) = f b in coordinates.
  simp [add, sub]

/-- Sum rule: if `f` and `g` have weighted derivatives `d` and `e` at `x`, then `f + g` (sum in
`beta`) has weighted derivative `d + e`. In coordinates, `(f + g)' = f' + g'` and `u * (d + e) = u
* d + u * e`. -/
theorem HasD.add {α : Scale A} {β : Scale B} {u : Weight} {d e : B}
    (hf : HasD α β u f d x) (hg : HasD α β u g e x) :
    HasD α β u (fun t => add β (f t) (g t)) (add β d e) x := by
  unfold HasD Weight.HasD coord at *
  simpa [GK.add, mul_add] using HasDerivAt.add hf hg

/-- Constant multiple rule: if `f` has weighted derivative `d` at `x`, then the function
multiplying each output by the constant `k` in `beta` has weighted derivative `d * k`. In
coordinates, multiplying by a constant multiplies the derivative by it, and `u * (d * k) = (u * d)
* k`. -/
theorem HasD.mul_const {α : Scale A} {β : Scale B} {u : Weight} {d : B}
    (hf : HasD α β u f d x) (k : B) :
    HasD α β u (fun t => mul β (f t) k) (mul β d k) x := by
  unfold HasD Weight.HasD coord at *
  simpa [GK.mul, mul_assoc] using HasDerivAt.mul_const hf (β.symm k)

/-- The weighted integral on realms is additive in the integrand, when both coordinate functions
are continuous on the segment. The coordinate function of a generated sum is the sum of coordinate
functions, so this is the real `integral_add`. -/
theorem integral_add
    (hf : ContinuousOn (coord α β f) (uIcc (α.symm a) (α.symm b)))
    (hg : ContinuousOn (coord α β g) (uIcc (α.symm a) (α.symm b))) :
    integral α β u (fun t => add β (f t) (g t)) a b =
      add β (integral α β u f a b) (integral α β u g a b) := by
  -- The coordinate function of the generated sum is the sum of the coordinate functions.
  have he : coord α β (fun t => add β (f t) (g t)) =
      fun t => coord α β f t + coord α β g t := by
    funext t
    simp [coord, add]
  rw [integral, he, u.integral_add hf hg]
  simp [integral, add]

/-- If both coordinate functions are continuous on the segment between the endpoint coordinates,
the weighted average of their generated sum is the generated sum of their averages. Divide the
additive integral (`integral_add`) by the common mass. -/
theorem average_add
    (hf : ContinuousOn (coord α β f) (uIcc (α.symm a) (α.symm b)))
    (hg : ContinuousOn (coord α β g) (uIcc (α.symm a) (α.symm b))) :
    average α β u (fun t => add β (f t) (g t)) a b =
      add β (average α β u f a b) (average α β u g a b) := by
  rw [average_eq, integral_add α β u hf hg, average_eq, average_eq]
  simp [div, add, add_div]

end Generated

/-! ### Weighted geometric calculus (§3.13)

The original function `w` must take values above **1** because geometric zero is 1.
In real coordinates it becomes the positive density `x |-> log (w x)`.

[GrossmanGrossmanKatz1980], pp. 50-51, gives the average and integral for continuous
positive `f`. Lean's `geometric_average` and `geometric_integral` are definitional equalities.
For the usual integral interpretation, `t |-> log (w t) * log (f t)` must be interval
integrable between `a` and `b`. Otherwise `intervalIntegral.integral_undef` makes the
integral of this product zero. Its quotient by the mass is then also zero in Lean,
so both exponentials are `1`.
-/
section Geometric
variable (w : ℝ → Pos) (hc : Continuous (fun x => (w x).val))
  (hp : ∀ x, 1 < (w x).val) (f : ℝ → Pos) (a b : ℝ)

/-- The real density attached to an original weight `w : R -> positive reals` that stays above
`1`: the function `x |-> log (w x)`. It is continuous because `w` is and `log` is continuous on
positive numbers; it is positive because `w x > 1`. The condition `w > 1` is needed because the
geometric zero is `1`, so positivity in the geometric order means being above `1`. -/
def logWeight : Weight where
  w x := Real.log (w x).val
  cont := hc.log (fun x => (w x).property.ne')
  pos x := Real.log_pos (hp x)

/-- Reading the weight `logWeight` back in the original realm returns `w`: `exp (log (w t)) = w
t`. -/
theorem geometric_density : density classical geometric (logWeight w hc hp) = w := by
  funext t
  exact Subtype.ext (Real.exp_log (w t).property)

/-- The geometric mass of `[a, b]` is `exp (int_a^b log (w t) dt)`. -/
theorem geometric_mass :
    (mass classical geometric (logWeight w hc hp) a b).val =
      Real.exp (∫ t in a..b, Real.log (w t).val) := rfl

/-- The weighted geometric average of `f`: take the oriented integral from `a` to `b` of the
pointwise product `log (w t) * log (f t)`, divide it by the oriented integral of `log (w t)` over
the same endpoints, then exponentiate. At equal endpoints Lean's quotient is zero, so the result
is `1`. -/
theorem geometric_average :
    (average classical geometric (logWeight w hc hp) f a b).val =
      Real.exp ((∫ t in a..b, Real.log (w t).val * Real.log (f t).val) /
        (∫ t in a..b, Real.log (w t).val)) := rfl

/-- The weighted geometric integral of `f` is `exp (int_a^b log (w t) * log (f t) dt)`. True by
definition. -/
theorem geometric_integral :
    (integral classical geometric (logWeight w hc hp) f a b).val =
      Real.exp (∫ t in a..b, Real.log (w t).val * Real.log (f t).val) := rfl

/-- Let `M` be the oriented integral of `log w` from `a` to `b`. The weighted geometric gradient
of `f` is `(f b / f a) ^ (1 / M)`: decoding the increment gives `log (f b / f a)`, dividing by `M`
and exponentiating gives the power. At `a = b` it is `1` by Lean's division convention. -/
theorem geometric_gradient :
    (gradient classical geometric (logWeight w hc hp) f a b).val =
      ((f b).val / (f a).val) ^ (∫ t in a..b, Real.log (w t).val)⁻¹ := by
  rw [Real.rpow_def_of_pos (div_pos (f b).property (f a).property),
    Real.log_div (f b).property.ne' (f a).property.ne', ← div_eq_mul_inv]
  rfl

/-- Where `log f` is differentiable at `a`, the weighted geometric derivative is `exp ((log f)'(a)
/ log (w a))`: the geometric derivative `exp ((log f)')` with the exponent divided by the density
`log (w a)`. Elsewhere the total `D` is `1`, the geometric zero; use `HasD` to assert existence. -/
theorem geometric_D :
    (D classical geometric (logWeight w hc hp) f a).val =
      Real.exp (deriv (fun t => Real.log (f t).val) a / Real.log (w a).val) := rfl

/-- Use a classical derivative certificate to compute the weighted geometric rate. If the positive
function `f` has ordinary derivative `d` at `a`, then `log f` has derivative `d / f a` (chain rule
for `log`), so the weighted geometric derivative is `exp (d / f a / log (w a))`. -/
theorem geometric_hasD {d : ℝ} (hf : HasDerivAt (fun t => (f t).val) d a) :
    HasD classical geometric (logWeight w hc hp) f
      (geometric (d / (f a).val / Real.log (w a).val)) a := by
  rw [HasD, Equiv.symm_apply_apply]
  exact (logWeight w hc hp).hasD_of_hasDerivAt (hf.log (f a).property.ne')

end Geometric

/-- The worked integral on printed p. 28. The weight is `x^2 + 1`, which is
continuous and at least `1`, hence positive. -/
def quadraticWeight : Weight :=
  ⟨fun x => x^2 + 1, by fun_prop, fun x => by positivity⟩

/-- Worked example: with weight `x^2 + 1`, the weighted integral of `4 x` over `[0, 1]` is `3`.
Check by hand: `int_0^1 (x^2 + 1) 4 x dx = int_0^1 (4 x^3 + 4 x) dx = 1 + 2 = 3`. The proof uses
`secondFTC` with `f x = x^4 + 2 x^2 + 2`, whose ordinary derivative `4 x^3 + 4 x` equals `(x^2 +
1) * 4 x`, so its weighted derivative is `4 t`; then `f 1 - f 0 = 5 - 2 = 3`. -/
theorem quadratic_example : quadraticWeight.integral (fun x => 4 * x) 0 1 = 3 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      quadraticWeight.HasD (fun x => x^4 + 2 * x^2 + 2) (4 * t) t := by
    intro t _
    -- The identity function has derivative 1.
    have ht := hasDerivAt_id' t
    unfold Weight.HasD
    -- The ordinary derivative of x^4 + 2 x^2 + 2 is 4 t^3 + 4 t by the power, sum and constant
    -- rules; compare it with weight times 4 t, namely (t^2 + 1) * (4 t). The remaining goal is
    -- the polynomial identity (t^2 + 1) * (4 t) = 4 t^3 + 4 t, closed by simp and ring.
    convert ((ht.pow 4).add ((ht.pow 2).const_mul 2)).add_const 2 using 1
    simp [quadraticWeight]
    ring
  -- Second fundamental theorem on [0, 1]: the weighted integral of 4 t is f 1 - f 0 = (1 + 2 + 2)
  -- - 2, and norm_num evaluates it to 3.
  rw [quadraticWeight.secondFTC (g := fun t => 4 * t) hd (by fun_prop)]
  norm_num

end Weighted
end GK
