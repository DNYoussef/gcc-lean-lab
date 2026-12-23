import GrossmanKatz.Base

/-! # Jane Grossman's two-weight meta-calculus

Jane Grossman, *Meta-Calculus: Differential and Integral*, chapter 2, pp. 11–28.
Page references are to the July 1981 first printing.
The argument density `u` governs the measure, integral and average. The
second density `v` weights the classical derivative **at the argument** in
the change integral. The two weights need not coincide.

We define change and measure by integrals. `GK.Partitions.tendsto_metaChange`
relates change to left-endpoint sums. The meta-integral and meta-average are
`u.integral` and `u.average` respectively.
`HasD` uses the actual punctured limit of meta-gradients and includes a local
smoothness condition as in Section 2.8, p. 18. `D` is the total
formula for computation.
`hasD_iff` connects them. The interval operators follow Mathlib's conventions
for oriented integrals, failed integrability and division by zero. For rates on
genuine intervals use strictly ordered endpoints.

## What this file proves

Notation: `u` and `v` are positive continuous weights. `u.mass a b` is the integral of `u`
over `[a, b]`; `change v f a b` is the integral of `v(t) f'(t)`; `gradient u v f a b` is their
quotient; `D u v f x = v(x) f'(x) / u(x)`. Precisely, `gradient u v f a b` is `change v f a b`
divided by `u.mass a b`.

* Derivative: if `f` is smooth near `a`, the gradients over shrinking intervals at `a` tend to
  `D u v f a` (`tendsto_gradient`, `hasD_iff`). The sum rule assumes both summands are
  differentiable at the point, the constant-multiple rule assumes the function is, and a
  constant function has `D = 0`.
* Calculus theorems: the average of `D f` over `[a, b]` is the gradient (`basic`); the weighted
  integral of `D f` is the change (`secondFTC`); for continuous `f`, the meta-derivative of
  `y |-> u.integral f a y` at an interior point `x` is `v x * f x` (`firstFTC`), and integrating
  `f / v` instead gives meta-derivative `f x` (`hasD_corrected_integral`).
* Mean value theorems, for `a < b`: a function continuous on `[a, b]` attains its `u`-average at an
  interior point (`exists_eq_average`), and a path smooth on `[a, b]` has a meta-derivative equal
  to its overall meta-gradient at some interior point (`mean_value`).
* Uniform functions `m * W + c`, with `W` the primitive of `u / v`: they are exactly the
  functions of constant meta-derivative (`hasD_constant_iff`), and `exp(W)` is a fixed point of
  `D` (`hasD_exp_W`).
* Change and gradient are linear for paths smooth on the interval, and changes add over adjacent
  intervals when the derivative is continuous on each. For a path smooth on the interval of a
  strictly increasing grid, the segment gradients averaged with their masses give the overall
  gradient; equal segment masses give the ordinary arithmetic mean when there is at least one
  segment (`gradient_partition`, `gradient_equal_mass_partition`).
* When the path matters, for a < b and smooth paths on [a,b], a constant `v` makes
  the change depend only on the endpoint values. For a second weight nonconstant
  on [a,b], some path starting and ending at zero has strictly positive gradient,
  and one can prescribe both endpoint values and the gradient together
  (`gradient_endpoint_iff`, `exists_prescribed_gradient`).

## Idea of the argument

Everything reduces to ordinary calculus of the two primitives `U(y) = integral of u` and
`C(y) = integral of v f'` from `a`. The gradient is the quotient `C(y)/U(y)`, the quotient of two
functions vanishing at `a` with derivatives `v(a) f'(a)` and `u(a) > 0`, so it tends to their
ratio (`tendsto_gradient`). For `firstFTC`, the ordinary
fundamental theorem gives the primitive derivative `u(x) f(x)`, its continuity gives the local
smoothness required by `HasD`, and multiplying by `v(x)/u(x)` gives `v(x) f(x)`. For `secondFTC`
the integrands agree because `u(x) * (v(x) f'(x) / u(x)) = v(x) f'(x)`.
The mean value theorem is Cauchy's applied to the primitives of `u f` and `u`.
The failure of path independence is an explicit computation: the primitive of
`v - mean(v)` returns to 0, and its change is the integral of `(v - mean(v))^2`.

## How the route compares with the literature

Statement. [Gro1981], p. 4, uses a continuous ordinary derivative for smoothness.
Section 2.4, p. 13, weights the increment of the path by `v` at the left argument.
Section 2.8, pp. 18-19, requires smoothness on a neighborhood, gives the formula
`v(x) f'(x) / u(x)`, characterizes constant derivative, and gives the exponential
of a primitive of `u/v` as a fixed point. Section 2.9, pp. 20-22, includes the
weighted average and its interior mean value. Section 2.10, pp. 23-24, gives the
Basic Theorem and discrete versions on arithmetic and equal-mass partitions.
Sections 2.11-2.12, pp. 24-25, recover the change and define the meta-integral as
mass times average. In classical terms the change
`integral of v(t) f'(t) dt` is the
Riemann-Stieltjes integral of `v` with respect to `f` when `f` is continuously differentiable
([WikiRiemannStieltjes2026], section on differentiable integrators), and the theorems here are
weighted versions of the fundamental theorem of calculus and of the mean value theorem for
integrals, the latter derived here from Cauchy's two-function theorem.
[WikiFTC2026] states the first and second parts of the fundamental theorem (it does not state
the average-of-derivative form `basic`), and [WikiMVT2026] (section on Cauchy's mean value
theorem) states Cauchy's theorem for two functions continuous on `[a, b]` and differentiable
inside. The equivalence between independence of the path and being a gradient is stated for
continuous fields on open sets of R^n in [WikiConservative2026] (section on path independence).

Route. For `exists_eq_average` we apply Cauchy's theorem to the primitives of `u f` and of `u`
([WikiMVT2026]); this gives a point strictly inside the interval without an extreme value
argument. We did not read a published proof of the weighted mean value theorem for integrals,
so we make no comparison for it. The path-dependence results (`gradient_endpoint_iff`,
`exists_prescribed_gradient`) are a one-variable statement about fixed endpoints and need no
derivative of `v`. Read in the plane, the change is the line integral of the vector field
`(0, v(t))` along the graph `(t, f(t))`, whose tangent `(1, f'(t))` has dot product `v(t) f'(t)`
with the field. We did not find this exact statement in the sources consulted, and we did not
derive it from [WikiConservative2026]. For `tendsto_gradient`, `firstFTC`, `secondFTC` and
`basic` the proofs are standard calculus arguments (the first part of the fundamental theorem
for the derivative of a primitive, a quotient of limits, and cancellation of `u > 0`); we did
not compare them with a written proof.

## References

* [Gro1981] Jane Grossman, "Meta-Calculus: Differential and Integral", first printing, July 1981.
* [WikiFTC2026] Wikipedia contributors, "Fundamental theorem of calculus", Wikipedia, 2026.
* [WikiMVT2026] Wikipedia contributors, "Mean value theorem", Wikipedia, 2026.
* [WikiRiemannStieltjes2026] Wikipedia contributors, "Riemann-Stieltjes integral", Wikipedia,
  2026.
* [WikiConservative2026] Wikipedia contributors, "Conservative vector field", Wikipedia, 2026.
-/

noncomputable section
open MeasureTheory Set Filter Topology

namespace GK.Meta

variable (u v : Weight) {f g : ℝ → ℝ} {a b x d : ℝ}

/-- §1.5. Smooth here means a classical derivative continuous on the specified set. -/
def SmoothOn (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  -- `f` has an ordinary derivative at each point of `s` (at endpoints, still a two-sided one)
  -- and `deriv f` is continuous on `s`
  (∀ t ∈ s, DifferentiableAt ℝ f t) ∧ ContinuousOn (deriv f) s

/-- Smooth at `x`: smooth on some open set containing `x`. This is the local smoothness
condition the definition of `HasD` carries. -/
def SmoothAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ s : Set ℝ, IsOpen s ∧ x ∈ s ∧ SmoothOn f s

/-- Smooth on a set that is a neighbourhood of `x` implies smooth at `x`: shrink the set to an
open subset around `x`. -/
theorem SmoothOn.smoothAt {s : Set ℝ} (h : SmoothOn f s) (hx : s ∈ 𝓝 x) :
    SmoothAt f x := by
  obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.mp hx
  exact ⟨t, ht, hxt, fun y hy => h.1 y (hts hy), h.2.mono hts⟩

/-- Smooth at `x` gives an ordinary derivative at `x`. -/
theorem SmoothAt.diff (h : SmoothAt f x) : DifferentiableAt ℝ f x := by
  obtain ⟨_, _, hx, hf⟩ := h
  exact hf.1 x hx

/-- §2.4. For smooth paths this is the integral of `v` with respect to `f`. -/
def change (v : Weight) (f : ℝ → ℝ) (a b : ℝ) : ℝ := v.integral (deriv f) a b

/-- §2.7, with meta-measure `u.mass a b` from §2.3. -/
def gradient (u v : Weight) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  change v f a b / u.mass a b

/-- Two-sided punctured limit and local condition `SmoothAt f a` (Section 2.8, p. 18). -/
def HasD (u v : Weight) (f : ℝ → ℝ) (d a : ℝ) : Prop :=
  SmoothAt f a ∧ Tendsto (gradient u v f a) (𝓝[≠] a) (𝓝 d)

/-- §2.8. For smooth functions this expression computes the limit in `HasD`. -/
def D (u v : Weight) (f : ℝ → ℝ) (a : ℝ) : ℝ := v a * deriv f a / u a

/-- `D u v f x` is Lean's `deriv f x` multiplied by the local weight ratio `v x / u x`. At a
differentiability point this scales the ordinary derivative; elsewhere `deriv` supplies 0. -/
theorem D_eq (f : ℝ → ℝ) (x : ℝ) : D u v f x = (v x / u x) * deriv f x :=
  (div_mul_eq_mul_div _ _ _).symm

/-- Taking the ratio of the two classical slopes of the primitives
cancels the common increment, giving the meta-gradient. If `f` is smooth at `a`, then the
gradient computed with oriented integrals from `a` to `y` (as a function of `y`, with `y != a`,
from either side) tends to `D u v f a`, that is, `v a * deriv f a / u a`. -/
theorem tendsto_gradient (hf : SmoothAt f a) :
    Tendsto (gradient u v f a) (𝓝[≠] a) (𝓝 (D u v f a)) := by
  -- smoothness gives an open set s around a where f' is continuous; so v f' is continuous there
  obtain ⟨s, hs, ha, h⟩ := hf
  have hcont := v.cont.continuousOn.mul h.2
  -- first fundamental theorem: the primitive y |-> integral from a to y of v f' has derivative
  -- v(a) f'(a) at a, since its integrand is continuous at a
  have hc : HasDerivAt (change v f a) (v a * deriv f a) a :=
    intervalIntegral.integral_hasDerivAt_right (f := fun y => v y * deriv f y)
      IntervalIntegrable.refl (hcont.stronglyMeasurableAtFilter hs a ha)
      (hcont.continuousAt (hs.mem_nhds ha))
  -- likewise the mass primitive has derivative u(a) > 0
  have hm : HasDerivAt (u.mass a) (u a) a :=
    (u.cont.integral_hasStrictDerivAt a a).hasDerivAt
  -- derivative = limit of slopes; the quotient of two convergent slopes tends to the quotient of the
  -- limits (denominator u(a) > 0). It remains to see that the quotient of slopes is the gradient
  refine ((hasDerivAt_iff_tendsto_slope.mp hc).div
    (hasDerivAt_iff_tendsto_slope.mp hm) (u.pos a).ne').congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with y hy
  -- both primitives vanish at a, so each slope is (value at y)/(y - a) and the common factor
  -- 1/(y - a) cancels, leaving change/mass
  have hne : y ≠ a := hy
  have hca : change v f a a = 0 := intervalIntegral.integral_same
  have hma : u.mass a a = 0 := intervalIntegral.integral_same
  rw [Pi.div_apply, slope_def_field, slope_def_field, hca, hma, sub_zero, sub_zero]
  exact div_div_div_cancel_right₀ (sub_ne_zero.mpr hne) _ _

/-- `d` is the meta-derivative of `f` at `a` exactly when `f` is smooth at `a` and `d` equals the
computational formula `D u v f a`. Limits are unique, which gives the forward direction. -/
theorem hasD_iff : HasD u v f d a ↔ SmoothAt f a ∧ D u v f a = d := by
  constructor
  · exact fun h => ⟨h.1, tendsto_nhds_unique (tendsto_gradient u v h.1) h.2⟩
  · rintro ⟨hf, rfl⟩
    exact ⟨hf, tendsto_gradient u v hf⟩

/-- A function smooth at `a` has meta-derivative `D u v f a` there. -/
theorem hasD (hf : SmoothAt f a) : HasD u v f (D u v f a) a :=
  ⟨hf, tendsto_gradient u v hf⟩

/-- A meta-derivative equal to `d` forces the computational formula `D u v f a` to equal `d`. -/
theorem HasD.value {u v : Weight} (h : HasD u v f d a) : D u v f a = d :=
  ((hasD_iff u v).mp h).2

/-- A meta-derivative is unique: the function `y |-> gradient u v f a y` has at most one real
limit as `y` tends to `a` with `y != a`. -/
theorem HasD.unique {u v : Weight} {e : ℝ} (hd : HasD u v f d a) (he : HasD u v f e a) :
    d = e := tendsto_nhds_unique hd.2 he.2

/-- Equal local weights recover the classical derivative: if `u x = v x` then the factor
`v x / u x` is 1, so `D u v f x` equals Lean's `deriv f x`; at a differentiability point this is
the ordinary derivative. -/
theorem D_of_eq (f : ℝ → ℝ) (h : u x = v x) : D u v f x = deriv f x := by
  rw [D_eq, h, div_self (v.pos x).ne', one_mul]

/-- `D` is additive at a point where both summands are differentiable. -/
theorem D_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D u v (fun t => f t + g t) x = D u v f x + D u v g x := by
  simp only [D, deriv_fun_add hf hg, mul_add, add_div]

/-- A constant factor comes out of `D` where `f` is differentiable. -/
theorem D_const_mul (k : ℝ) (hf : DifferentiableAt ℝ f x) :
    D u v (fun t => k * f t) x = k * D u v f x := by
  simp only [D, deriv_const_mul k hf]
  ring

/-- The meta-derivative of a constant function is 0. -/
@[simp] theorem D_const (c x : ℝ) : D u v (fun _ => c) x = 0 := by simp [D]

/-- If `f'` is continuous on `s`, so is `D u v f`: it is `v f' / u` with `u > 0` continuous. -/
theorem continuousOn_D {s : Set ℝ} (hf : ContinuousOn (deriv f) s) :
    ContinuousOn (D u v f) s :=
  (v.cont.continuousOn.mul hf).div u.cont.continuousOn (fun x _ => (u.pos x).ne')

/-- The mass of a nondegenerate interval is positive: integral of a positive continuous
function over `[a, b]` with `a < b`. -/
private theorem mass_pos (hab : a < b) : 0 < u.mass a b :=
  intervalIntegral.integral_pos hab u.cont.continuousOn (fun x _ => (u.pos x).le)
    ⟨a, left_mem_Icc.mpr hab.le, u.pos a⟩

/-- §2.12. The meta-integral equals the interval's measure times its meta-average. -/
theorem integral_eq_mass_mul_average (f : ℝ → ℝ) (hab : a < b) :
    u.integral f a b = u.mass a b * u.average f a b :=
  (mul_div_cancel₀ _ (mass_pos u hab).ne').symm

/-- §2.13. The second fundamental theorem in computational form.
The integrands agree pointwise even with totalized `deriv`. The `u`-weighted integral of
`D u v f` over `[a, b]` is the change `integral of v f'`: pointwise `u * (v f' / u) = v f'`
because `u > 0`. No smoothness is assumed, the totalized `deriv` being used on both sides. -/
theorem secondFTC (f : ℝ → ℝ) (a b : ℝ) :
    u.integral (D u v f) a b = change v f a b := by
  apply intervalIntegral.integral_congr
  intro t _
  exact mul_div_cancel₀ _ (u.pos t).ne'

/-- §2.10. The basic theorem of meta-calculus. -/
theorem basic (f : ℝ → ℝ) (a b : ℝ) :
    u.average (D u v f) a b = gradient u v f a b := by
  -- the `u`-average of `D u v f` over `[a, b]` is the gradient: both are the change divided by the
  -- mass, the weighted integral of `D` being the change by `secondFTC`
  rw [Weight.average, secondFTC, gradient]

/-- The second fundamental theorem with the derivative supplied as a limit: if `g y` is the
meta-derivative of `f` at every point of the closed interval between `a` and `b` (either order),
then the `u`-weighted integral of `g` from `a` to `b` is the change. Each `HasD` fixes the value
of `D`, so `g` may replace `D u v f` in the integral. -/
theorem secondFTC_of_hasD (h : ∀ y ∈ uIcc a b, HasD u v f (g y) y) :
    u.integral g a b = change v f a b := by
  rw [← secondFTC u v]
  apply intervalIntegral.integral_congr
  intro t ht
  exact congrArg (fun y => u t * y) (h t ht).value.symm

/-- Sections 2.10-11. If g gives the meta-derivative of f at every point of the closed interval
between a and b, then the u-average of g equals the overall meta-gradient. -/
theorem basic_of_hasD (h : ∀ y ∈ uIcc a b, HasD u v f (g y) y) :
    u.average g a b = gradient u v f a b := by
  -- the hypothesis covers the closed interval with endpoints `a` and `b` in either order; divide
  -- the integral identity of `secondFTC_of_hasD` by `u.mass a b` to get the gradient
  rw [Weight.average, secondFTC_of_hasD u v h, gradient]

/-- First fundamental theorem for the primitive from `a`, at an interior point `x` of `[a, b]`, of
a function continuous on `[a, b]`: its derivative there is `f x`. -/
private theorem primitive_hasDerivAt (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y => ∫ t in a..y, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- §2.13. Local first fundamental theorem, with an actual limit. The factor
`v x` survives differentiation of a meta-integral. For `f` continuous on `[a, b]` and `x`
strictly between `a` and `b`, the meta-derivative at `x` of `y |-> u.integral f a y` is
`v x * f x`. At a given interior point this recovers every continuous `f` exactly when
`v x = 1`; for an individual `f` it also recovers the value wherever `f x = 0`. -/
theorem firstFTC (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasD u v (u.integral f a) (v x * f x) x := by
  -- the primitive of u f has derivative u(y) f(y) at every interior y (first fundamental theorem),
  -- which is continuous on Ioo a b, so the primitive is smooth there; HasD then reduces to
  -- computing D: v x (u x f x)/u x = v x f x
  have hc := u.cont.continuousOn.mul hf
  have hder : ∀ y ∈ Ioo a b, HasDerivAt (u.integral f a) (u y * f y) y :=
    fun _ hy => primitive_hasDerivAt hc hy
  refine (hasD_iff u v).mpr ⟨⟨Ioo a b, isOpen_Ioo, hx, fun y hy =>
    (hder y hy).differentiableAt, (hc.mono Ioo_subset_Icc_self).congr
    (fun y hy => (hder y hy).deriv)⟩, ?_⟩
  rw [D, (hder x hx).deriv, div_eq_iff (u.pos x).ne']
  ring

/-- The computational form of `firstFTC`: for `f` continuous on `[a, b]` and `a < x < b`,
`D u v (u.integral f a) x = v x * f x`. -/
theorem D_integral (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    D u v (u.integral f a) x = v x * f x := (firstFTC u v hf hx).value

/-- To get a genuine right inverse for `D u v`, integrate `f / v`. For `f` continuous on `[a, b]`
and `x` strictly between `a` and `b`, the primitive `u.integral (f / v) a` has meta-derivative
`f x` at `x`, because the factor `v x` cancels the `1 / v x`. -/
theorem hasD_corrected_integral (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasD u v (u.integral (fun t => f t / v t) a) (f x) x := by
  -- f / v is continuous because v > 0 is continuous, so `firstFTC` applies to it; then v x (f x / v x) = f x
  have hq : ContinuousOn (fun t => f t / v t) (Icc a b) :=
    hf.div v.cont.continuousOn (fun y _ => (v.pos y).ne')
  simpa only [mul_div_cancel₀ _ (v.pos x).ne'] using firstFTC u v hq hx

/-! ### Mean value theorems (§§2.8–9) -/

/-- The primitive from `a` of a function continuous on `[a, b]` is continuous on `[a, b]`. -/
private theorem primitive_continuousOn (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun x => ∫ t in a..x, f t) (Icc a b) := by
  have hi : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab.le
  simpa only [uIcc_of_le hab.le] using
    (intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc)

/-- The meta-average is attained at a strictly interior point. For `a < b` and `f` continuous on
`[a, b]`, some `c` strictly between `a` and `b` has `f c` equal to the `u`-average of `f`. The proof
applies Cauchy's mean value theorem to the primitives of `u f` and of `u`. -/
theorem exists_eq_average (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    ∃ c ∈ Ioo a b, f c = u.average f a b := by
  -- Cauchy's mean value theorem for U(y) = integral of u f and m(y) = integral of u from a: some
  -- interior c has (U(b) - U(a)) m'(c) = (m(b) - m(a)) U'(c), with U' = u f and m' = u
  have hc := u.cont.continuousOn.mul hf
  obtain ⟨c, hcab, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (u.integral f a) (fun y => u y * f y) hab (primitive_continuousOn hab hc)
    (fun _ hy => primitive_hasDerivAt hc hy)
    (u.mass a) u.w (primitive_continuousOn hab u.cont.continuousOn)
    (fun _ hy => primitive_hasDerivAt u.cont.continuousOn hy)
  -- U(a) = m(a) = 0, so the identity says U(b) u(c) = m(b) u(c) f(c); divide by m(b) u(c) > 0
  have hma : u.mass a a = 0 := intervalIntegral.integral_same
  have hia : u.integral f a a = 0 := intervalIntegral.integral_same
  rw [hma, hia, sub_zero, sub_zero] at h
  refine ⟨c, hcab, (eq_div_iff (mass_pos u hab).ne').mpr ?_⟩
  apply mul_right_cancel₀ (u.pos c).ne'
  -- use the Cauchy relation to replace U(b) u(c) by m(b) (u(c) f(c)); the rest is associativity and
  -- commutativity of the product (`ring`)
  rw [← h]
  ring

/-- A smooth path has the overall meta-gradient as its instantaneous
meta-derivative at some strictly interior argument. For `a < b` and `f` smooth on `[a, b]`, some
`c` strictly between has a meta-derivative equal to `gradient u v f a b`. The proof applies
`exists_eq_average` to `D u v f`, which is continuous on `[a, b]`, and uses `basic` to read the
average of `D` as the gradient. -/
theorem mean_value (hab : a < b) (hf : SmoothOn f (Icc a b)) :
    ∃ c ∈ Ioo a b, HasD u v f (gradient u v f a b) c := by
  obtain ⟨c, hc, hd⟩ := exists_eq_average u hab (continuousOn_D u v hf.2)
  refine ⟨c, hc, (hasD_iff u v).mpr ⟨hf.smoothAt (Icc_mem_nhds hc.1 hc.2), ?_⟩⟩
  exact hd.trans (basic u v f a b)

/-! ### Uniform functions (§§2.5–8) -/

/-- The primitive `W` in §2.5. -/
def W (u v : Weight) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, u t / v t

/-- The meta-uniform functions `x |-> m * W x + c`: the functions whose meta-derivative is the
constant `m` (see `hasD_constant_iff`). -/
def uniform (u v : Weight) (m c : ℝ) (x : ℝ) : ℝ := m * W u v x + c

/-- The ratio `u / v` of two positive continuous weights is continuous. -/
theorem continuous_ratio : Continuous (fun x => u x / v x) :=
  u.cont.div v.cont (fun x => (v.pos x).ne')

/-- `W` has ordinary derivative `u x / v x` (first fundamental theorem, the integrand being
continuous). -/
theorem hasDerivAt_W (x : ℝ) : HasDerivAt (W u v) (u x / v x) x :=
  ((continuous_ratio u v).integral_hasStrictDerivAt 0 x).hasDerivAt

/-- A meta-uniform function has ordinary derivative `m * (u x / v x)`: constant multiple of `W`
plus a constant. -/
theorem hasDerivAt_uniform (m c x : ℝ) :
    HasDerivAt (uniform u v m c) (m * (u x / v x)) x :=
  ((hasDerivAt_W u v x).const_mul m).add_const c

/-- A meta-uniform function has meta-derivative `m` everywhere: `v (m u / v) / u = m`. -/
theorem D_uniform (m c x : ℝ) : D u v (uniform u v m c) x = m := by
  rw [D, (hasDerivAt_uniform u v m c x).deriv, div_eq_iff (u.pos x).ne',
    mul_left_comm, mul_div_cancel₀ _ (v.pos x).ne']

/-- The meta-uniform function with slope `m` has meta-derivative `m` at every point, with
the smoothness required by `HasD` (its ordinary derivative `m u / v` is continuous). -/
theorem hasD_uniform (m c x : ℝ) : HasD u v (uniform u v m c) m x := by
  refine (hasD_iff u v).mpr ⟨⟨univ, isOpen_univ, mem_univ x, fun y _ =>
    (hasDerivAt_uniform u v m c y).differentiableAt, ?_⟩, D_uniform u v m c x⟩
  exact (continuous_const.mul (continuous_ratio u v)).continuousOn.congr
    (fun y _ => (hasDerivAt_uniform u v m c y).deriv)

/-- The change of a meta-uniform function is `m` times the mass of the interval. -/
theorem change_uniform (m c a b : ℝ) :
    change v (uniform u v m c) a b = m * u.mass a b := by
  -- change = weighted integral of D by `secondFTC`; D = m is constant, so the integral is m times
  -- the integral of u
  rw [← secondFTC u v]
  simp only [Weight.integral, D_uniform, intervalIntegral.integral_mul_const, Weight.mass]
  exact mul_comm _ _

/-- For `a < b` the gradient of a meta-uniform function is `m`, since its change is `m` times the
positive mass. -/
theorem gradient_uniform (m c : ℝ) (hab : a < b) :
    gradient u v (uniform u v m c) a b = m := by
  rw [gradient, change_uniform, mul_div_cancel_right₀ _ (mass_pos u hab).ne']

/-- Equality of the meta-derivatives determines a differentiable function
once its value at a single point is fixed. Equal `D` means equal ordinary derivatives (cancel the
positive factor `v / u`), and two differentiable functions on the real line with equal derivatives
that agree at one point agree everywhere: the difference has zero derivative, hence is constant by
the mean value theorem. -/
theorem eq_of_D_eq (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h : ∀ y, D u v f y = D u v g y) (h0 : f a = g a) : f = g := by
  -- the real line is open and connected, so equal derivatives plus one common value force equality;
  -- equal D at t gives equal derivatives after multiplying by u t and cancelling v t (both
  -- weights are positive)
  apply (eqOn_univ _ _).mp
  refine isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ hf.differentiableOn
    hg.differentiableOn ?_ (mem_univ a) h0
  exact fun t _ => mul_left_cancel₀ (v.pos t).ne'
    ((div_left_inj' (u.pos t).ne').mp (h t))

/-- §2.8. The functions with constant meta-derivative are exactly
the meta-uniform ones. The intercept is forced by evaluation at zero. The constant `m` is
a meta-derivative of `f` at every point if and only if `f = uniform u v m (f 0)`. -/
theorem hasD_constant_iff (m : ℝ) :
    (∀ x, HasD u v f m x) ↔ f = uniform u v m (f 0) := by
  -- (=>) f is differentiable everywhere (HasD includes smoothness) with D = m, as is the uniform
  -- function, and both take the value f 0 at 0 (W 0 = 0); apply the uniqueness theorem
  -- (<=) a uniform function has meta-derivative m everywhere by `hasD_uniform`
  constructor
  · intro h
    refine eq_of_D_eq u v (fun x => (h x).1.diff)
      (fun x => (hasDerivAt_uniform u v m (f 0) x).differentiableAt)
      (fun x => (h x).value.trans (D_uniform u v m (f 0) x).symm) (a := 0) ?_
    simp [uniform, W]
  · intro h x
    exact h.symm ▸ hasD_uniform u v m (f 0) x

/-- §2.8. The ordinary exponential composed with `W` is a fixed point
of the meta-derivative: its meta-derivative at `x` is its own value `exp (W x)`. By the chain rule
its ordinary derivative is `exp (W x) * u x / v x`, which is continuous, and then
`v (exp W u / v) / u = exp W`. -/
theorem hasD_exp_W (x : ℝ) :
    HasD u v (fun t => Real.exp (W u v t)) (Real.exp (W u v x)) x := by
  -- W is continuous (it is differentiable everywhere), so exp W times u / v is continuous and the
  -- smoothness required by HasD holds; then compute D by the chain rule and cancel v and u
  have hw : Continuous (W u v) := continuous_iff_continuousAt.mpr
    (fun t => (hasDerivAt_W u v t).continuousAt)
  refine (hasD_iff u v).mpr ⟨⟨univ, isOpen_univ, mem_univ x, fun y _ =>
    (hasDerivAt_W u v y).exp.differentiableAt, ?_⟩, ?_⟩
  · exact (hw.rexp.mul (continuous_ratio u v)).continuousOn.congr
      (fun y _ => (hasDerivAt_W u v y).exp.deriv)
  · rw [D, (hasDerivAt_W u v x).exp.deriv, div_eq_iff (u.pos x).ne',
      mul_left_comm, mul_div_cancel₀ _ (v.pos x).ne']

/-! ### Linearity and discrete changes (§§2.4, 2.7 and 2.10) -/

/-- Change is additive over sums of functions smooth on the interval: the derivative of a sum is
the sum of derivatives and the integral of a sum is the sum of integrals (the integrands
are continuous). -/
theorem change_add (hf : SmoothOn f (uIcc a b)) (hg : SmoothOn g (uIcc a b)) :
    change v (fun x => f x + g x) a b = change v f a b + change v g a b := by
  unfold change Weight.integral
  rw [← intervalIntegral.integral_add
    (f := fun t => v.w t * deriv f t) (g := fun t => v.w t * deriv g t)
    (v.cont.continuousOn.mul hf.2).intervalIntegrable
    (v.cont.continuousOn.mul hg.2).intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [deriv_fun_add (hf.1 t ht) (hg.1 t ht), mul_add]

/-- A constant factor comes out of the change. -/
theorem change_const_mul (k : ℝ) (hf : SmoothOn f (uIcc a b)) :
    change v (fun x => k * f x) a b = k * change v f a b := by
  -- pull k out of the integral and use deriv (k f) = k deriv f pointwise
  unfold change Weight.integral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [deriv_const_mul k (hf.1 t ht), mul_left_comm]

/-- A constant path has zero change: its derivative is 0. -/
@[simp] theorem change_const (c a b : ℝ) : change v (fun _ => c) a b = 0 := by
  simp [change, Weight.integral]

/-- The gradient is additive over sums of smooth functions: `change_add` divided by the mass. -/
theorem gradient_add (hf : SmoothOn f (uIcc a b)) (hg : SmoothOn g (uIcc a b)) :
    gradient u v (fun x => f x + g x) a b = gradient u v f a b + gradient u v g a b := by
  rw [gradient, change_add v hf hg, add_div, gradient, gradient]

/-- A constant factor comes out of the gradient. -/
theorem gradient_const_mul (k : ℝ) (hf : SmoothOn f (uIcc a b)) :
    gradient u v (fun x => k * f x) a b = k * gradient u v f a b := by
  rw [gradient, change_const_mul v k hf, mul_div_assoc, gradient]

/-- Change is additive over adjacent intervals `[a, b]` and `[b, c]` when `f'` is continuous on
each: the integral of `v f'` splits at `b`. -/
theorem change_adjacent {c : ℝ} (h₁ : ContinuousOn (deriv f) (uIcc a b))
    (h₂ : ContinuousOn (deriv f) (uIcc b c)) :
    change v f a b + change v f b c = change v f a c :=
  intervalIntegral.integral_add_adjacent_intervals
    (v.cont.continuousOn.mul h₁).intervalIntegrable
    (v.cont.continuousOn.mul h₂).intervalIntegrable

/-- For *any* strictly increasing grid, the average of successive
meta-gradients weighted by the segment masses is the overall meta-gradient. The function must be
smooth on the interval spanned by the grid. The Lean identity also covers `n = 0` (no segments),
where both sides are 0 by the convention for division by zero. -/
theorem gradient_partition {p : ℕ → ℝ} {n : ℕ}
    (hp : StrictMonoOn p (Icc 0 n)) (hf : SmoothOn f (Icc (p 0) (p n))) :
    (∑ i ∈ Finset.range n, u.mass (p i) (p (i + 1)) * gradient u v f (p i) (p (i + 1))) /
      (∑ i ∈ Finset.range n, u.mass (p i) (p (i + 1))) = gradient u v f (p 0) (p n) := by
  -- masses add over the adjacent segments of the grid (the integral of u splits at each grid point);
  -- changes add the same way, using continuity of v f' on [p 0, p n] for integrability
  -- (grid points lie in the interval since p is increasing)
  have hsub (i : ℕ) (hi : i < n) : p i < p (i + 1) :=
    hp ⟨Nat.zero_le _, hi.le⟩ ⟨Nat.zero_le _, hi⟩ (Nat.lt_succ_self _)
  have hm : ∑ i ∈ Finset.range n, u.mass (p i) (p (i + 1)) = u.mass (p 0) (p n) :=
    intervalIntegral.sum_integral_adjacent_intervals (fun i _ => u.cont.intervalIntegrable _ _)
  have hc : ∑ i ∈ Finset.range n, change v f (p i) (p (i + 1)) = change v f (p 0) (p n) := by
    apply intervalIntegral.sum_integral_adjacent_intervals
    intro i hi
    have inner (k : ℕ) (hk : k ≤ n) : p k ∈ Icc (p 0) (p n) :=
      ⟨hp.monotoneOn ⟨le_rfl, Nat.zero_le _⟩ ⟨Nat.zero_le _, hk⟩ (Nat.zero_le _),
       hp.monotoneOn ⟨Nat.zero_le _, hk⟩ ⟨Nat.zero_le _, le_rfl⟩ hk⟩
    exact (v.cont.continuousOn.mul
      (hf.2.mono (uIcc_subset_Icc (inner i hi.le) (inner (i + 1) hi)))).intervalIntegrable
  -- for each segment, mass * (change/mass) = change since the mass is positive; the sum of the
  -- changes is the total change, and the sum of the masses is the total mass
  unfold gradient
  rw [hm, ← hc]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_div_cancel₀ _ (mass_pos u (hsub i (Finset.mem_range.mp hi))).ne'

/-- On a meta-partition all segment masses coincide, so the discrete
unweighted arithmetic mean of the gradients suffices. If the grid has `n > 0` segments, all with
the same positive `u`-mass `k`, the overall gradient is the ordinary mean of the segment
gradients; for `n = 0` the formula uses `0 / 0 = 0`. -/
theorem gradient_equal_mass_partition {p : ℕ → ℝ} {n : ℕ} {k : ℝ}
    (hp : StrictMonoOn p (Icc 0 n)) (hf : SmoothOn f (Icc (p 0) (p n)))
    (hk : 0 < k) (heq : ∀ i < n, u.mass (p i) (p (i + 1)) = k) :
    (∑ i ∈ Finset.range n, gradient u v f (p i) (p (i + 1))) / (n : ℝ) =
      gradient u v f (p 0) (p n) := by
  -- apply the partition identity; factor k out of numerator and denominator and cancel it using
  -- k > 0: (k sum g_i)/(k n) = (sum g_i)/n
  rw [← gradient_partition u v hp hf]
  have hn : (∑ i ∈ Finset.range n, u.mass (p i) (p (i + 1))) = k * (n : ℝ) := by
    rw [Finset.sum_congr rfl (fun i hi => heq i (Finset.mem_range.mp hi)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  rw [hn, ← mul_div_mul_left _ (n : ℝ) hk.ne', Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [heq i (Finset.mem_range.mp hi)]

/-! ### Exactly when does the path matter?

These consequences sharpen the endpoint comparison in §§2.4 and 2.7.
For a path smooth on the closed interval between the endpoints, a second weight equal
to k there gives change k times the endpoint difference. For a < b and a second
weight nonconstant on [a,b], a primitive of the centered weight has the same value
at both endpoints yet strictly positive meta-change.
Its change equals the integral of the squared centered weight. No derivative
of the weight is required.
-/

/-- If `f` is smooth on the interval and the second weight equals `k` there, the change is
`k (f b - f a)`: it depends only on the endpoint values, by the fundamental theorem of calculus
(`f'` is continuous, so integrable). -/
theorem change_of_constant {k : ℝ} (hv : ∀ t ∈ uIcc a b, v t = k)
    (hf : SmoothOn f (uIcc a b)) : change v f a b = k * (f b - f a) := by
  rw [← intervalIntegral.integral_deriv_eq_sub hf.1 hf.2.intervalIntegrable,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  exact congrArg (fun y => y * deriv f t) (hv t ht)

/-- For `v = 1` and `f` smooth on the interval, the change is the classical increment `f b - f a`. -/
theorem change_unit (hf : SmoothOn f (uIcc a b)) :
    change Weight.unit f a b = f b - f a := by
  simpa only [one_mul] using change_of_constant Weight.unit (k := 1) (fun _ _ => rfl) hf

/-- For `v = 1` and `f` smooth on the interval, the gradient is the classical increment divided by the mass. -/
theorem gradient_unit (hf : SmoothOn f (uIcc a b)) :
    gradient u Weight.unit f a b = (f b - f a) / u.mass a b := by
  rw [gradient, change_unit hf]

/-- A path with derivative equal to the centered second weight. -/
def centeredPath (v : Weight) (a b x : ℝ) : ℝ :=
  ∫ t in a..x, v t - v.mass a b / (b - a)

/-- The centered path has ordinary derivative `v x - mean`, where `mean = v.mass a b / (b - a)`
(first fundamental theorem, continuous integrand). For `a < b` the quotient is the ordinary average
of `v` on `[a, b]`; at `a = b` Lean gives the quotient the value 0. -/
theorem centeredPath_deriv (a b x : ℝ) :
    HasDerivAt (centeredPath v a b) (v x - v.mass a b / (b - a)) x :=
  ((v.cont.sub (continuous_const (y := v.mass a b / (b - a)))).integral_hasStrictDerivAt
    a x).hasDerivAt

/-- The centered path is smooth on every set: its derivative `v - mean` is continuous. -/
theorem centeredPath_smooth (a b : ℝ) (s : Set ℝ) : SmoothOn (centeredPath v a b) s :=
  ⟨fun t _ => (centeredPath_deriv v a b t).differentiableAt,
    (v.cont.sub continuous_const).continuousOn.congr
      (fun t _ => (centeredPath_deriv v a b t).deriv)⟩

/-- The centered path starts at 0. -/
@[simp] theorem centeredPath_left (a b : ℝ) : centeredPath v a b a = 0 :=
  intervalIntegral.integral_same

/-- The centered path returns to 0 at `b`: the integral of `v - mean` over `[a, b]` is the mass
minus `(b - a) * mean`, which is 0 by definition of the mean. -/
theorem centeredPath_right (hab : a < b) : centeredPath v a b b = 0 := by
  unfold centeredPath
  rw [intervalIntegral.integral_sub (v.cont.intervalIntegrable a b)
    (continuous_const.intervalIntegrable a b), intervalIntegral.integral_const,
    smul_eq_mul, mul_div_cancel₀ _ (sub_pos.mpr hab).ne']
  exact sub_self _

/-- The change of the centered path is the integral of the squared centered weight,
`integral of (v - mean)^2`. With `r = v - mean` and `k = mean`, the derivative is `r`, so the
change is the integral of `v r = r^2 + k r`, and the integral of `r` is 0. -/
theorem change_centeredPath (hab : a < b) :
    change v (centeredPath v a b) a b =
      ∫ t in a..b, (v t - v.mass a b / (b - a)) ^ 2 := by
  -- write v = r + k with r the centered weight; r is continuous and integrates to 0 on [a, b]
  let k := v.mass a b / (b - a)
  let r := fun t => v t - k
  have hr : Continuous r := v.cont.sub continuous_const
  have h0 : (∫ t in a..b, r t) = 0 := centeredPath_right v hab
  calc
    change v (centeredPath v a b) a b =
        ∫ t in a..b, (r t ^ 2 + k * r t) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [r, k]
      rw [(centeredPath_deriv v a b t).deriv]
      ring
    _ = ∫ t in a..b, r t ^ 2 := by
      rw [intervalIntegral.integral_add (f := fun t => r t ^ 2) (g := fun t => k * r t)
        ((hr.pow 2).intervalIntegrable a b)
        ((continuous_const.mul hr).intervalIntegrable a b),
        intervalIntegral.integral_const_mul, h0, mul_zero, add_zero]

/-- If `v` is not constant on `[a, b]`, the centered path (which starts and ends at 0) has
strictly positive gradient. Since `v` differs from its mean at some point, continuity makes
`(v - mean)^2` positive on a part of the interval of positive length, so the change is positive;
dividing by the positive mass gives a positive gradient. -/
theorem gradient_centeredPath_pos (hab : a < b)
    (hv : ¬∃ k, ∀ t ∈ Icc a b, v t = k) :
    0 < gradient u v (centeredPath v a b) a b := by
  -- v is not constant, in particular not equal to its mean at some t in [a, b]
  have hv' := (not_exists.mp hv) (v.mass a b / (b - a))
  obtain ⟨t, ht⟩ := not_forall.mp hv'
  obtain ⟨htab, hne⟩ := Classical.not_imp.mp ht
  refine div_pos ?_ (mass_pos u hab)
  rw [change_centeredPath v hab]
  exact intervalIntegral.integral_pos hab ((v.cont.sub continuous_const).pow 2).continuousOn
    (fun _ _ => sq_nonneg _) ⟨t, htab, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩

/-- An endpoint-only formula works for all smooth paths precisely when the
second weight is constant on this interval. The first weight is arbitrary. Stated: for `a < b`,
the property "every pair of smooth paths with the same endpoint values has the same gradient"
holds exactly when `v` is constant on `[a, b]`. -/
theorem gradient_endpoint_iff (hab : a < b) :
    (∀ f g, SmoothOn f (uIcc a b) → SmoothOn g (uIcc a b) →
      f a = g a → f b = g b → gradient u v f a b = gradient u v g a b) ↔
      ∃ k, ∀ t ∈ Icc a b, v t = k := by
  -- (=>) if v were not constant, compare the centered path with the zero path: same endpoint
  -- values (both 0) but gradient positive against 0, contradicting the hypothesis
  -- (<=) if v is constant k, the change is k (f b - f a) by `change_of_constant`, so equal endpoint
  -- values give equal change and equal gradient
  constructor
  · intro he
    by_contra hv
    have hzero : SmoothOn (fun _ => 0) (uIcc a b) :=
      ⟨fun _ _ => differentiableAt_const _, by
        simp only [show deriv (fun _ : ℝ => (0 : ℝ)) = (fun _ => 0) by
          funext y; exact deriv_const y (0 : ℝ)]
        exact continuousOn_const⟩
    have h := he _ _ (centeredPath_smooth v a b _) hzero
      (centeredPath_left v a b) (centeredPath_right v hab)
    apply (gradient_centeredPath_pos u v hab hv).ne'
    exact h.trans (by simp [gradient])
  · rintro ⟨k, hk⟩ f g hf hg ha hb
    rw [← uIcc_of_le hab.le] at hk
    rw [gradient, gradient, change_of_constant v hk hf, change_of_constant v hk hg, ha, hb]

/-- A sum of functions smooth on `s` is smooth on `s`. -/
theorem SmoothOn.add {s : Set ℝ} (hf : SmoothOn f s) (hg : SmoothOn g s) :
    SmoothOn (fun y => f y + g y) s :=
  ⟨fun y hy => (hf.1 y hy).add (hg.1 y hy), (hf.2.add hg.2).congr
    (fun y hy => deriv_add (hf.1 y hy) (hg.1 y hy))⟩

/-- A constant multiple of a function smooth on `s` is smooth on `s`. -/
theorem SmoothOn.const_mul {s : Set ℝ} (k : ℝ) (hf : SmoothOn f s) :
    SmoothOn (fun y => k * f y) s :=
  ⟨fun y hy => (hf.1 y hy).const_mul k, (continuousOn_const.mul hf.2).congr
    (fun y hy => deriv_const_mul k (hf.1 y hy))⟩

/-- More strongly, for a nonconstant second weight, both endpoint values
and the meta-gradient can be prescribed independently. Add an appropriate
multiple of the centered path to the ordinary affine interpolant. For `a < b` and `v` not constant
on `[a, b]`, and any real numbers `y`, `z`, `rate`, some smooth `f` has `f a = y`, `f b = z` and
gradient `rate`. -/
theorem exists_prescribed_gradient (hab : a < b) (hv : ¬∃ k, ∀ t ∈ Icc a b, v t = k)
    (y z rate : ℝ) :
    ∃ f, SmoothOn f (uIcc a b) ∧ f a = y ∧ f b = z ∧ gradient u v f a b = rate := by
  -- the ordinary straight line through (a, y) and (b, z) is smooth; the centered path vanishes at
  -- both ends, so adding any multiple k of it keeps the endpoint values; the gradient is linear,
  -- so k = (rate - gradient of line) / (gradient of centered path), which is defined because that
  -- gradient is positive
  let slope := (z - y) / (b - a)
  let line := fun t : ℝ => slope * (t - a) + y
  have hd (t : ℝ) : HasDerivAt line slope t := by
    simpa only [mul_one] using
      ((((hasDerivAt_id' t).sub_const a).const_mul slope).add_const y)
  have hline : SmoothOn line (uIcc a b) :=
    ⟨fun t _ => (hd t).differentiableAt,
      (continuousOn_const (c := slope)).congr (fun t _ => (hd t).deriv)⟩
  have hloop := centeredPath_smooth v a b (uIcc a b)
  have hpos := gradient_centeredPath_pos u v hab hv
  let k := (rate - gradient u v line a b) / gradient u v (centeredPath v a b) a b
  refine ⟨_, hline.add (hloop.const_mul k), ?_, ?_, ?_⟩
  · simp [line]
  · simp only [line, slope, centeredPath_right v hab, mul_zero, add_zero,
      div_mul_cancel₀ _ (sub_pos.mpr hab).ne', sub_add_cancel]
  · rw [gradient_add u v hline (hloop.const_mul k), gradient_const_mul u v k hloop]
    unfold k
    rw [div_mul_cancel₀ _ hpos.ne', add_sub_cancel]

end GK.Meta
