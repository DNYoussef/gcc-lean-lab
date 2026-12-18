import GKRelatives.Volterra

/-!
# Positive real multiplicative calculus

Use the ordinary real variable and strictly positive values. The defining
ratio limit gives exactly the geometric derivative of Grossman and Katz.
Tagged products of powers converge to the geometric integral. The Volterra
generator for this integral is the logarithm of the integrand.

The application at the end concerns deterministic growth under continuous
relative rates. It makes no statistical or physical assumptions.

What is proved, in plain words. For a function f from the reals to the positive reals, the star
derivative at x is a strictly positive limit d of (f(x+h)/f(x))^(1/h) as nonzero h tends to 0
(`HasStarDerivAt`). It exists with value d exactly when log f has ordinary derivative log d at x
(`hasStarDerivAt_iff_log`), which is the same as f' = f log d; then d = exp(f'/f). From this the usual
rules follow: constants, product, quotient, constant power, chain rule, variable exponent, and a rule
for an ordinary sum (a weighted geometric mean of the two star derivatives). The star integral is exp of
the ordinary integral of log f (`starIntegral`). We prove multiplicativity over adjacent intervals (for
continuous log f), both fundamental theorems, integration by parts, and the convergence of tagged
products of powers f(tau_i)^(s_(i+1) - s_i) on grids from a to b, with tags in their cells, when log f
is continuous and the largest cell width tends to 0 (`tagged_limit`),
with an explicit error estimate (`tagged_error`). For growth, `trajectory` is the initial level
times the star integral of the growth factor r. For a <= b, `reconstruct` says that if f and log r
are continuous on [a, b] and f has star derivative r on (a, b), then f(b) is the trajectory from
f(a) at time b. `trajectory_stability` says that if both log growth rates are continuous and differ by
at most eps on [a, b], the log ratio of the two trajectories at time b, relative to the log ratio of the
starting levels, moves by at most eps times (b - a).

Idea of the argument. Take logarithms. Each expression in the ratio limit becomes a difference
quotient of log f, and each tagged product becomes a Riemann sum of log f; exp, continuous with
continuous inverse log, carries the results back. The integral identities use ordinary interval
integration, and uniform continuity of log f on [a, b] controls the Riemann-sum error in
`tagged_limit`. For `reconstruct`, the formula f' = f log r lets us apply the endpoint theorem for
the linear equation Y' = (log r) Y, imported from `GK.Volterra`.

Known results and routes. The definition, the formula f* = exp(f'/f) for positive f, and the product
and quotient rules are in [BashirovRiza2011], Sect. 2 (Eq. 1) and Sect. 4 (b), (c); that paper
says the rules follow directly from the definition. Its chain, power and variable-exponent rules are
stated only for complex functions, as inclusions of branch values, with a single-valued power rule
for natural-number exponents. The real formulas used here, including the variable-exponent rule
(f^u)* = (f*)^u f^(u'), are listed in [FuentesEtAl2024], Proposition 2.3 (item 4 for the variable
exponent, item 5 for the chain rule, item 6 for the sum rule `HasStarDerivAt.add_real`), which defers
the proofs to earlier papers. The geometric integral as exp of the integral of log f, the second
fundamental theorem (the product of f* over [a, b] is f(b)/f(a)) and the integral of a constant
c, which is c^(b-a), are on [WikiProductIntegral2026] (sections Type II, Geometric integral and
Basic results); [FuentesEtAl2024] has the same integral formula (Proposition 2.5) and a
multiplicative integration by parts (Proposition 2.6, item 4). As printed there it reads: the
star integral of (f*)^phi equals
f(b)^phi(b)/f(a)^phi(a) times the inverse of the star integral of f^(phi'). With phi = u,
phi' = v and f* = g that is `by_parts`. The Riemann-style definition by tagged products of powers
appears in [BashirovRiza2011], Sect. 5 for line integrals, and in [WikiProductIntegral2026]. The link
with Volterra's product integral for a scalar coefficient is in [Slavik2007], Example 2.5.6. We read
statements: [FuentesEtAl2024] defers the cited proofs. We compared the statements available in the
sources consulted and did not compare published proof routes.
We did not find the uniqueness result `reconstruct` or the stability estimate
`trajectory_stability` stated in the sources consulted. Caution: both are the ordinary linear
equation f' = (log r) f read through log f (uniqueness of solutions, and an elementary bound on
the integral of the rate difference), so they are standard facts in that form. [FuentesEtAl2024]
credits Grossman and Katz with introducing the multiplicative derivative ([GrossmanKatz1972],
Sect. 2.3 for the geometric derivative; the book was not opened for this file).

References
* [GrossmanKatz1972] M. Grossman and R. Katz, "Non-Newtonian Calculus", Lee Press, Pigeon Cove,
  Massachusetts, 1972 (first edition), isbn:0912938013 (as listed by the authors for later
  printings; the geometric derivative exp(f'/f) as recorded for an earlier file; not reopened).
* [BashirovRiza2011] A. Bashirov and M. Riza, "Complex Multiplicative Calculus", 2011,
  arXiv:1103.1462 (HTML version: Sections 1 to 4 and the start of Section 5 read verbatim).
* [FuentesEtAl2024] E. Fuentes, L. E. Garza and F. Velazquez C., "On multiplicative Jacobi
  polynomials and function approximation through multiplicative series", 2024, arXiv:2410.01009
  (Section 2 read).
* [WikiProductIntegral2026] Wikipedia contributors, "Product integral", Wikipedia, 2026 (sections on
  the commutative case, Type II geometric integral and Basic results, read).
* [Slavik2007] A. Slavik, "Product Integration, Its History and Applications", Matfyzpress,
  Prague, 2007, isbn:80-7378-006-2 (Sect. 2.1 and Example 2.5.6 read).
-/

noncomputable section
open Filter Set Topology MeasureTheory
namespace GK.Bashirov

variable {f g : ℝ → Pos} {d e : Pos} {a b c x : ℝ}

/-! ## Multiplicative differentiation -/

/-- The star derivative is a two-sided limit through nonzero increments.
Both the observed value and the proposed limit are strictly positive. The function is defined
on all of the reals with positive values, so the quotient and its power make sense for every
small h. The limit d is the multiplicative analogue of a slope: in logs, the ratio limit gives the
ordinary first-order slope log d of log f. -/
def HasStarDerivAt (f : ℝ → Pos) (d : Pos) (x : ℝ) : Prop :=
  Tendsto (fun h : ℝ => ((f (x+h)).val / (f x).val) ^ h⁻¹) (𝓝[≠] 0) (𝓝 d.val)

/-- Linearization in logarithmic coordinates, in both directions. The star derivative is d
exactly when log f has ordinary derivative log d. The log of the quotient raised to 1/h is the
slope of log f over the step h, and log and exp are continuous inverse bijections between the
positive reals and the reals, so a limit of the one is a limit of the other. -/
theorem hasStarDerivAt_iff_log :
    HasStarDerivAt f d x ↔
      HasDerivAt (fun t => Real.log (f t).val) (Real.log d.val) x := by
  -- Write the ordinary derivative of log f as the limit of its slopes over nonzero steps h.
  rw [HasStarDerivAt, hasDerivAt_iff_tendsto_slope_zero]
  constructor
  · intro h
    -- (Star derivative implies derivative of log f.) Take logs of the limit; log is continuous at
    -- d > 0, so the limit passes through it. The log of (ratio)^(1/h) is (1/h) times the log of
    -- the ratio, which is the slope (log f(x+h) - log f(x))/h of log f.
    simpa only [Real.log_rpow (div_pos (f _).property (f x).property),
      Real.log_div (f _).property.ne' (f x).property.ne', smul_eq_mul] using h.log d.property.ne'
  · intro h
    -- (Derivative of log f implies star derivative.) Apply exp, continuous, to the slopes of log f:
    -- they tend to exp (log d) = d. Termwise, exp of the slope is the ratio to the power 1/h,
    -- since a^b = exp (b log a) and the log of a quotient is a difference of logs.
    have hl := h.rexp
    rw [Real.exp_log d.property] at hl
    apply hl.congr
    intro t
    rw [Real.rpow_def_of_pos (div_pos (f _).property (f x).property),
      Real.log_div (f _).property.ne' (f x).property.ne', smul_eq_mul, mul_comm]

/-- The star derivative is the Grossman-Katz derivative from the classical to the geometric
scale: the `HasD` statement says log f has derivative log d, which is `hasStarDerivAt_iff_log`. -/
theorem hasStarDerivAt_iff_gk :
    HasStarDerivAt f d x ↔ HasD classical geometric f d x :=
  hasStarDerivAt_iff_log

/-- The star derivative is d exactly when f itself has ordinary derivative f(x) * log d. Chain
rule for f = exp (log f), and for log f, as in `geometric_hasD_iff`. -/
theorem hasStarDerivAt_iff_classical :
    HasStarDerivAt f d x ↔ HasDerivAt (fun t => (f t).val) ((f x).val * Real.log d.val) x :=
  hasStarDerivAt_iff_gk.trans geometric_hasD_iff

/-- Usual computational formula exp(f'/f). If f has ordinary derivative v at x, its star
derivative is exp (v / f(x)): the exponential of the logarithmic derivative. Hypothesis: f
is positive valued and differentiable at x. -/
theorem of_hasDerivAt {v : ℝ} (hf : HasDerivAt (fun t => (f t).val) v x) :
    HasStarDerivAt f (geometric (v / (f x).val)) x :=
  hasStarDerivAt_iff_gk.mpr (hasD_geometric hf)

/-- The star derivative is unique. Along nonzero increments tending to zero, for example h = 1/n,
the real sequence has only one limit, so the two positive candidate values agree as reals and hence
as elements of `Pos`. -/
theorem HasStarDerivAt.unique (h : HasStarDerivAt f d x) (k : HasStarDerivAt f e x) : d = e :=
  Subtype.ext (tendsto_nhds_unique h k)

/-- If the star derivative exists, the total function `D` returns it, since `D` is the
ordinary derivative of log f, encoded, and that derivative exists. -/
theorem HasStarDerivAt.value (h : HasStarDerivAt f d x) :
    D classical geometric f x = d :=
  (hasStarDerivAt_iff_gk.mp h).D_eq

/-- A constant function has star derivative 1 (that is, `geometric 0`, since exp 0 = 1). The
log of a constant is constant, with derivative 0. -/
theorem const (d : Pos) (x : ℝ) : HasStarDerivAt (fun _ => d) (geometric 0) x :=
  hasStarDerivAt_iff_gk.mpr (hasD_const classical geometric d x)

/-- GK addition in the geometric scale is ordinary multiplication. Product rule (fg)* = f* g*:
the star derivative of a pointwise product is the product of the star derivatives. In logs a product
is a sum, and derivatives of sums add. -/
theorem HasStarDerivAt.mul (h : HasStarDerivAt f d x) (k : HasStarDerivAt g e x) :
    HasStarDerivAt (fun t => add geometric (f t) (g t)) (add geometric d e) x :=
  hasStarDerivAt_iff_gk.mpr (geo_hasD_mul (hasStarDerivAt_iff_gk.mp h)
    (hasStarDerivAt_iff_gk.mp k))

/-- Quotient rule (f/g)* = f*/g*, the same way: the log of a quotient is a difference. -/
theorem HasStarDerivAt.div (h : HasStarDerivAt f d x) (k : HasStarDerivAt g e x) :
    HasStarDerivAt (fun t => sub geometric (f t) (g t)) (sub geometric d e) x :=
  hasStarDerivAt_iff_gk.mpr
    ((hasStarDerivAt_iff_gk.mp h).sub (hasStarDerivAt_iff_gk.mp k))

/-- Constant power rule (f^r)* = (f*)^r for a real exponent r: in logs, multiplying by r. -/
theorem HasStarDerivAt.rpow (h : HasStarDerivAt f d x) (r : ℝ) :
    HasStarDerivAt (fun t => raise (f t) r) (raise d r) x :=
  hasStarDerivAt_iff_gk.mpr (geo_hasD_pow (hasStarDerivAt_iff_gk.mp h) r)

/-- Chain rule (f o u)* = d^v. If u has ordinary derivative v at x and f has star derivative d at
u(x), then f composed with u has star derivative d^v at x. In logs it is the ordinary chain rule for
log f composed with u: the derivative of log (f (u x)) is v * log d. -/
theorem HasStarDerivAt.comp {u : ℝ → ℝ} {v : ℝ} (h : HasStarDerivAt f d (u x))
    (hu : HasDerivAt u v x) : HasStarDerivAt (f ∘ u) (raise d v) x := by
  apply hasStarDerivAt_iff_log.mpr
  -- In logs: log (f o u) = (log f) o u, and log (d^v) = v log d. The ordinary chain rule for log f
  -- (derivative log d at u x) composed with u (derivative v) gives exactly that.
  simpa only [Function.comp_def, raise, Real.log_rpow d.property, mul_comm] using
    (hasStarDerivAt_iff_log.mp h).comp x hu

/-- Product rule for a variable exponent, (f^u)* = (f*)^u f^(u'). -/
theorem HasStarDerivAt.rpow_fun {u : ℝ → ℝ} {v : ℝ} (h : HasStarDerivAt f d x)
    (hu : HasDerivAt u v x) :
    HasStarDerivAt (fun t => raise (f t) (u t))
      (add geometric (raise d (u x)) (raise (f x) v)) x := by
  apply hasStarDerivAt_iff_log.mpr
  -- In logs: log (f^u) = u log f. The claimed derivative has log equal to u(x) log d + v log f(x),
  -- since log of a geometric sum is a sum of logs and log of a power is the exponent times the log.
  simp only [add, geometric_apply, geometric_symm, Real.log_exp,
    raise, Real.log_rpow (f _).property, Real.log_rpow d.property]
  -- The ordinary product rule gives v * log f(x) + u(x) * log d; swap the summands of the goal to
  -- match that order.
  rw [add_comm]
  exact hu.mul (hasStarDerivAt_iff_log.mp h)

/-- The star derivative of an ordinary sum is a weighted geometric mean of star derivatives. If f and g are
positive with star derivatives d and e at x, then f + g has star derivative d^w e^(1-w) with weights
w = f(x)/(f(x)+g(x)) and 1 - w = g(x)/(f(x)+g(x)). In logs: the logarithmic derivative
(f'+g')/(f+g) is the average of f'/f and g'/g with weights f/(f+g) and g/(f+g). -/
theorem HasStarDerivAt.add_real (h : HasStarDerivAt f d x) (k : HasStarDerivAt g e x) :
    HasStarDerivAt (fun t => ⟨(f t).val + (g t).val, add_pos (f t).property (g t).property⟩)
      (add geometric (raise d ((f x).val / ((f x).val + (g x).val)))
        (raise e ((g x).val / ((f x).val + (g x).val)))) x := by
  -- Use the classical form: f' = f log d and g' = g log e. Unfold the log of the weighted mean
  -- as w log d + (1-w) log e.
  apply hasStarDerivAt_iff_classical.mpr
  simp only [add, geometric_apply, geometric_symm, Real.log_exp,
    raise, Real.log_rpow d.property, Real.log_rpow e.property]
  -- The sum has ordinary derivative f log d + g log e (sum rule). It remains to show this equals
  -- (f + g) times the log of the weighted mean.
  apply ((hasStarDerivAt_iff_classical.mp h).add (hasStarDerivAt_iff_classical.mp k)).congr_deriv
  have hne := (add_pos (f x).property (g x).property).ne'
  -- Write S = f(x) + g(x) > 0. Clearing the common denominator S reduces
  -- S * ((f(x)/S) * log d + (g(x)/S) * log e) to f(x) * log d + g(x) * log e, which is the
  -- derivative found above.
  field_simp

/-! ## Multiplicative integration -/

/-- As with Lean's integral, use theorems with explicit integrability hypotheses
to recover the analytic interpretation of this total function. The star integral of f from a to b
is exp of the ordinary integral of log f. If log f is not interval integrable, Lean assigns the
integral the default value 0, so the star integral is 1 by convention. -/
def starIntegral (f : ℝ → Pos) (a b : ℝ) : Pos := integral classical geometric f a b

/-- The value of the star integral, by definition: exp of the integral of log f. -/
theorem starIntegral_eq_exp (f : ℝ → Pos) (a b : ℝ) :
    (starIntegral f a b).val = Real.exp (∫ t in a..b, Real.log (f t).val) := rfl

/-- The log of the star integral is the ordinary integral of log f, since log undoes exp. -/
theorem log_starIntegral (f : ℝ → Pos) (a b : ℝ) :
    Real.log (starIntegral f a b).val = ∫ t in a..b, Real.log (f t).val :=
  Real.log_exp _

/-- Suppose a <= b and log f is continuous on [a, b]. For the equation Y' = (log f) * Y with
Y(a) = 1, the propagator is the value Y(b), written `Volterra.productIntegral`. The scalar formula
`scalar_log` in `GKRelatives.Volterra` makes it exp of the integral of log f, which is the star
integral. See [Slavik2007], Example 2.5.6. -/
theorem starIntegral_eq_volterra (hab : a ≤ b) (hf : ContOn classical geometric f a b) :
    (starIntegral f a b).val = Volterra.productIntegral (fun t => Real.log (f t).val) a b :=
  (Volterra.scalar_log hab hf).symm

/-- The star integral of a constant d over [a, b] is d^(b-a). The integral of the constant log d is
(b-a) log d, and exp ((b-a) log d) = d^(b-a) for positive d. -/
theorem starIntegral_const (d : Pos) (a b : ℝ) :
    (starIntegral (fun _ => d) a b).val = d.val ^ (b-a) := by
  -- Integrate the constant log d over [a, b], then rewrite exp (log d * (b-a)) as a real power.
  rw [starIntegral_eq_exp, intervalIntegral.integral_const, smul_eq_mul,
    Real.rpow_def_of_pos d.property, mul_comm]

/-- The star integral over [a, b] times the one over [b, c] is the one over [a, c], when log f is
continuous between each pair of endpoints (either order). The ordinary integrals of log f add. -/
theorem starIntegral_adjacent (hf : ContOn classical geometric f a b)
    (hg : ContOn classical geometric f b c) :
    (starIntegral f a b).val * (starIntegral f b c).val = (starIntegral f a c).val := by
  -- A product of exponentials is exp of the sum, and the ordinary integrals over adjacent
  -- intervals add; continuity gives the integrability needed.
  rw [starIntegral, starIntegral, starIntegral, ← geo_add, integral_adjacent hf.integrable hg.integrable]

/-- First fundamental theorem: if log f is continuous on [a, b], the star integral from a to x,
as a function of x, has star derivative f(x) at every interior point x. In logs it is the
ordinary theorem that the integral of a continuous function has the integrand as derivative. -/
theorem firstFTC (hf : ContOn classical geometric f a b) (hx : x ∈ Ioo a b) :
    HasStarDerivAt (starIntegral f a) (f x) x :=
  hasStarDerivAt_iff_gk.mpr (firstFTC_interior (c := x) hf hx.1 hx.2)

/-- Second fundamental theorem: if f has star derivative g(t) at every point between a and b,
including both endpoints, and log g is interval integrable there, the oriented star integral of g from
a to b is f(b)/f(a); either endpoint order is allowed. In logs: the integral of the derivative of log f
is log f(b) - log f(a); exponentiate. The hypotheses are stronger at the endpoints than the usual real
statement, which needs only continuity there. -/
theorem secondFTC (hd : ∀ t ∈ uIcc a b, HasStarDerivAt f (g t) t)
    (hi : IntegrableOnScale classical geometric g a b) :
    (starIntegral g a b).val = (f b).val / (f a).val := by
  -- The hypothesis, read as derivative data in the GK form on the closed interval.
  have h : HasDOn classical geometric f g a b :=
    fun t ht => hasStarDerivAt_iff_gk.mp (hd t ht)
  -- Apply the general theorem: the integral is the generated difference f b - f a, which in the
  -- geometric scale is the quotient.
  rw [starIntegral, GK.secondFTC h hi, geo_sub]

/-- If log f and log g are interval integrable, so is the log of the product f g, because it is
their sum. -/
theorem integrable_mul (h₁ : IntegrableOnScale classical geometric f a b)
    (h₂ : IntegrableOnScale classical geometric g a b) :
    IntegrableOnScale classical geometric (fun t => add geometric (f t) (g t)) a b := by
  -- The coordinate function of the product is the sum of the two coordinate functions.
  have he : coord classical geometric (fun t => add geometric (f t) (g t)) =
      fun t => coord classical geometric f t + coord classical geometric g t := by
    funext t
    simp only [coord, add, Equiv.symm_apply_apply]
  rw [IntegrableOnScale, he]
  exact IntervalIntegrable.add h₁ h₂

/-- Integration by parts, in multiplicative form. The two factors on the left
come from differentiating the base and the exponent respectively. Assume f has star derivative g(t)
and u has ordinary derivative v(t) at every point between a and b, including the endpoints, and that
log(g^u) and log(f^v) are interval integrable. All star integrals are oriented from a to b. Then
(star integral of g^u) * (star integral of f^v) = f(b)^u(b) / f(a)^u(a). Proof: by the variable
exponent rule (f^u)* = g^u f^v, so the product of the two integrands has star antiderivative f^u,
and the second fundamental theorem evaluates it. -/
theorem by_parts {u v : ℝ → ℝ}
    (hf : ∀ t ∈ uIcc a b, HasStarDerivAt f (g t) t)
    (hu : ∀ t ∈ uIcc a b, HasDerivAt u (v t) t)
    (h₁ : IntegrableOnScale classical geometric (fun t => raise (g t) (u t)) a b)
    (h₂ : IntegrableOnScale classical geometric (fun t => raise (f t) (v t)) a b) :
    (starIntegral (fun t => raise (g t) (u t)) a b).val *
      (starIntegral (fun t => raise (f t) (v t)) a b).val =
      (f b).val ^ u b / (f a).val ^ u a := by
  -- The log of the product of the two integrands is interval integrable, being the sum of two
  -- interval-integrable logs.
  have hi := integrable_mul h₁ h₂
  unfold starIntegral
  -- The product of the two star integrals is the star integral of the product of the integrands.
  rw [← geo_integral_mul h₁ h₂]
  -- The integrand g^u f^v is the star derivative of f^u (variable exponent rule), so the second
  -- fundamental theorem gives f(b)^u(b) / f(a)^u(a).
  exact secondFTC (f := fun t => raise (f t) (u t))
    (fun t ht => (hf t ht).rpow_fun (hu t ht)) hi

/-! ## Tagged products and a multiplicative error estimate -/

/-- This is a product of powers, distinct from Volterra's Euler approximant. For a cell of width w
and tag tau the factor is f(tau)^w = exp(w * log f(tau)), whereas Volterra's Euler factor for the
coefficient log f is 1 + w * log f(tau). For a grid s with tags tau_i in the cells, the product over
cells of f(tau_i)^(s_(i+1) - s_i) is the Riemann-type product of [WikiProductIntegral2026]. -/
def taggedProduct (f : ℝ → Pos) (s τ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (f (τ i)).val ^ (s (i+1) - s i)

/-- A tagged product is positive: each factor is a positive number raised to a real power. -/
theorem taggedProduct_pos (f : ℝ → Pos) (s τ : ℕ → ℝ) (n : ℕ) :
    0 < taggedProduct f s τ n :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (f (τ i)).property _

/-- The log of a tagged product is the sum of log f(tau_i) times the signed widths s(i+1) - s(i):
the log of a product is the sum of the logs, and the log of a power is the exponent times the log.
For an increasing grid with tags in their cells this is a Riemann sum of log f. -/
theorem log_taggedProduct (f : ℝ → Pos) (s τ : ℕ → ℝ) (n : ℕ) :
    Real.log (taggedProduct f s τ n) =
      ∑ i ∈ Finset.range n, (s (i+1)-s i) * Real.log (f (τ i)).val := by
  unfold taggedProduct
  -- Log of a product of positive factors is the sum of the logs.
  rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (f (τ i)).property _).ne')]
  exact Finset.sum_congr rfl fun i _ => Real.log_rpow (f (τ i)).property _

/-- If each log sample is accurate within η on its cell, the product is
accurate within eta times elapsed time in log coordinates. Hypotheses: log f is continuous on
[a, b], s is a grid from a to b with n cells, and |log f(tau_i) - log f(t)| <= eta whenever t lies in
the i-th cell. Conclusion: |log (tagged product) - log (star integral)| <= eta (b - a). Proof: the
integral of log f over [a, b] is the sum of its integrals over the cells; on each cell the Riemann
term and the integral differ by at most eta times the cell width; the widths add up to b - a. -/
theorem tagged_error {η : ℝ} {n : ℕ} {s τ : ℕ → ℝ}
    (hf : ContinuousOn (fun t => Real.log (f t).val) (Icc a b))
    (hs : Partitions.IsGrid a b n s)
    (hη : ∀ i < n, ∀ t ∈ Icc (s i) (s (i+1)),
      |Real.log (f (τ i)).val - Real.log (f t).val| ≤ η) :
    |Real.log (taggedProduct f s τ n) - Real.log (starIntegral f a b).val| ≤ η * (b-a) := by
  -- Split the integral over [a, b] along the grid into integrals over the cells.
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals
    (a := s) (n := n) (fun _ hi => hs.integrable hf hi)
  rw [hs.start, hs.finish] at hsplit
  -- Both logs are now sums over cells; subtract them cell by cell.
  rw [log_taggedProduct, log_starIntegral, ← hsplit, ← Finset.sum_sub_distrib]
  -- Triangle inequality for a finite sum: the absolute value of the sum is at most the sum of the
  -- absolute values.
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  -- The right side is a sum over cells too, because the cell widths telescope to s n - s 0 = b - a.
  have hsum : η * (b-a) = ∑ i ∈ Finset.range n, η * (s (i+1)-s i) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub, hs.start, hs.finish]
  rw [hsum]
  refine Finset.sum_le_sum ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hle := hs.mono (Nat.le_succ i) hi'
  -- On one cell, the Riemann term (width times log f(tau_i)) is the integral of that constant, so
  -- the difference is the integral over the cell of log f(tau_i) - log f(t). Its absolute value is
  -- at most the integral of the absolute difference, which is at most eta times the cell width.
  rw [← smul_eq_mul, ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub intervalIntegrable_const (hs.integrable hf hi'),
    ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hle)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Real.norm_eq_abs]
  exact hη i hi' t (Ioc_subset_Icc_self (uIoc_of_le hle ▸ ht))

/-- Arbitrary tagged grids with vanishing mesh recover the star integral. If log f is continuous
on [a, b] (a <= b), each S n (for n > 0) is a nondecreasing grid of n cells from a to b with tags
in their cells, and the largest cell width tends to 0, the tagged products tend to the star integral.
Proof: the logs converge by `tagged_error` and uniform continuity, and exp is continuous. -/
theorem tagged_limit (hab : a ≤ b) (hf : ContOn classical geometric f a b)
    {S T : ℕ → ℕ → ℝ} (hs : ∀ n > 0, Partitions.IsGrid a b n (S n))
    (ht : ∀ n > 0, Volterra.IsTagged (S n) (T n) n) (hm : Partitions.VanishingMesh S) :
    Tendsto (fun n => taggedProduct f (S n) (T n) n) atTop (𝓝 (starIntegral f a b).val) := by
  -- Read the continuity hypothesis as continuity of log f on the closed interval [a, b].
  change ContinuousOn (fun t => Real.log (f t).val) (uIcc a b) at hf
  rw [uIcc_of_le hab] at hf
  have h : Tendsto (fun n => Real.log (taggedProduct f (S n) (T n) n)) atTop
      (𝓝 (Real.log (starIntegral f a b).val)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hw := sub_nonneg.mpr hab
    -- Choose the accuracy eta so that eta (b - a) < eps; the +1 keeps the denominator positive when
    -- a = b. `positivity` shows eta > 0, using eps > 0 and b - a >= 0.
    let η := ε / (b-a+1)
    have hη : 0 < η := by unfold η; positivity
    -- A continuous function on a closed bounded interval is uniformly continuous (Heine-Cantor):
    -- there is delta such that points of [a, b] closer than delta have log f values closer than eta.
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
    -- For all large n the grid has n > 0 and every cell is narrower than delta.
    filter_upwards [eventually_gt_atTop 0, hm δ hδ] with n hn hnδ
    rw [Real.dist_eq]
    -- Apply the error estimate: it needs the cellwise bound (first goal), and gives eta (b - a).
    refine lt_of_le_of_lt (tagged_error hf (hs n hn) (η := η) ?_) ?_
    -- Cellwise bound: the tag and any other point of the cell lie in [a, b]. Both lie between
    -- s i and s (i+1), so their difference in either order is at most s (i+1) - s i < delta;
    -- `linarith` checks both inequalities of |tau_i - t| < delta. Uniform continuity then bounds
    -- the difference of their log f values by eta.
    · intro i hi t ht'
      have hi' := ht n hn i hi
      rw [← Real.dist_eq]
      apply le_of_lt
      apply huc _ ((hs n hn).cell hi hi') _ ((hs n hn).cell hi ht')
      rw [Real.dist_eq, abs_lt]
      have hd := hnδ i hi
      constructor <;> linarith [hi'.1, hi'.2, ht'.1, ht'.2]
    -- The error is at most eta * (b - a). Since eta * (b - a + 1) = eps, this bound is eps - eta,
    -- which `linarith` checks is strictly below eps because eta > 0.
    · have he : η * (b-a+1) = ε := div_mul_cancel₀ _ (by positivity)
      linarith
  -- Apply the continuous function exp to the limit. Both the tagged products and the star integral
  -- are positive, so exp undoes log on both sides.
  simpa only [Real.exp_log (taggedProduct_pos _ _ _ _),
    Real.exp_log (starIntegral f a b).property] using h.rexp

/-! ## Application to multiplicative growth and rate uncertainty -/

/-- Predicted trajectory from a positive initial level and a time-varying
multiplicative growth factor. Where log r is continuous, the ordinary relative rate is log r. The value
at time t is the initial level y times the star integral of r from a to t, that is y * exp (integral of
log r). -/
def trajectory (y : Pos) (r : ℝ → Pos) (a t : ℝ) : Pos :=
  add geometric y (starIntegral r a t)

/-- The trajectory in plain terms: y * exp (integral of the relative rate log r from a to t). A
geometric sum is a product, and the star integral is exp of the integral of log r. -/
theorem trajectory_eq (y : Pos) (r : ℝ → Pos) (a t : ℝ) :
    (trajectory y r a t).val = y.val * Real.exp (∫ s in a..t, Real.log (r s).val) :=
  geo_add _ _

/-- At the start time the trajectory is the initial level: the integral over an empty interval
is 0, and exp 0 = 1. -/
@[simp] theorem trajectory_start (y : Pos) (r : ℝ → Pos) (a : ℝ) : trajectory y r a a = y := by
  apply Subtype.ext
  simp [trajectory_eq]

/-- A constant growth factor r gives y * r^(t-a), by the star integral of a constant. As t
increases this grows for r > 1, stays constant for r = 1 and decays for 0 < r < 1. -/
theorem trajectory_const (y r : Pos) (a t : ℝ) :
    (trajectory y (fun _ => r) a t).val = y.val * r.val ^ (t-a) := by
  rw [trajectory, geo_add, starIntegral_const]

/-- If log r is continuous on [a, b], the trajectory has star derivative r at every interior
time: its growth factor is r. The constant y has star derivative 1, the star integral has star
derivative r (first fundamental theorem), and the product rule combines them. -/
theorem trajectory_deriv (y : Pos) {r : ℝ → Pos} (hr : ContOn classical geometric r a b)
    (hx : x ∈ Ioo a b) : HasStarDerivAt (trajectory y r a) (r x) x := by
  have h := (const y x).mul (firstFTC hr hx)
  -- Unfold the geometric sum: adding the coordinate 0 changes nothing, leaving r x.
  simpa only [add, Equiv.symm_apply_apply, zero_add, Equiv.apply_symm_apply] using h

/-- A positive trajectory is specified by its value at the start and
its star derivative on the interior. Endpoints require continuity only. Hypotheses: a <= b, the
log growth factor log r is continuous on [a, b], f is positive and continuous on [a, b], and f has
star derivative r(t) at every interior time t. Conclusion: f(b) is the value at b of the
trajectory with initial level f(a). Proof: in the ordinary form f' = (log r) f, so f solves a
linear equation whose solutions are the propagator times the initial value (`GK.Volterra`);
and for a scalar the propagator is the star integral. -/
theorem reconstruct {r : ℝ → Pos} (hab : a ≤ b) (hr : ContOn classical geometric r a b)
    (hf : ContinuousOn (fun t => (f t).val) (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasStarDerivAt f (r t) t) :
    f b = trajectory (f a) r a b := by
  -- f is a solution of Y' = A Y with A = log r: continuous on [a, b], and on the interior
  -- f' = f * log r, which is the ordinary form of the star derivative (`hasStarDerivAt_iff_classical`).
  have hY : Volterra.IsSolution (fun t => Real.log (r t).val) a b (fun t => (f t).val) := by
    refine ⟨hf, fun t ht => ?_⟩
    rw [mul_comm]
    exact hasStarDerivAt_iff_classical.mp (hd t ht)
  -- The coefficient log r is continuous on the closed interval [a, b] (as an interval, a <= b).
  have hA : ContinuousOn (fun t => Real.log (r t).val) (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact hr
  -- Compare values. The trajectory at b is f(a) times the star integral, which is the propagator
  -- (`starIntegral_eq_volterra`); the solution at b is the propagator times f(a) (`endpoint`).
  apply Subtype.ext
  rw [trajectory, geo_add, starIntegral_eq_volterra hab hr, mul_comm]
  exact (hY.endpoint hab hA).symm

/-- Time-varying rates with a uniform discrepancy ε in log coordinates
cause at most eps times elapsed time of additional log separation. Hypotheses: a <= b, the log rates
of r and q continuous on [a, b], and |log r(t) - log q(t)| <= eps for t in [a, b] (pointwise). Then the
log of the ratio of the two trajectories differs from the log of the ratio of the starting levels by at most
eps (b - a): the accumulated change in the log ratio of the two levels is at most eps times the
elapsed time, with no exponential amplification. Proof: the two logs of trajectories are log y plus an
integral of log r, and log z plus an integral of log q; the starting terms cancel, and the integral of
the difference of rates is bounded by its largest size times the length. -/
theorem trajectory_stability (y z : Pos) {r q : ℝ → Pos} {ε : ℝ}
    (hab : a ≤ b) (hr : ContOn classical geometric r a b) (hq : ContOn classical geometric q a b)
    (hε : ∀ t ∈ Icc a b, |Real.log (r t).val - Real.log (q t).val| ≤ ε) :
    |Real.log ((trajectory y r a b).val / (trajectory z q a b).val) -
      Real.log (y.val / z.val)| ≤ ε * (b-a) := by
  -- Expand: log of the ratio is a difference of logs, and each trajectory is the level times
  -- exp of an integral, so its log is log level + integral. The starting levels' logs then cancel,
  -- leaving the integral of log r minus the integral of log q.
  rw [Real.log_div (trajectory y r a b).property.ne' (trajectory z q a b).property.ne',
    Real.log_div y.property.ne' z.property.ne', trajectory_eq, trajectory_eq,
    Real.log_mul y.property.ne' (Real.exp_pos _).ne',
    Real.log_mul z.property.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
    add_sub_add_comm, add_sub_cancel_left]
  -- Both log rates are integrable (they are continuous on the interval).
  have hi : IntervalIntegrable (fun t => Real.log (r t).val) volume a b := hr.integrable
  have hj : IntervalIntegrable (fun t => Real.log (q t).val) volume a b := hq.integrable
  -- Combine the two integrals into one integral of the difference, then bound its size by the
  -- largest size of the integrand (at most eps) times the length b - a.
  rw [← intervalIntegral.integral_sub hi hj, ← Real.norm_eq_abs,
    ← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Real.norm_eq_abs]
  exact hε t (Ioc_subset_Icc_self (uIoc_of_le hab ▸ ht))

end GK.Bashirov
