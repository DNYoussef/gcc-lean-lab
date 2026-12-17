import GrossmanKatz.Transport

/-! # Geometric, anageometric and bigeometric systems
See Non-Newtonian Calculus, chapters 2–4, and chapter 2 in each of
The First Nonlinear System and Bigeometric Calculus. The 1972 "geometric"
calculus and the later "exponential" calculus use the same pair of scales.

## What this file proves

A "scale" is a bijection from the real line to the values of a chosen type (`Scale`). The calculus in
`GrossmanKatz.Base` takes one scale `alpha` for the input and one scale `beta` for the output and
differentiates the ordinary real function `t |-> beta^{-1}(f(alpha t))`. This file specialises that
general calculus to the three pairs built from the identity scale `classical` and the exponential
scale `geometric` on the positive reals:

* input classical, output geometric: the geometric (multiplicative) calculus. A positive function f
  differentiable at x has derivative exp(f'(x)/f(x)), the exponential of the logarithmic derivative.
* input geometric, output classical: the anageometric calculus. A real function differentiable at
  x > 0 has derivative x f'(x).
* input geometric, output geometric: the bigeometric calculus. A positive function differentiable at
  x > 0 has derivative exp(x f'(x)/f(x)), the exponential of the elasticity of f. Elasticity is the
  instantaneous ratio of relative output change to relative input change, the derivative of
  log(f(exp t)) at t = log x. For f(x) = x^2 it is 2 at every x > 0, although a 10 percent rise in x
  gives a 21 percent rise in f.

Geometric addition is ordinary multiplication and geometric scalar multiplication is a real power,
so the sum, constant-multiple, integral and average rules of the general calculus become the
product rule "derivative of a product is the product of derivatives", the power rule for constant
exponents, and so on. The geometric integral of f is exp of the ordinary integral of log f.

## Idea of the argument

Coordinates turn the calculus operations into familiar real operations. For geometric output, use
the identities and continuity of exp and log. For geometric input, use t = log x and the chain
rule or integral substitution to move between the two input variables (`log_input_iff`,
`log_input_integral`; both fix the input scale to `geometric` and allow any output scale).

## How the route compares with the literature

Statement. Grossman and Katz state the geometric derivative exp(f'/f) in Sect. 2.3 (p. 12) of
[GrossmanKatz1972], the anageometric derivative a f'(a) in Sect. 3.3 (p. 19), the anageometric
integral as a Stieltjes integral with respect to ln in Sect. 3.6 (p. 22), and the bigeometric
derivative exp(a f'(a)/f(a)) in Sect. 4.3 (pp. 26-27), where they call it the resiliency. Chapter 6
of the same book uses one generator for inputs and one for outputs. Sect. 6.8 (pp. 44-45) describes
using classical calculus on t |-> beta^{-1}(f(alpha(t))) and mapping the real results back, and
Sect. 6.10 (pp. 47-48) takes the identity or the exponential for each generator, giving four
scale pairs. In [Grossman1979] (chapter 2, Sect. 2.11) and [Grossman1983] (chapter 2, Sect. 2.11)
each operator is related to the classical one through exp and ln. Both [BoruahHazarika2016a]
(Sections 5.1-5.2) and [RizaEminaga2014] (Section 2.1) give the bigeometric derivative formula;
[BoruahHazarika2016a, Section 6.1] identifies its exponent as the elasticity and calls the
exponential the resiliency. For the integral, [Slavik2007, Section 2.1] traces product integration
to Volterra, and Example 2.5.6 gives exp(integral of A) for the scalar product integral of
1 + A dt. Substituting A = log f gives the same value, exp(integral of log f), under the hypotheses
of that result. [BashirovEtAl2008] is listed as a bibliographic reference only.

Route. [GrossmanKatz1972] states each calculus separately in chapters 2 to 4 and then gives the
general system in chapter 6; this file follows the same plan in the opposite order, general
calculus first (`GrossmanKatz.Base`) and the three special cases here. The book prints no proofs
(its preface leaves them to the reader), so there is no published proof in it to compare with:
the Lean proofs supply arguments for statements the book leaves to the reader. Two papers prove
the bigeometric derivative rules for that one calculus. [BoruahHazarika2016a, Section 5.2] takes the
logarithm of the defining limit and uses L'Hopital's rule to reach exp(x f'/f); the factor x comes
from differentiating f(hx) with respect to h. Section 5.3 gets the product and quotient rules from
classical differentiation of the exponent. [RizaEminaga2014, Section 2.1] gives the defining limit
and the formula; its Appendix A uses the formula exp(x (ln F)') and ordinary differentiation rules.
Lean obtains the bigeometric formula by the chain rule through the input exponential and the output
logarithm: `log_input_iff` supplies the input factor x, and `bigeometric_hasD_iff` supplies 1/f(x)
by differentiating through the output logarithm. The product and constant-power rules come from
`HasD.add` and `HasD.const_mul`, the sum and constant-multiple rules for arbitrary scales. This is
a variant of the published route, with the same exponent. No published proof of the geometric
derivative rules or of the integral formulas was read for this comparison.

Scope. Use `HasD` to state that a derivative exists. `D` returns a value even where the derivative
does not exist, so a value of `D` alone does not establish differentiability. All differentiation
and integration here use real coordinates. The geometric scale has strictly positive values,
both when used for inputs and when used for outputs.

## References

* [GrossmanKatz1972] M. Grossman and R. Katz, "Non-Newtonian Calculus", Lee Press, Pigeon Cove,
  Massachusetts, 1972 (original publication year), isbn:0912938013.
* [Grossman1979] M. Grossman, "The First Nonlinear System of Differential and Integral Calculus",
  1979, isbn:0977117006.
* [Grossman1983] M. Grossman, "Bigeometric Calculus: A System with a Scale-Free Derivative",
  1983, isbn:0977117030.
* [BashirovEtAl2008] A. E. Bashirov, E. M. Kurpinar and A. Ozyapici, "Multiplicative calculus and
  its applications", J. Math. Anal. Appl. 337 (2008) 36-48, doi:10.1016/j.jmaa.2007.03.081
  (not read).
* [BoruahHazarika2016a] K. Boruah and B. Hazarika, "Bigeometric Calculus and its applications",
  arXiv:1608.08088 (2016).
* [RizaEminaga2014] M. Riza and B. Eminaga, "Bigeometric Calculus and Runge Kutta Method",
  arXiv:1402.2877 (2014).
* [Slavik2007] A. Slavik, "Product Integration, Its History and Applications", Matfyzpress,
  Prague, 2007, isbn:80-7378-006-2.
-/
noncomputable section
open Set Filter Topology MeasureTheory
namespace GK
variable {A B : Type*} {α : Scale A} {β : Scale B}

/-- Restrict an ordinary function to strictly positive arguments. This lets a real function be fed
to a calculus whose input scale is `geometric`, whose inputs are positive numbers. -/
def onPos (f : ℝ → B) (x : Pos) := f x.val

/-- Extend `f : Pos -> B` to real inputs. The extension agrees with `f` on positive inputs, uses
f(|x|) at negative inputs, and uses f(1) at zero (Mathlib's `Real.log` ignores the sign and
sends 0 to 0). The recovery lemmas below use only positive inputs. -/
def realExtension (f : Pos → B) (x : ℝ) := f (geometric (Real.log x))

/-- Restricting the extension recovers `f`, because exp and log undo each other on positive
inputs. -/
@[simp] theorem onPos_realExtension (f : Pos → B) : onPos (realExtension f) = f := by
  funext x
  exact congrArg f (geometric.apply_symm_apply x)

/-- Pointwise form of `onPos_realExtension`. -/
@[simp] theorem realExtension_val (f : Pos → B) (x : Pos) : realExtension f x.val = f x :=
  congrArg f (geometric.apply_symm_apply x)

/-- Extending the restriction of a real function to the positive axis recovers the function at every
x > 0, because exp (log x) = x there. -/
theorem realExtension_onPos (f : ℝ → B) (x : ℝ) (hx : 0 < x) :
    realExtension (onPos f) x = f x := by simp [realExtension, onPos, Real.exp_log hx]

/-- Geometric addition is multiplication. Scalar multiplication becomes a real power.
`raise x c` is x to the power c, obtained by multiplying the coordinate log x by c and
exponentiating. -/
def raise (x : Pos) (c : ℝ) : Pos := ⟨x.val ^ c, Real.rpow_pos_of_pos x.property _⟩

/-- Raising to the power c is geometric scalar multiplication by `geometric c` (which is exp c).
Geometric multiplication of x by y is x ^ (log y), so multiplying by exp c gives x ^ c. -/
theorem raise_eq (x : Pos) (c : ℝ) : raise x c = mul geometric (geometric c) x := by
  apply Subtype.ext
  -- both sides are positive reals: x^c = exp (log x * c) by the definition of a real power, and the
  -- geometric product unfolds to exp (c * log x); the two agree by commutativity of multiplication
  simp [raise, mul, Real.rpow_def_of_pos x.property, mul_comm]

/-- Closed form of the geometric difference quotient with input scale alpha. For distinct a and b,
raise f(b)/f(a) to the reciprocal of the difference of their input coordinates. At a = b, Lean's
inverse-of-zero convention gives the value 1. It is the multiplicative analogue of "change in f
divided by change in x". -/
theorem geo_gradient (α : Scale A) (f : A → Pos) (a b : A) :
    (gradient α geometric f a b).val =
      ((f b).val / (f a).val) ^ (α.symm b - α.symm a)⁻¹ := by
  -- expand the power as exp (log (base) * exponent); positivity lets us rewrite
  -- log (f(b) / f(a)) as log f(b) - log f(a); multiplying by the reciprocal then matches the
  -- quotient in `gradient`
  rw [Real.rpow_def_of_pos (div_pos (f b).property (f a).property),
    Real.log_div (f b).property.ne' (f a).property.ne']
  simp [gradient, div_eq_mul_inv]

/-- The geometric difference quotient of a geometric sum (a product) is the product of the two
difference quotients. This is the quotient-level form of the product rule. -/
theorem geo_gradient_mul (α : Scale A) (f g : A → Pos) (a b : A) :
    (gradient α geometric (fun x => add geometric (f x) (g x)) a b).val =
      (gradient α geometric f a b).val * (gradient α geometric g a b).val := by
  -- combine the two exponentials on the right using exp (u + v) = exp u * exp v; the exponents
  -- agree by distributing the common reciprocal of the input coordinate difference across the two
  -- log differences (ring checks this identity)
  simp only [gradient, add, Equiv.symm_apply_apply, geometric_apply]
  rw [← Real.exp_add]
  congr 1; ring

/-- The geometric limit equals d exactly when the positive values f(alpha t) tend to d.val as t
approaches alpha^{-1} a through other points (the filter is punctured, so the value at a itself is
irrelevant). The forward direction uses continuity of exp, and the reverse uses continuity of log
at d > 0. -/
theorem geo_limit_iff {f : A → Pos} {a : A} {d : Pos} :
    TendsTo α geometric f a d ↔
    Tendsto (fun t => (f (α t)).val) (𝓝[≠] (α.symm a)) (𝓝 d.val) := by
  constructor
  · intro h
    -- the log of the values tends to log d; apply the continuous function exp to both sides and
    -- use exp (log y) = y for y > 0 to get the values themselves
    have ht := Real.continuous_exp.continuousAt.tendsto.comp
      (show Tendsto (coord α geometric f) _ (𝓝 (geometric.symm d)) from h)
    simpa [Function.comp_def, coord, Real.exp_log d.property,
      Real.exp_log (f _).property] using ht
  -- conversely, log is continuous at the positive number d.val, so the logs tend to log d
  · intro h; exact h.log d.property.ne'

/-- Geometric derivative (classical input, positive output) in classical terms: f has geometric
derivative d at a exactly when the real function t |-> f(t).val has ordinary derivative
f(a) * log d at a. If either side holds, the ordinary derivative of log f at a is log d.
Apply the chain rule to f = exp (log f) in one direction and to log f in the other. -/
theorem geometric_hasD_iff {f : ℝ → Pos} {a : ℝ} {d : Pos} :
    HasD classical geometric f d a ↔
      HasDerivAt (fun t => (f t).val) ((f a).val * Real.log d.val) a := by
  constructor
  · intro h
    -- f = exp (log f), so by the chain rule its derivative is exp (log f(a)) * (log f)'(a)
    simpa [coord_def, Real.exp_log (f _).property] using HasDerivAt.exp h
  · intro h
    -- log f has derivative f'(a) / f(a) = (f(a) * log d) / f(a) = log d, by the chain rule for log
    simpa [mul_div_cancel_left₀ _ (f a).property.ne'] using h.log (f a).property.ne'

/-- If a positive function has ordinary derivative s at a, its geometric derivative there is
exp (s / f(a)): the exponential of the logarithmic derivative f'/f
(Sect. 2.3 of [GrossmanKatz1972]). -/
theorem hasD_geometric {f : ℝ → Pos} {a s : ℝ}
    (h : HasDerivAt (fun t => (f t).val) s a) :
    HasD classical geometric f (geometric (s / (f a).val)) a := by
  -- after `geometric_hasD_iff`, simplify the required slope at a: log (exp (s / f(a))) = s / f(a),
  -- and multiplying by the positive f(a) gives s; the resulting derivative statement is `h`
  rw [geometric_hasD_iff, geometric_apply, Real.log_exp, mul_div_cancel₀ _ (f a).property.ne']
  exact h

/-- Differentiating in log input coordinates, for an arbitrary output scale. Set
g(t) = beta^{-1}(f(exp t)). A derivative value d on the output scale means g'(log a) = beta^{-1}(d).
For x > 0, g(log x) = beta^{-1}(f(x)), so the ordinary derivative of x |-> beta^{-1}(f(x)) at x = a
is beta^{-1}(d) / a. Composing with exp gives the converse. -/
theorem log_input_iff {f : ℝ → B} {a : Pos} {d : B} :
    HasD geometric β (onPos f) d a ↔
    HasDerivAt (fun x => β.symm (f x)) (β.symm d / a.val) a.val := by
  constructor
  · intro h
    -- the coordinate function g(t) = beta^{-1} f(exp t) satisfies g(log x) = beta^{-1} f(x) for
    -- x > 0; compose g with log, whose derivative is 1/x, and apply the chain rule
    have h' := HasDerivAt.comp_of_eq a.val h (Real.hasDerivAt_log a.property.ne') rfl
    rw [div_eq_mul_inv]
    -- the composite agrees with x |-> beta^{-1} f(x) on a neighbourhood of a (all x > 0), and
    -- having a derivative depends only on values near the point
    apply h'.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds a.property] with t ht
    simp [Function.comp_def, coord, onPos, Real.exp_log (show 0 < t from ht)]
  · intro h
    -- conversely compose x |-> beta^{-1} f(x) with exp, whose derivative at log a is a, again by
    -- the chain rule; this is exactly the coordinate function g
    have h' := h.comp_of_eq (Real.log a.val) (Real.hasDerivAt_exp _) (Real.exp_log a.property).symm
    -- the derivative is (beta^{-1}(d) / a) * a = beta^{-1}(d), since a is nonzero
    rw [Real.exp_log a.property, div_mul_cancel₀ _ a.property.ne'] at h'
    exact h'

/-- Anageometric derivative: if f is real-valued with ordinary derivative s at a > 0, then its
derivative from the geometric input scale to the classical output scale is a * s, that is
x f'(x). This is the derivative with respect to log x (Sect. 3.3 of [GrossmanKatz1972]). -/
theorem hasD_anageometric {f : ℝ → ℝ} {a : Pos} {s : ℝ} (h : HasDerivAt f s a.val) :
    HasD geometric classical (onPos f) (a.val * s) a := by
  -- with the identity output scale, `log_input_iff` asks for the ordinary derivative of f at a
  -- with slope (a s) / a; since a > 0 this slope simplifies to s, as in `h`
  rw [log_input_iff, classical_symm, mul_div_cancel_left₀ _ a.property.ne']
  exact h

/-- Existence and the exact classical derivative recovered from a bigeometric derivative: d is the
bigeometric derivative of f at a > 0 exactly when f has ordinary derivative f(a) * (log d / a)
there. -/
theorem bigeometric_hasD_iff {f : ℝ → Pos} {a d : Pos} :
    HasD geometric geometric (onPos f) d a ↔
      HasDerivAt (fun t => (f t).val) ((f a.val).val * (Real.log d.val / a.val)) a.val := by
  -- first move to the log-input form: log f has derivative log d / a with respect to x
  rw [log_input_iff]
  constructor
  -- f = exp (log f), so the chain rule through exp gives f' = f(a) * (log d / a)
  · intro h; simpa [Real.exp_log (f _).property] using h.exp
  -- conversely the chain rule through log gives (log f)' = f'/f(a) = log d / a
  · intro h
    simpa [mul_div_cancel_left₀ _ (f a.val).property.ne'] using h.log (f a.val).property.ne'

/-- Resiliency is the exponential of elasticity. If a > 0 and the positive-valued function f has
ordinary derivative s at a, its bigeometric derivative there is exp (a * s / f(a)). The exponent
is the elasticity a f'(a) / f(a), the derivative of log (f (exp t)) at t = log a
(Sect. 4.3 of [GrossmanKatz1972]). -/
theorem hasD_bigeometric {f : ℝ → Pos} {a : Pos} {s : ℝ}
    (h : HasDerivAt (fun t => (f t).val) s a.val) :
    HasD geometric geometric (onPos f) (geometric (a.val * s / (f a.val).val)) a := by
  rw [bigeometric_hasD_iff, geometric_apply, Real.log_exp]
  apply h.congr_deriv
  -- remaining identity: f(a) * ((a s / f(a)) / a) = s, true because a and f(a) are nonzero
  -- (field_simp clears the denominators and closes the goal; ring is kept as a fallback, never run)
  have ha := a.property.ne'
  have hf := (f a.val).property.ne'
  field_simp <;> ring

/-- For a positive-valued function with ordinary derivative s at a > 0, the logarithm of its
bigeometric derivative is the elasticity a * s / f(a). -/
theorem bigeometric_elasticity {f : ℝ → Pos} {a : Pos} {s : ℝ}
    (h : HasDerivAt (fun t => (f t).val) s a.val) :
    Real.log (D geometric geometric (onPos f) a).val = a.val * s / (f a.val).val := by
  -- `D` equals the certified derivative value; then log (exp y) = y
  rw [(hasD_bigeometric h).D_eq, geometric_apply, Real.log_exp]

/-- Product rule: for any input scale, if two positive-valued functions have geometric-output
derivatives d and e at a, their pointwise product has derivative d * e there (Sect. 2.3 of
[GrossmanKatz1972] for classical input). The coordinate sum rule applies because
log (f * g) = log f + log g pointwise. -/
theorem geo_hasD_mul {f g : A → Pos} {a : A} {d e : Pos}
    (h : HasD α geometric f d a) (k : HasD α geometric g e a) :
    HasD α geometric (fun x => add geometric (f x) (g x)) (add geometric d e) a :=
  h.add k

/-- Power rule: if a positive-valued function has geometric-output derivative d at a, then its
pointwise power f^c has derivative d^c there for every real constant c. This is the coordinate
constant-multiple rule, since log (f^c) = c * log f pointwise (`raise_eq`). Sect. 2.3 of
[GrossmanKatz1972] states it for classical input. -/
theorem geo_hasD_pow {f : A → Pos} {a : A} {d : Pos}
    (h : HasD α geometric f d a) (c : ℝ) :
    HasD α geometric (fun x => raise (f x) c) (raise d c) a := by
  simp only [raise_eq]; exact h.const_mul _

/-- Multiply the positive input by p and the positive output by q. In log coordinates this adds
log p horizontally and log q vertically. The shifted function takes the value q * f(x) at p * x. -/
theorem shift_bigeometric (p q : Pos) (f : Pos → Pos) (x : Pos) :
    (shift geometric geometric p q f (add geometric x p)).val = (f x).val * q.val := by
  rw [shift_apply, geo_add]

/-- For positive factors p and q, let g(x) = q * f(x / p). Then g has bigeometric derivative d at
p * a exactly when f has bigeometric derivative d at a. In logarithmic coordinates this change
adds constants to the input and output coordinates, preserving the slope at the corresponding
point. This is the "scale-free" property of the bigeometric calculus. -/
theorem bigeometric_scale_free (p q : Pos) {f : Pos → Pos} {a d : Pos} :
    HasD geometric geometric (shift geometric geometric p q f) d (add geometric a p) ↔
    HasD geometric geometric f d a := shift_hasD_iff p q

/-- A uniform function has constant slope m in the chosen coordinates. With ordinary input t and
logarithmic output, its coordinate equation is log y = m * t + c, so its value is exp (m * t + c)
and its value at t = 0 is exp c. -/
theorem geometric_uniform (m c t : ℝ) :
    (uniform classical geometric m c t).val = Real.exp (m * t + c) := rfl

/-- A uniform bigeometric graph is the line log y = m * log x + c in logarithmic coordinates.
Exponentiating gives y = exp c * x ^ m. -/
theorem bigeometric_uniform (m c : ℝ) (x : Pos) :
    (uniform geometric geometric m c x).val = Real.exp c * x.val ^ m := by
  -- exp (m log x + c) = exp c * exp (m log x), and exp (m log x) = x ^ m for x > 0
  simp [uniform, lift, Real.exp_add, Real.rpow_def_of_pos x.property, mul_comm]

/-- The geometric integral is the exponential of Mathlib's interval integral of log f; the equality
holds by definition. Classical background: for continuous positive f on [a, b] with a < b, the
logarithm of a product of tagged values of f, each raised to its subinterval length, is a Riemann
sum for log f, so by continuity of exp the products converge to this value as the mesh tends to 0. -/
theorem geometric_integral (f : ℝ → Pos) (a b : ℝ) :
    (integral classical geometric f a b).val = Real.exp (∫ t in a..b, Real.log (f t).val) :=
  rfl

/-- For distinct endpoints and an interval-integrable logarithm, this is the exponential of the
ordinary mean of log f, a continuous geometric mean. The Lean formula also assigns the value 1 when
the endpoints coincide. -/
theorem geometric_average (f : ℝ → Pos) (a b : ℝ) :
    (average classical geometric f a b).val =
      Real.exp ((∫ t in a..b, Real.log (f t).val) / (b - a)) := rfl

/-- If log (f (alpha t)) and log (g (alpha t)) are interval integrable between the input
coordinates of the endpoints, the geometric integral of f * g is the product of their geometric
integrals. In coordinates log (f * g) = log f + log g, so ordinary additivity of the integral
applies (`geo_add` turns the geometric sum into a product). -/
theorem geo_integral_mul {f g : A → Pos} {a b : A}
    (h : IntegrableOnScale α geometric f a b) (k : IntegrableOnScale α geometric g a b) :
    (integral α geometric (fun x => add geometric (f x) (g x)) a b).val =
      (integral α geometric f a b).val * (integral α geometric g a b).val := by
  rw [integral_add h k, geo_add]

/-- The geometric integral of the pointwise power f^c is the c-th power of the geometric integral of
f. It is the constant-multiple rule of the integral, since geometric scalar multiplication
is a power. -/
theorem geo_integral_pow (α : Scale A) (f : A → Pos) (a b : A) (c : ℝ) :
    (integral α geometric (fun x => raise (f x) c) a b).val =
      (integral α geometric f a b).val ^ c := by
  simp only [raise_eq, integral_const_mul]
  rw [← raise_eq]; rfl

/-- Suppose 0 < a <= b and g(t) = beta^{-1}(f(exp t)) is continuous on [log a, log b]. Substituting
t = log x gives dt = dx / x, so the integral of g becomes the integral of beta^{-1}(f(x)) / x over
[a, b]. Applying beta gives the result on the output scale. Only values of f on the original
positive interval are used. -/
theorem log_input_integral {f : ℝ → B} {a b : Pos} (hab : a.val ≤ b.val)
    (hf : ContOn geometric β (onPos f) a b) :
    integral geometric β (onPos f) a b = β (∫ x in a.val..b.val, β.symm (f x) / x) := by
  -- every point of [a, b] is positive, since a is
  have hp (t : ℝ) (ht : t ∈ uIcc a.val b.val) : 0 < t :=
    a.property.trans_le ((uIcc_of_le hab ▸ ht : t ∈ Icc a.val b.val).1)
  -- since log is increasing on positive inputs, the log image of [a, b] lies in [log a, log b];
  -- restrict the assumed continuity to that image to supply the hypothesis for substitution
  have hl : ContinuousOn (coord geometric β (onPos f)) (Real.log '' uIcc a.val b.val) := by
    apply ContinuousOn.mono hf
    rw [geometric_symm, geometric_symm, uIcc_of_le (Real.log_le_log a.property hab)]
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc a.val b.val := uIcc_of_le hab ▸ ht
    exact ⟨Real.log_le_log a.property ht'.1, Real.log_le_log (hp t ht) ht'.2⟩
  -- let g(u) = beta^{-1}(f(exp u)) and substitute u = log x; the derivative 1/x of log is
  -- continuous on the positive interval, so the substitution theorem turns the integral of
  -- g(log x) * (1/x) over [a, b] into the integral of g over [log a, log b]
  have he := intervalIntegral.integral_comp_mul_deriv' (f := Real.log) (f' := fun t => t⁻¹)
    (fun t ht => Real.hasDerivAt_log (hp t ht).ne')
    (continuousOn_id.inv₀ fun t ht => (hp t ht).ne') hl
  rw [integral, geometric_symm, geometric_symm, ← he]
  apply congrArg β
  -- the two integrands agree pointwise on [a, b], since exp (log t) = t for t > 0
  apply intervalIntegral.integral_congr
  intro t ht
  simp [Function.comp_def, coord, onPos, Real.exp_log (hp t ht), div_eq_mul_inv]

/-- For 0 < a <= b and positive f whose log-coordinate function t |-> log (f (exp t)) is continuous
on [log a, log b], the bigeometric integral is exp (integral of log (f x) / x over [a, b]). The
weight 1 / x comes from dt = dx / x. -/
theorem bigeometric_integral {f : ℝ → Pos} {a b : Pos} (hab : a.val ≤ b.val)
    (hf : ContOn geometric geometric (onPos f) a b) :
    (integral geometric geometric (onPos f) a b).val =
      Real.exp (∫ x in a.val..b.val, Real.log (f x).val / x) := by
  rw [log_input_integral hab hf]; rfl

/-- For 0 < a <= b and t |-> f (exp t) continuous on [log a, log b], the anageometric integral
equals the ordinary integral of f(x) / x over [a, b]. This is the Stieltjes integral with respect
to log x of Sect. 3.6 of [GrossmanKatz1972]: its sums weight samples of f by the change in log x
across each subinterval, and the continuous derivative 1 / x on [a, b] turns those weights into
dx / x. -/
theorem anageometric_integral {f : ℝ → ℝ} {a b : Pos} (hab : a.val ≤ b.val)
    (hf : ContOn geometric classical (onPos f) a b) :
    integral geometric classical (onPos f) a b = ∫ x in a.val..b.val, f x / x :=
  log_input_integral hab hf

end GK
