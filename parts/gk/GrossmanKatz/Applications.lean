import GrossmanKatz.Geometric

/-! # Exponential and power-law applications
The First Nonlinear System §§2.5, 9.2, Bigeometric Calculus §§2.5, 2.10,
and Non-Newtonian Calculus, Note 1. The percentage convention gives
fractional growth, so 0.5 represents 50 percent.

## What this file proves

Worked consequences of the general calculus for growth and power laws. The growth, power-law and
Gaussian examples use the classical or geometric scales, with positive (geometric) output; the
growth rate itself is a real number and may be negative. `exp_fixed` applies to any two scales:

* `relativeGradient f a b` is the average fractional growth per unit of input between a and b,
  with compounding: (f(b)/f(a))^(1/(b-a)) - 1. For each positive d, `relative_iff` says the
  geometric derivative equals d exactly when this rate tends to d - 1 (`HasRelativeD` admits only
  limits above -1, so it is the "relative derivative"). For prices
  64 at time 0 and 216 at time 3 the rate is 1/2, that is 50 percent per period
  (`growth_64_216`).
* A function has a constant geometric derivative exp m exactly when it is exp (m x + c)
  (`constant_geometric_iff`); it has a constant bigeometric derivative exp m exactly when it is
  a power law exp c * x^m on the positive reals (`constant_bigeometric_iff`).
* In any calculus built from two scales, the lift of exp is its own derivative (`exp_fixed`).
  Consequences: exp (exp x) has geometric derivative exp (exp x) (`double_exp_geometric`); exp
  has bigeometric derivative exp (`exp_bigeometric`) and bigeometric integral exp b / exp a over
  [a, b] (`exp_bigeometric_integral`).
* The Gaussian exp (-x^2) has geometric derivative exp (-2x), and that has constant geometric
  derivative exp (-2), whose value is 1 / e^2 (`gaussian_hasD`, `gaussian_second`,
  `gaussian_second_value`).

## Idea of the argument

Every statement is read in coordinates: with geometric output take logarithms, with geometric
input substitute x = exp t. These changes of coordinates turn the derivatives here into ordinary
derivatives of real functions and constant slopes into straight lines. The finite-interval
growth rate is exp of the secant slope of log f, minus one; the instantaneous relative
derivative, when it exists, is exp of the derivative of log f, minus one. And exp is its own
derivative. The growth
example is a calculation with two end values, and the integral example uses the second
fundamental theorem of calculus.

## How the route compares with the literature

Statement. The geometric derivative exp(f'/f) and the bigeometric derivative exp(x f'/f) are
stated in [GrossmanKatz1972] (Sect. 2.3 and 4.3; the page numbers 12 and 26-27 come from an
earlier reading and were not rechecked by us). That a power x^n has a constant bigeometric
derivative is stated, for positive integer n, in the examples of Sect. 5.1 of
[BoruahHazarika2016a]. We did not find the characterisation proved here (all real exponents,
and the exponential case for the geometric derivative) stated in the sources consulted, nor the
Gaussian, the double exponential or the numerical example. The comparison here is limited to the
direct calculation for positive integer powers in the portions of [BoruahHazarika2016a]
recorded. The section numbers for the applications named in the first lines were recorded
when the file was written; we did not open those sections of the 1979 and 1983 books.

Route. [BoruahHazarika2016a] compute the bigeometric derivative of x^n, for positive integer n,
directly from the defining limit. Lean proves that implication and its converse for all real
exponents, by taking logarithms of input and output and characterising functions of constant
slope (`const_derivative_iff`). We read no published proof of the other results. According to the
authors' web site, [GrossmanKatz1972] prints no proofs (we did not read the book itself). The
constant-rate results use `const_derivative_iff`, and the integral uses `secondFTC`; the
exponential and Gaussian derivatives reduce directly to classical derivative rules in
real coordinates.

Scope. The relative derivative is defined as a limit over punctured neighbourhoods of a, so it
is the two-sided derivative. `HasRelativeD` demands d > -1, that is, that the limiting growth
factor 1 + d is positive, so it can be a geometric derivative; a limit of -1 is excluded even if
every nearby growth factor is positive. The derivative propositions use `HasD` to certify
existence and value; the Gaussian calculation uses those certificates to evaluate `D`, and
`exp_bigeometric_integral` gives the value of an integral.

## References

* [GrossmanKatz1972] M. Grossman and R. Katz, "Non-Newtonian Calculus", Lee Press, Pigeon Cove,
  Massachusetts, 1972 (original publication year), isbn:0912938013.
* [BoruahHazarika2016a] K. Boruah and B. Hazarika, "Bigeometric Calculus and its applications",
  arXiv:1608.08088 (2016).
-/
noncomputable section
open Set Filter Topology
namespace GK

/-- The average compound growth rate between inputs a and b: raise f(b)/f(a) to the power
1/(b-a) and subtract one. If f(b)/f(a) = r^(b-a) for a positive factor r and distinct inputs, the
value is r - 1 (so 0.5 means 50 percent). At equal inputs Lean's convention 1/0 = 0 gives
1^0 - 1 = 0. -/
def relativeGradient (f : ℝ → Pos) (a b : ℝ) : ℝ :=
  ((f b).val / (f a).val) ^ (b-a)⁻¹ - 1

/-- The relative gradient is the geometric difference quotient `gradient classical geometric`,
as a real number, minus one. This holds because `geo_gradient` already gives the same power. -/
theorem relativeGradient_eq (f : ℝ → Pos) (a b : ℝ) :
    relativeGradient f a b = (gradient classical geometric f a b).val - 1 := by
  rw [geo_gradient]; rfl

/-- The relative derivative of f at a is d: the compound growth rate `relativeGradient f a t`
tends to d as t approaches a (t different from a), and d is above -1, that is, the limiting growth
factor 1 + d is positive. -/
def HasRelativeD (f : ℝ → Pos) (d a : ℝ) : Prop :=
  -1 < d ∧ Tendsto (relativeGradient f a) (𝓝[≠] a) (𝓝 d)

/-- A relative derivative d - 1 exists exactly when the geometric derivative d (a positive
real) exists. The two limits differ by the continuous shift by one, and the side condition
-1 < d - 1 is the positivity of d. -/
theorem relative_iff {f : ℝ → Pos} {a : ℝ} {d : Pos} :
    HasRelativeD f (d.val - 1) a ↔ HasD classical geometric f d a := by
-- Unfold both sides to limits of difference quotients, using the limit criterion for `HasD`
-- and the fact that geometric limits are ordinary limits of the real values.
  rw [HasRelativeD, hasD_iff_limit, geo_limit_iff]
  have hp : -1 < d.val - 1 := by linarith [d.property]
  rw [and_iff_right hp]
-- Replace the relative gradient by the geometric gradient minus one.
  have he : relativeGradient f a = fun t => (gradient classical geometric f a t).val - 1 :=
    funext (relativeGradient_eq f a)
  rw [he]
  -- A limit shifts by a constant: add one to pass from the relative derivative to d, and
  -- subtract one for the converse.
  constructor
  · intro h; simpa using h.add_const 1
  · exact fun h => h.sub_const 1

/-- Prices 64 at input 0 and 216 at input 3 give growth rate 1/2, that is 50 percent per unit,
whatever f does in between: only the two end values enter. This holds because 216/64 = (3/2)^3,
so the cube root is 3/2. -/
theorem growth_64_216 (f : ℝ → Pos) (ha : (f 0).val = 64) (hb : (f 3).val = 216) :
    relativeGradient f 0 3 = 1/2 := by
-- 216/64 = 27/8 = (3/2)^3, with the exponent written as a real number.
  have h : (216 : ℝ) / 64 = ((3 : ℝ) / 2) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
-- Substitute the two prices, rewrite the ratio as (3/2)^3, and cancel the cube with its
-- reciprocal power (`rpow_rpow_inv`, valid for a positive base and nonzero exponent).
  rw [relativeGradient, hb, ha, sub_zero, h, Real.rpow_rpow_inv (by norm_num) (by norm_num)]
  norm_num

/-- The geometric derivative of f is constantly exp m (the point `geometric m`) exactly when f is
exp (m x + c) for some constant c. A constant percentage rate is exponential growth (m > 0),
decay (m < 0), or a constant function (m = 0). The constant-derivative theorem
`const_derivative_iff` rewrites the derivative condition as equality with a uniform function, a
line m x + c in coordinates. The forward branch reads off its exponential value with
`geometric_uniform`; the reverse branch turns pointwise equality of values into equality of
functions. -/
theorem constant_geometric_iff (f : ℝ → Pos) (m : ℝ) :
    (∀ x, HasD classical geometric f (geometric m) x) ↔
      ∃ c : ℝ, ∀ x, (f x).val = Real.exp (m * x + c) := by
  rw [const_derivative_iff]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, geometric_uniform m c⟩
  · rintro ⟨c, h⟩; exact ⟨c, funext (fun x => Subtype.ext (h x))⟩

/-- The bigeometric derivative of f is constantly exp m exactly when f(x) = exp c * x^m on the
positive reals: all power laws, including constants (m = 0) and negative exponents. A straight
line of slope m on log-log paper is a power law. -/
theorem constant_bigeometric_iff (f : Pos → Pos) (m : ℝ) :
    (∀ x, HasD geometric geometric f (geometric m) x) ↔
      ∃ c : ℝ, ∀ x : Pos, (f x).val = Real.exp c * x.val ^ m := by
-- A constant derivative means f is a uniform function (a straight line in log-log coordinates).
  rw [const_derivative_iff]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, bigeometric_uniform m c⟩
  · rintro ⟨c, h⟩
    exact ⟨c, funext (fun x => Subtype.ext ((h x).trans (bigeometric_uniform m c x).symm))⟩

/-- In any calculus built from scales alpha and beta, the function that acts as exp on the
decoded coordinates (`lift alpha beta exp`) is its own derivative at every point x. In
coordinates this is the classical fact that exp has derivative exp. -/
theorem exp_fixed {A B : Type*} (α : Scale A) (β : Scale B) (x : A) :
    HasD α β (lift α β Real.exp) (lift α β Real.exp x) x := by
-- Pass to coordinates: the coordinate form of the lift is exp, and decoding the encoded value
-- of exp at the decoded point returns the real number exp t; then use that exp is its own
-- derivative.
  rw [HasD, coord_lift, lift, Equiv.symm_apply_apply]
  exact Real.hasDerivAt_exp _

/-- The function exp (exp t), as a positive real, has geometric derivative equal to itself:
its logarithm is exp t, whose derivative exp t is the logarithm of the derivative. This is
`exp_fixed` for classical input and geometric output. -/
theorem double_exp_geometric (x : ℝ) :
    HasD classical geometric (fun t => geometric (Real.exp t)) (geometric (Real.exp x)) x :=
  exp_fixed classical geometric x

/-- On the positive reals, x |-> exp x has bigeometric derivative exp x: the elasticity
x f'/f is x, so exp of it is exp x. This is `exp_fixed` for geometric scales, after identifying
the lift of exp with the function t |-> exp t.val. -/
theorem exp_bigeometric (x : Pos) :
    HasD geometric geometric (fun t : Pos => geometric t.val) (geometric x.val) x := by
-- Lifting exp between geometric scales gives t |-> geometric (exp (log t)), which is
-- t |-> geometric t because exp (log t) = t for positive t.
  have he : lift geometric geometric Real.exp = fun t : Pos => geometric t.val := by
    funext t; simp [lift, Real.exp_log t.property]
  simpa only [he] using exp_fixed geometric geometric x

/-- The bigeometric integral of x |-> exp x over [a, b] (positive a, b) is exp b / exp a.
It follows from the second fundamental theorem for this calculus, since `exp_bigeometric` says
exp is its own derivative, and geometric subtraction is division (`geo_sub`). -/
theorem exp_bigeometric_integral (a b : Pos) :
    (integral geometric geometric (fun t : Pos => geometric t.val) a b).val =
      Real.exp b.val / Real.exp a.val := by
-- The integrand is continuous in coordinates (it is exp), hence integrable.
  have hi : ContOn geometric geometric (fun t : Pos => geometric t.val) a b := by
    simp only [ContOn, coord_def, Equiv.symm_apply_apply, geometric_apply]
    exact Real.continuous_exp.continuousOn
  rw [secondFTC (f := fun t : Pos => geometric t.val) (fun t _ => exp_bigeometric _) hi.integrable,
    geo_sub]; rfl

/-- The Gaussian exp (-x^2) as a positive real. -/
def gaussian (x : ℝ) : Pos := geometric (-(x ^ 2))

/-- The Gaussian has geometric derivative exp (-2x): its logarithm is -x^2, whose derivative
is -2x. -/
theorem gaussian_hasD (x : ℝ) :
    HasD classical geometric gaussian (geometric (-(2 * x))) x := by
-- The coordinate function is -(x^2), differentiated with the power rule and negation.
  simpa [HasD, coord_def, gaussian] using ((hasDerivAt_id' x).pow 2).neg

/-- The geometric derivative of the Gaussian's geometric derivative is the constant exp (-2): the
logarithm of the first derivative is -2x, whose slope is -2. -/
theorem gaussian_second (x : ℝ) :
    HasD classical geometric (D classical geometric gaussian) (geometric (-2)) x := by
-- Replace `D gaussian` by the explicit function exp (-2t), valid at every t by `gaussian_hasD`.
  have he : D classical geometric gaussian = fun t => geometric (-(2 * t)) :=
    funext fun t => (gaussian_hasD t).D_eq
  rw [he]
  simpa [HasD, coord_def] using ((hasDerivAt_id' x).const_mul 2).neg

/-- The second geometric derivative of the Gaussian has the value 1 / e^2 at every x, that is
exp (-2). -/
theorem gaussian_second_value (x : ℝ) :
    (D classical geometric (D classical geometric gaussian) x).val = 1 / Real.exp 1 ^ 2 := by
-- Read off the value exp (-2) from `gaussian_second` and rewrite it as 1 / exp 1 ^ 2
-- (exp (-2) = 1 / exp 2 and exp 2 = exp 1 * exp 1).
  rw [(gaussian_second x).D_eq, geometric_apply, Real.exp_neg, one_div, sq, ← Real.exp_add]
  norm_num

end GK
