import GrossmanKatz
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Certified automatic differentiation

The inputs are real coordinates. A variable index type permits arbitrary arity.
Forward evaluation uses Mathlib's dual numbers. Reverse evaluation constructs a
pullback together with the primal value. For each finite input type the two modes
are adjoint, and agree with the Fréchet derivative on the admissible domain.
At the scale interface the same code computes derivatives for any two GK scales.

These evaluators describe exact real arithmetic. No floating-point or complexity
bound is assumed. A primitive can carry a restricted domain.

What is proved, in plain words. An `Expr` is a finite tree built from variables, constants, sums,
products and applications of a primitive `Prim` (exp, sin, cos, powers, inverse, log, polynomials).
A primitive is packaged with its value function, a slope function, a domain, and a certificate that
the slope is the true derivative at every point of the domain.
* Forward mode. `jvp` evaluates the tree on dual numbers x + v*eps, where eps*eps = 0, and reads the
  eps part. `hasDerivAt_path` and `hasDerivAt_line` show it is the true derivative of the real
  function along a differentiable path, provided every primitive is used inside its domain (`Valid`).
  `jvp` is defined at every input and its algebraic identities hold even when a guard fails; the
  derivative correctness theorems need `Valid`. With finitely many inputs and a valid point,
  `jvp_eq_fderiv` identifies it with Mathlib's Frechet derivative applied to the direction v.
* Reverse mode. `reverse` returns the value together with a backward map from an output seed s to
  a vector of input sensitivities. `adjoint` says that pairing the sensitivities with any direction
  v gives s times the forward result. It is algebra, an induction on the tree, and needs no
  differentiability. With seed 1, and under the same conditions as `jvp_eq_fderiv`,
  `gradient_correct` says the reverse gradient paired with v is the Frechet derivative applied to v.
* Scale interface. For an expression in one variable, `forward` runs one forward pass for any two
  GK scales, decoding the input and encoding the value and the forward coefficient. If the tree is
  valid at the decoded input, `forward_correct` says the result is the value and `GK.D`.
  `log_square` is a worked example in the geometric scale.

Idea of the argument. In the dual numbers the product rule is the single law eps*eps = 0
(`jvp_times`), and the chain rule is the dual form of a primitive (`jvp_apply`). A structural
induction on the tree then turns the local rules into the global statements. The tree is used as a
tree: a subexpression written twice is evaluated twice, so there is no sharing and no cost claim.

Known results and route. Forward differentiation passes a value and its first-order coefficient
through dual-number operations, with f(v + w eps) = f(v) + f'(v) w eps ([Baydin2018], Sect. 3.1.1,
Eq. 5); [WikiDualNumber2026] (section Automatic differentiation) derives this for analytic functions.
Here a primitive's forward rule uses its supplied slope, and `polynomial_seed` proves the identity
for exact polynomial evaluation. Reverse mode, with an adjoint for each intermediate value computed
by a backward sweep after a forward sweep, is standard ([Baydin2018], Sect. 3.2;
[WikiAutoDiff2026], section Reverse accumulation). The survey
writes the reverse sweep as computing the transposed Jacobian times a seed vector; it does not
state that the two modes are transposes of each other, as far as the text read shows. The closest
published theorem we read is [TorchLean2026], Theorem 2.1 (Sect. 2.2): for a well-typed computation
graph whose local derivatives are correct, the backward sweep equals the transposed Frechet
derivative applied to the seed. Here `gradient_correct` gives the corresponding scalar identity for a
tree: with seed 1, the reverse result paired with a direction v is the Frechet derivative applied to
v. The settings differ: theirs is a graph over the reals with sharing (the paper treats
floating-point execution separately), ours is an exact real tree. We read the statement of that theorem,
not its proof, so we make no claim about the proof route, and the proofs of the other statements here
were not compared with any published proof. An algebraic adjointness statement that needs no derivative
hypothesis, like `adjoint`, is Theorem B.3 of the same paper (Appendix B.5, Stage 1): for a well-typed graph,
the pairing of the forward result with a seed equals the pairing of the direction with the backward
result. It is stated for graphs with sharing; ours is for trees.

References
* [Baydin2018] A. G. Baydin, B. A. Pearlmutter, A. A. Radul and J. M. Siskind, "Automatic
  differentiation in machine learning: a survey", Journal of Machine Learning Research 18(153),
  2018, arXiv:1502.05767 (Sect. 3.1 on forward mode and Sect. 3.2 on reverse mode consulted).
* [TorchLean2026] R. J. George, J. Cruden, W. Adkisson, X. Zhong, H. Zhang and A. Anandkumar,
  "TorchLean: Formalizing Neural Networks in Lean", 2026, arXiv:2602.22631 (Theorems 2.1 and B.3
  read as statements; the proofs were not compared).
* [WikiDualNumber2026] Wikipedia contributors, "Dual number", Wikipedia, 2026 (section Automatic
  differentiation, read).
* [WikiAutoDiff2026] Wikipedia contributors, "Automatic differentiation", Wikipedia, 2026 (sections
  Forward accumulation and Reverse accumulation, read).
-/

noncomputable section
open TrivSqZeroExt
namespace GK.AD

/-- Dual number with real part x and infinitesimal coefficient v. -/
def seed {R : Type*} (x v : R) : DualNumber R := (x, v)

/-- The real part of `seed x v` is x. -/
@[simp] theorem seed_fst {R : Type*} (x v : R) : (seed x v).fst = x := rfl
/-- The infinitesimal part of `seed x v` is v. -/
@[simp] theorem seed_snd {R : Type*} (x v : R) : (seed x v).snd = v := rfl

/-- Product of dual numbers: (x + u eps)(y + v eps) = xy + (xv + uy) eps, because the eps*eps term
vanishes. This is the product rule in disguise. Check the two components separately. -/
theorem seed_mul {R : Type*} [CommRing R] (x u y v : R) :
    seed x u * seed y v = seed (x*y) (x*v + u*y) := by
  apply TrivSqZeroExt.ext
  · rw [fst_mul]; rfl
  · rw [DualNumber.snd_mul]; rfl

/-- `seed x v` is the sum x + v*eps. The inclusion `inl` sends a ring element r to the pair (r, 0),
and eps is the pair (0, 1), so `inl x + inl v * eps` has components (x, v). It links the pair
notation to Mathlib's `DualNumber.eps`. Check the two components separately. -/
theorem seed_eq {R : Type*} [CommRing R] (x v : R) :
    seed x v = inl x + inl v * (DualNumber.eps : DualNumber R) := by
  apply TrivSqZeroExt.ext
  · simp
  · rw [snd_add, DualNumber.snd_mul]
    simp

/-- Exact evaluation of any polynomial at a dual input, over any commutative ring:
p(x + v eps) = p(x) + p'(x) v eps, with p' the formal derivative. Both sides are additive in p, so
it suffices to check sums and single terms a X^n. For n > 0, (x + v eps)^n = x^n + n x^(n-1) v eps
since only terms with zero or one copy of eps survive. Multiplying by a gives the coefficient
a n x^(n-1) v, the formal derivative of a X^n at x times v. For n = 0 the coefficient is zero. -/
theorem polynomial_seed {R : Type*} [CommRing R] (p : Polynomial R) (x v : R) :
    Polynomial.aeval (seed x v) p = seed (p.eval x) (p.derivative.eval x * v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    -- Both evaluation and the formal derivative are additive, so the two induction hypotheses
    -- add; the equality of the pairs is then checked coordinate by coordinate.
    rw [map_add, hp, hq, Polynomial.eval_add, map_add, Polynomial.eval_add, add_mul]
    apply TrivSqZeroExt.ext <;> simp
  | monomial n a =>
    -- Monomial case: rewrite the derivative of a X^n as (n a) X^(n-1), and evaluate both sides.
    -- The real part is a x^n. The eps part is a times the eps part of the power (x + v eps)^n,
    -- which is n x^(n-1) v.
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.eval_monomial,
      Polynomial.eval_monomial, algebraMap_eq_inl]
    apply TrivSqZeroExt.ext
    · simp
    · rw [DualNumber.snd_mul, snd_pow]
      simp [nsmul_eq_mul, Nat.pred_eq_sub_one, mul_assoc]

/-- The derivative of a real polynomial at x is the eps part of p evaluated at `seed x 1`. By
`polynomial_seed` that part is p'(x) * 1, and Mathlib knows p'(x) is the derivative. -/
theorem polynomial_hasDerivAt (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t => p.eval t) (Polynomial.aeval (seed x 1) p).snd x := by
  rw [polynomial_seed, seed_snd, mul_one]
  exact p.hasDerivAt x

/-- Every extra elementary operation comes with a domain and a local derivative proof. The field
`val` is the function, `slope` its claimed derivative, `dom` the set of points where the claim is
made, and `cert` the proof that `val` really has derivative `slope x` at each x in `dom`. Both
evaluators use `val` for the ordinary result and `slope` for the derivative calculation; they never
read `cert`. At a valid input, `cert` supplies the derivative fact used in the correctness proofs. -/
structure Prim where
  val : ℝ → ℝ
  slope : ℝ → ℝ
  dom : ℝ → Prop
  cert : ∀ x, dom x → HasDerivAt val (slope x) x

namespace Prim

/-- exp is its own derivative, valid everywhere. -/
def exp : Prim := ⟨Real.exp, Real.exp, fun _ => True, fun x _ => Real.hasDerivAt_exp x⟩
/-- The derivative of sin is cos, valid everywhere. -/
def sin : Prim := ⟨Real.sin, Real.cos, fun _ => True, fun x _ => Real.hasDerivAt_sin x⟩
/-- The derivative of cos is -sin, valid everywhere. -/
def cos : Prim :=
  ⟨Real.cos, fun x => -Real.sin x, fun _ => True, fun x _ => Real.hasDerivAt_cos x⟩
/-- The power x^n has derivative n x^(n-1), valid everywhere. For n = 0 the function is constant and
its derivative is zero; Lean's natural-number subtraction (0 - 1 = 0) lets the same formula give 0. -/
def pow (n : ℕ) : Prim :=
  ⟨fun x => x^n, fun x => n * x^(n-1), fun _ => True, fun x _ => hasDerivAt_pow n x⟩
/-- The reciprocal has derivative -1/x^2, valid only away from x = 0. -/
def inv : Prim :=
  ⟨fun x => x⁻¹, fun x => -(x^2)⁻¹, fun x => x ≠ 0, fun _ h => hasDerivAt_inv h⟩

/-- Real log restricted to the positive axis for multiplicative applications. -/
def log : Prim :=
  ⟨Real.log, fun x => x⁻¹, fun x => 0 < x, fun _ h => Real.hasDerivAt_log h.ne'⟩

/-- A real polynomial as a primitive, with the formal derivative as slope, valid everywhere. -/
def polynomial (p : Polynomial ℝ) : Prim :=
  ⟨fun x => p.eval x, fun x => p.derivative.eval x, fun _ => True, fun x _ => p.hasDerivAt x⟩

/-- The forward rule for a primitive: p(a + b eps) = p(a) + p'(a) b eps, with p' the slope. It is
the one place where a derivative formula enters the dual-number evaluation. -/
def dual (p : Prim) (z : DualNumber ℝ) : DualNumber ℝ :=
  seed (p.val z.fst) (p.slope z.fst * z.snd)

/-- For a polynomial primitive the forward rule agrees with exact polynomial evaluation on dual
numbers (`polynomial_seed`), so the two ways of differentiating a polynomial give one answer. -/
theorem polynomial_dual (p : Polynomial ℝ) (x v : ℝ) :
    (polynomial p).dual (seed x v) = Polynomial.aeval (seed x v) p := by
  rw [polynomial_seed]
  rfl

end Prim

/-- Expression trees with constants, coordinate projections and elementary operations. The
index type names the input coordinates; a tree reads the same coordinate at every `var`
that mentions it. -/
inductive Expr (ι : Type*) where
  | var (i : ι)
  | const (c : ℝ)
  | plus (e f : Expr ι)
  | times (e f : Expr ι)
  | apply (p : Prim) (e : Expr ι)

namespace Expr
variable {ι : Type*}

/-- Ordinary real evaluation of the tree at the input vector x. -/
def eval : Expr ι → (ι → ℝ) → ℝ
  | var i, x => x i
  | const c, _ => c
  | plus e f, x => e.eval x + f.eval x
  | times e f, x => e.eval x * f.eval x
  | apply p e, x => p.val (e.eval x)

/-- Local guards at the actual intermediate values. Variables and constants are always valid; a sum
or product is valid when both parts are; applying a primitive is valid when its argument is valid
and the argument's value lies in the primitive's domain. -/
def Valid : Expr ι → (ι → ℝ) → Prop
  | var _, _ | const _, _ => True
  | plus e f, x | times e f, x => e.Valid x ∧ f.Valid x
  | apply p e, x => e.Valid x ∧ p.dom (e.eval x)

/-- Forward mode on actual dual numbers. Constants have zero infinitesimal part; sums and products
use the arithmetic of dual numbers; a primitive acts through its forward rule `Prim.dual`. -/
def run : Expr ι → (ι → DualNumber ℝ) → DualNumber ℝ
  | var i, z => z i
  | const c, _ => seed c 0
  | plus e f, z => e.run z + f.run z
  | times e f, z => e.run z * f.run z
  | apply p e, z => p.dual (e.run z)

/-- Jacobian-vector product at x in direction v: run forward mode with real part x and
infinitesimal part v, and keep the infinitesimal part of the answer. If the tree is valid at x it
is the derivative of the expression along x + t * v at t = 0 (`hasDerivAt_line`); for finitely
many inputs it is the Jacobian applied to v (`jvp_eq_fderiv`). -/
def jvp (e : Expr ι) (x v : ι → ℝ) : ℝ := (e.run (fun i => seed (x i) (v i))).snd

/-- The real part of a forward run is the ordinary evaluation of the real parts. Induction on the
tree: real parts of sums and products of dual numbers are the sums and products of real parts, and
`Prim.dual` keeps the real part `p.val`. -/
@[simp] theorem run_primal (e : Expr ι) (z : ι → DualNumber ℝ) :
    (e.run z).fst = e.eval (fun i => (z i).fst) := by
  induction e <;> simp_all [eval, run, Prim.dual]

/-- The derivative of a coordinate in direction v is the matching component of v. -/
@[simp] theorem jvp_var (i : ι) (x v : ι → ℝ) : (var i).jvp x v = v i := rfl
/-- A constant has zero derivative. -/
@[simp] theorem jvp_const (c : ℝ) (x v : ι → ℝ) : (const c).jvp x v = 0 := rfl
/-- Sum rule for the forward coefficient: the coefficient of a sum is the sum of the two
coefficients. At valid inputs these are the corresponding line derivatives. -/
@[simp] theorem jvp_plus (e f : Expr ι) (x v : ι → ℝ) :
    (plus e f).jvp x v = e.jvp x v + f.jvp x v := rfl

/-- Product rule for the forward coefficient: the coefficient of a product is (coefficient of e) *
(value of f) + (value of e) * (coefficient of f). The proof uses `DualNumber.snd_mul` (the dual
product, as in `seed_mul`) and `run_primal`. -/
@[simp] theorem jvp_times (e f : Expr ι) (x v : ι → ℝ) :
    (times e f).jvp x v = e.jvp x v * f.eval x + e.eval x * f.jvp x v := by
  -- Unfold the forward run of a product; its eps part is given by the dual product rule. Then
  -- the real parts of the two factors are their ordinary values, by `run_primal`.
  unfold jvp
  rw [run, DualNumber.snd_mul, add_comm, run_primal, run_primal]
  rfl

/-- Chain rule for the forward coefficient: for p(e) it is the coefficient of e times `p.slope` at
the value of e, since `Prim.dual` multiplies the incoming eps part by the slope at the real part.
Validity supplies the certificate that makes this the chain rule (see `hasDerivAt_path`). -/
@[simp] theorem jvp_apply (p : Prim) (e : Expr ι) (x v : ι → ℝ) :
    (apply p e).jvp x v = p.slope (e.eval x) * e.jvp x v := by
  simp only [jvp, run, Prim.dual, seed_snd, run_primal, seed_fst]

/-- Correctness along every coordinatewise differentiable input path. Suppose every coordinate of
the path gamma(s) has derivative v i at time t, and the tree is `Valid` at gamma(t). Then
s |-> eval (gamma s) has derivative `jvp (gamma t) v` at t. Induction on the tree, with the
matching rule of calculus at each constructor: sum rule, product rule, chain rule through the
certified primitive. Validity at gamma(t) gives an ordinary derivative of each primitive at the
argument it receives at time t, and those pointwise derivatives suffice for the chain rule. -/
theorem hasDerivAt_path (e : Expr ι) {γ : ℝ → ι → ℝ} {v : ι → ℝ} {t : ℝ}
    (h : e.Valid (γ t)) (hγ : ∀ i, HasDerivAt (fun s => γ s i) (v i) t) :
    HasDerivAt (fun s => e.eval (γ s)) (e.jvp (γ t) v) t := by
  induction e with
  | var i => exact hγ i
  -- A variable is a coordinate of the path; a constant has zero derivative.
  | const c => exact hasDerivAt_const _ _
  | plus e f he hf =>
    rw [jvp_plus]
    -- Sum rule for derivatives, applied to the two validity-checked parts.
    exact (he h.1).add (hf h.2)
  | times e f he hf =>
    rw [jvp_times]
    -- Product rule for derivatives; its two terms match `jvp_times`.
    exact (he h.1).mul (hf h.2)
  | apply p e he =>
    rw [jvp_apply]
    -- Chain rule: the primitive's certificate gives its derivative at the inner value (valid
    -- by `h.2`), and the inner function has derivative `jvp` by the induction hypothesis.
    exact (p.cert _ h.2).comp t (h := fun s => e.eval (γ s)) (he h.1)

/-- Forward mode on a straight line without any finiteness restriction on inputs: at a point x where
the tree is `Valid`, the function t |-> eval (x + t v) has derivative `jvp x v` at t = 0. The index
type may be infinite. It is the path theorem for the line gamma(t) = x + t v. -/
theorem hasDerivAt_line (e : Expr ι) (x v : ι → ℝ) (h : e.Valid x) :
    HasDerivAt (fun t : ℝ => e.eval (fun i => x i + t * v i)) (e.jvp x v) 0 := by
  let γ := fun (t : ℝ) (i : ι) => x i + t * v i
  have hzero : γ 0 = x := by funext i; simp [γ]
  -- Each coordinate x i + s * v i has derivative v i (derivative of s * c, plus a constant).
  have hγ (i : ι) : HasDerivAt (fun s => γ s i) (v i) 0 := by
    simpa only [γ, one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (x i))
  -- Apply the path theorem at time 0, where the path is at x.
  simpa only [hzero] using e.hasDerivAt_path (γ := γ) (hzero.symm ▸ h) hγ

section Finite
variable [Fintype ι]

/-- With finitely many inputs, validity at x gives a linear first-order approximation to `eval`
there, that is, Frechet differentiability. Induction on the tree: coordinate projections are
differentiable, and so are sums, products and certified primitives composed with a differentiable
function. -/
theorem differentiableAt (e : Expr ι) {x : ι → ℝ} (h : e.Valid x) :
    DifferentiableAt ℝ e.eval x := by
  induction e with
  | var i => exact differentiableAt_apply i x
  | const c => exact differentiableAt_const _
  | plus e f he hf => exact (he h.1).add (hf h.2)
  | times e f he hf => exact (he h.1).mul (hf h.2)
  | apply p e he => exact (p.cert _ h.2).differentiableAt.comp _ (he h.1)

/-- Agreement with Mathlib's continuous linear Fréchet derivative. -/
theorem jvp_eq_fderiv (e : Expr ι) (x v : ι → ℝ) (h : e.Valid x) :
    e.jvp x v = fderiv ℝ e.eval x v := by
  -- At a `Valid` point `jvp x v` equals the Frechet derivative applied to v. Use the line
  -- gamma(t) = x + t v as a vector-valued path. By the chain rule, t |-> eval (gamma t) has
  -- derivative at 0 equal to the Frechet derivative of eval at x applied to v. `hasDerivAt_line`
  -- says the same function has derivative `jvp x v`; derivatives are unique, so the two agree.
  let γ := fun t : ℝ => x + t • v
  have hzero : γ 0 = x := by simp [γ]
  have hγ : HasDerivAt γ v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have h' : DifferentiableAt ℝ e.eval (γ 0) := hzero.symm ▸ e.differentiableAt h
  have hc := h'.hasFDerivAt.comp_hasDerivAt 0 hγ
  rw [hzero] at hc
  exact (e.hasDerivAt_line x v h).unique hc

variable [DecidableEq ι]

/-- Reverse pass as a function of the incoming cotangent. It returns the value of the expression
and a backward map. The map takes a scalar seed s, the incoming cotangent, which weights changes
in the output, and returns one sensitivity per input coordinate. At a product or a primitive the map
uses the child values to compute the seed passed to each child. A variable sends the seed
to its own coordinate. A constant sends nothing. A sum sends the same seed to both parts. A
product sends the seed times the other factor's value to each part, which is the product rule read
backwards. A primitive passes the seed times its slope at the inner value. When a variable occurs
in several places the vectors add, so contributions accumulate. -/
def reverse : Expr ι → (ι → ℝ) → ℝ × (ℝ → ι → ℝ)
  | var i, x => (x i, fun s => Pi.single i s)
  | const c, _ => (c, fun _ => 0)
  | plus e f, x =>
    let a := e.reverse x
    let b := f.reverse x
    (a.1 + b.1, fun s => a.2 s + b.2 s)
  | times e f, x =>
    let a := e.reverse x
    let b := f.reverse x
    (a.1 * b.1, fun s => a.2 (s * b.1) + b.2 (s * a.1))
  | apply p e, x =>
    let a := e.reverse x
    (p.val a.1, fun s => a.2 (s * p.slope a.1))

omit [Fintype ι] in
/-- The first component returned by `reverse` is the ordinary value of the expression. Induction on
the tree: each constructor computes that component from the values of its children. -/
@[simp] theorem reverse_primal (e : Expr ι) (x : ι → ℝ) : (e.reverse x).1 = e.eval x := by
  induction e <;> simp_all [reverse, eval]

/-- Algebraic adjoint identity, valid even before analytic domain guards are invoked. For a finite
input type with decidable equality, multiply each backward sensitivity by the matching component of
v and sum: the result is s times the forward result `jvp x v`, for every seed s and direction v,
with no validity hypothesis. In matrix language the backward map is the transpose of the forward
map. Induction on the tree, for all seeds s at once. -/
theorem adjoint (e : Expr ι) (x v : ι → ℝ) (s : ℝ) :
    (∑ i, (e.reverse x).2 s i * v i) = s * e.jvp x v := by
  induction e generalizing s with
  | var i =>
    -- A variable puts the whole seed on its own coordinate, so the sum picks out s * v i.
    simp [reverse, Pi.single_apply, ite_mul]
  -- A constant has zero sensitivity and zero forward part: both sides are 0.
  | const c => simp [reverse]
  | plus e f he hf =>
    -- The backward map of a sum is the sum of the two backward maps. Split the sum over inputs,
    -- use the induction hypothesis for each part, and `ring` checks s*a + s*b = s*(a + b).
    simp only [reverse, Pi.add_apply, add_mul, Finset.sum_add_distrib, he, hf, jvp_plus]
    ring
  | times e f he hf =>
    -- Product: write a, b for the values of e, f and A, B for their forward coefficients. Split the
    -- sum and use the induction hypothesis with seeds s*b and s*a; then `ring` checks
    -- (s*b)*A + (s*a)*B = s*(A*b + a*B).
    simp only [reverse, Pi.add_apply, add_mul, Finset.sum_add_distrib, he, hf, jvp_times,
      reverse_primal]
    ring
  | apply p e he =>
    -- Primitive: the induction hypothesis with seed s*slope; `ring` regroups s*slope*A as
    -- s*(slope*A).
    simp only [reverse, he, reverse_primal, jvp_apply]
    ring

/-- The reverse-mode gradient: the backward map seeded with 1, a function of the input coordinate.
For a finite input type with decidable equality, `gradient_coordinate` identifies each component
at a valid point with the partial derivative in that coordinate. -/
def gradient (e : Expr ι) (x : ι → ℝ) := (e.reverse x).2 1

/-- Reverse mode is correct: for finitely many inputs and at a `Valid` point, pairing the gradient
with a direction v gives the Frechet derivative applied to v. From the adjoint identity with seed 1
and `jvp_eq_fderiv`. -/
theorem gradient_correct (e : Expr ι) (x v : ι → ℝ) (h : e.Valid x) :
    (∑ i, e.gradient x i * v i) = fderiv ℝ e.eval x v := by
  rw [gradient, adjoint, one_mul, jvp_eq_fderiv e x v h]

/-- Each coordinate of the gradient is the partial derivative: the Frechet derivative applied to
the i-th unit vector. At a valid input, use the i-th unit vector as v in `gradient_correct`: every
term away from i vanishes and the i-th term is multiplied by 1. -/
theorem gradient_coordinate (e : Expr ι) (x : ι → ℝ) (i : ι) (h : e.Valid x) :
    e.gradient x i = fderiv ℝ e.eval x (Pi.single i 1) := by
  simpa [Pi.single_apply, mul_ite] using e.gradient_correct x (Pi.single i 1) h

end Finite

section Generated
variable {A B : Type*} (α : Scale A) (β : Scale B)

/-- Interpret the real-valued expression in the output coordinates of β. -/
def generated (e : Expr Unit) : A → B :=
  GK.lift α β (fun t => e.eval (fun _ => t))

/-- A single forward pass, with a unit perturbation on the decoded input. Decode x to its real
coordinate, run on the dual number (coordinate + eps), and encode the real part and the eps part in
the output scale. The result is the encoded value and the encoded forward coefficient;
`forward_hasD` identifies the coefficient as the generated derivative when the tree is valid at the
decoded input. -/
def forward (e : Expr Unit) (x : A) : B × B :=
  let y := e.run (fun _ => seed (α.symm x) 1)
  (β y.fst, β y.snd)

/-- The first component of the forward pass is the generated function's value. -/
theorem forward_value (e : Expr Unit) (x : A) :
    (forward α β e x).1 = generated α β e x := by
  simp [forward, generated, GK.lift]

/-- The second component of the forward pass is a generated derivative: if the tree is `Valid` at
the decoded input, `GK.HasD` holds with that component as the derivative. In coordinates the claim
is about the real function t |-> eval t, and every variable of the tree is the one coordinate. -/
theorem forward_hasD (e : Expr Unit) (x : A)
    (h : e.Valid (fun _ => α.symm x)) :
    GK.HasD α β (generated α β e) (forward α β e x).2 x := by
  unfold GK.HasD generated forward
  -- Passing from the lift back to real coordinates cancels encoding followed by decoding, and
  -- decoding the proposed derivative likewise recovers the forward coefficient. Apply the path
  -- theorem to the single coordinate path t |-> t, whose derivative is 1.
  rw [coord_lift]
  simp only [Equiv.symm_apply_apply]
  exact e.hasDerivAt_path (γ := fun t _ => t) (v := fun _ => 1) h
    (fun _ => hasDerivAt_id' _)

/-- One forward pass returns the value and the generated derivative `GK.D`, at every point where
the tree is `Valid`. The value part is `forward_value`; the derivative part follows from
`forward_hasD`, because `HasD` determines `D`. -/
theorem forward_correct (e : Expr Unit) (x : A) (h : e.Valid (fun _ => α.symm x)) :
    forward α β e x = (generated α β e x, GK.D α β (generated α β e) x) :=
  Prod.ext (forward_value α β e x) (forward_hasD α β e x h).D_eq.symm

/-- Any expression whose coordinates describe f can directly certify its derivative. If the
real function in coordinates of f equals the tree's evaluation and the tree is valid at the decoded
input, the encoded forward coefficient is a generated derivative of f: f is the lift of the tree
(`lift_coord`), and `forward_hasD` applies. -/
theorem hasD_of_coord {f : A → B} (e : Expr Unit) (x : A)
    (he : GK.coord α β f = fun t => e.eval (fun _ => t))
    (h : e.Valid (fun _ => α.symm x)) :
    GK.HasD α β f (forward α β e x).2 x := by
  -- f is recovered from its coordinate function, which the hypothesis identifies with the tree.
  have hf : generated α β e = f := by
    rw [generated, ← he, lift_coord]
  exact hf ▸ forward_hasD α β e x h

end Generated

/-- A nonconstant elasticity. The input-output curve is exp((log x)²);
the bigeometric derivative has ordinary value x^2. Put t = log x. The log of the output is t^2,
so the elasticity, its derivative with respect to t, is 2t = 2 log x, which is nonconstant. The
forward pass on the tree t * t gives this slope; encoding it with exp gives the bigeometric
derivative x^2. It is an example of `forward_hasD` in the geometric scale. -/
theorem log_square (x : GK.Pos) :
    GK.HasD geometric geometric (fun y => geometric (Real.log y.val ^ 2))
      (geometric (2 * Real.log x.val)) x := by
  -- The log-log curve is t |-> t * t, the tree `times (var) (var)`; it has no guard, so it is valid.
  let e : Expr Unit := times (var ()) (var ())
  have h : e.Valid (fun _ => geometric.symm x) := ⟨trivial, trivial⟩
  have he : generated geometric geometric e = fun y => geometric (Real.log y.val ^ 2) := by
    funext y
    simp only [generated, GK.lift, e, eval, geometric_symm, sq]
  -- Forward part: the derivative of t*t in direction 1 is t*1 + 1*t = 2t, with t = log x.
  have hd : (forward geometric geometric e x).2 = geometric (2 * Real.log x.val) := by
    change geometric (e.jvp (fun _ => geometric.symm x) (fun _ => 1)) = _
    simp [e, eval, two_mul]
  -- Replace the claimed derivative and function by the forward pass and the tree, then apply.
  rw [← hd, ← he]
  exact forward_hasD geometric geometric e x h

/-- The reverse pass accumulates contributions when a variable occurs twice. For
f(x) = x_true * x_false + exp(x_true), the variable x_true occurs in the product and in the
exponential, and the gradient in x_true is x_false + exp(x_true): the two contributions add. -/
theorem example_gradient (x : Bool → ℝ) :
    (plus (times (var true) (var false)) (apply Prim.exp (var true))).gradient x true =
      x false + Real.exp (x true) := by
  simp [gradient, reverse, Prim.exp]

end Expr
end GK.AD
