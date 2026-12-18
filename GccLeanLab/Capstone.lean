/-
# Generator Coordinate Calculus (GCC) — Mathlib laboratory

This is the merged Lean direction after comparing the two drafts:

* use Mathlib and `Equiv`/ordinary algebra instead of a hand-rolled ring shim;
* keep the chart/flow abstraction for real dynamics;
* port the proof-bearing algebraic/discrete content: transport, razor,
  discrete FTC, straight-line iff, generated means, and Pareto soundness;
* remove decorative enum-style claims entirely.

There are no intentional proof placeholders in this file. The former analytic
obligations are discharged in §7 and assembled into chart instruments below.

Typeclass hygiene rule used here: each theorem asks for the weakest single
class layer it needs; inherited ancestors are not stacked as separate binders.

## What this file proves, in plain words

A chart is a bijection g between raw states (type alpha) and coordinates (type beta). Section 2 pulls
each operation of beta (+, *, -, 0, 1) back along g to alpha and proves selected laws for the
pulled-back operations: commutativity and associativity of + and *, left identities for + and *, the
additive inverse law with the inverse on the right, and left distributivity. Section 3 proves a discrete
fundamental theorem and a straight-line theorem for generated differences and sums: a constant generated
difference means an arithmetic progression in coordinates. Section 4 proves that the mean obtained by
averaging coordinates does not change when the chart is composed with a bijection that commutes with the
averaging (for the midpoint: nonzero rescaling), and 4b that composing with a ring automorphism leaves
all transported ring operations unchanged. Section 5 proves that a minimizer of a positive-weight sum of
two natural-number objectives is Pareto-optimal, and gives a three-point example with a Pareto-optimal
point that no positive weights select. Sections 6 and 7 treat the log chart on the positive reals and
the logit chart on (0,1): the line through x0 has log coordinate log x0 + r t, so the state is x0 *
exp(r t), an exponential has constant log-rate, sigmoid and logit are inverse to each other, and the
chart Euler step stays in the state space.

## Idea of the argument

Many proofs in Sections 2 to 4 compare coordinates. A chart is injective, so two states are equal
exactly when their coordinates are equal; `apply g.injective` and simp lemmas such as `apply_gadd`
reduce the identity to one about coordinates, where it is a base law (for example, transported addition
is commutative because `g x + g y = g y + g x`). Section 5 is a direct inequality argument on natural
numbers. Sections 6 and 7 are real analysis: `Real.exp`, `Real.log` and one derivative.

## What is not proved here

No continuous-time theory of generated derivatives (only the discrete one, plus the log-rate of
exponentials). No accuracy or convergence statement for the chart Euler step: `multiplicativeEuler_pos`
and `logisticEuler_mem` say only that the step stays in the state space, which the type already forces.
For two natural-number-valued objectives, a minimizer of a strictly positive weighted sum is
Pareto-optimal, and an example shows a Pareto point that no such sum selects. The partial converse for
convex problems in [BoydVandenberghe2004], which allows a nonnegative weight vector with at least one
positive component (so, for two objectives, one weight may be zero), is not proved. Only scalings of the
midpoint mean are built as mean-compatible maps.

## How the route compares with the published one

Statements: the ingredients are known, as follows. Non-Newtonian calculus [GrossmanKatz1972] (Sect. 6.8)
applies classical calculus to the coordinate function beta^-1 f alpha, built from an input generator
alpha and an output generator beta, and maps the results back; the transported arithmetic of this file
is the algebraic part of that setting. Quasi-arithmetic means, credited there to Kolmogorov and Nagumo
(1930), and their invariance when the generator g is replaced by a + b g with b nonzero, are stated in
[WikiQuasiArith2026]. Positive-weight scalarization, and a Pareto point it cannot reach (shown in a
figure of a nonconvex achievable set), are in [BoydVandenberghe2004] (Sect. 4.7.4, pp. 178-180). Sigmoid
and logit as inverse functions are in [WikiLogit2026] and [WikiLogistic2026]. A scheme that applies
Euler in log coordinates and exponentiates the numerical output, to obtain positive approximations, is
in [YiHuZhao2020] (Sects. 2 and 4, stochastic setting with truncated coefficients).

Route: for scalarization our proof is the published argument of [BoydVandenberghe2004]: a dominating
point would have a strictly smaller weighted sum. Ours splits it into the two cases of which objective
is strictly smaller, because `Dominates` is stated that way. The counterexample is an explicit
three-point instance with a computation that two linear inequalities are incompatible; the book shows
the same phenomenon in a figure (Fig. 4.9) for a general achievable set, next to a supporting-hyperplane
description of scalarization (eq. 4.61). For the discrete fundamental theorem and the generated mean
invariance we read no published proof of the generated statements. This file proves both composition
identities (`logit_sigmoid` and `sigmoid_logit`); [WikiLogistic2026] proves logistic of logit in a short
argument, and we read no published proof of logit of logistic. In more detail: [WikiIndefProduct2026]
gives the ratio operator and exp of a sum of logs but no telescoping theorem, and [WikiQuasiArith2026]
states the invariance without proof. We did not find the generated discrete fundamental theorem stated
in the sources consulted; it is the ordinary telescoping sum carried through the generator, so we
claim nothing new for it.

## References

* [GrossmanKatz1972] Michael Grossman and Robert Katz, "Non-Newtonian Calculus", ISBN 0912938013.
* [BoydVandenberghe2004] Stephen Boyd and Lieven Vandenberghe, "Convex Optimization", Cambridge
  University Press, 2004, doi:10.1017/CBO9780511804441.
* [WikiQuasiArith2026] Wikipedia contributors, "Quasi-arithmetic mean", Wikipedia, 2026.
* [WikiIndefProduct2026] Wikipedia contributors, "Indefinite product", Wikipedia, 2026.
* [WikiLogit2026] Wikipedia contributors, "Logit", Wikipedia, 2026.
* [WikiLogistic2026] Wikipedia contributors, "Logistic function", Wikipedia, 2026.
* [YiHuZhao2020] Yulian Yi, Yaozhong Hu and Jingjun Zhao, "Positivity preserving logarithmic
  Euler-Maruyama type scheme for stochastic differential equations", arXiv:2010.16321, 2020.
-/

import Mathlib

noncomputable section

open scoped BigOperators

namespace GCC

/-! ## 1. Charts / generators -/

/-- A chart/generator is an equivalence between raw states and coordinates.

`Chart State Coord` is Mathlib's `Equiv`: a bijection with an inverse, and nothing else. There is
no smoothness or topology, so a chart is a global relabelling of the states. Everything below uses
only that it is injective and that `g.symm (g x) = x` and `g (g.symm c) = c`. -/
abbrev Chart (State Coord : Type*) := State ≃ Coord

variable {State Coord α β σ : Type*}

/-- Native straight-line flow induced by a chart.

Add the scalar multiple of `v` by `t` to the coordinate of `x0`, then map back. With the usual
vector-space laws this is the full line through the coordinate of `x0` for nonzero `v` (time `t`
ranges over all reals), and a constant path for `v = 0`. -/
def nativeLine [Add Coord] [SMul ℝ Coord]
    (ψ : Chart State Coord) (x₀ : State) (v : Coord) (t : ℝ) : State :=
  ψ.symm (ψ x₀ + t • v)

/-- Applying `psi` to `nativeLine psi x0 v t` gives the coordinate of `x0` plus the scalar multiple of
`v` by `t`. This holds because `psi` undoes `psi.symm`, which simp finds by unfolding the
definition. It is the simp lemma that lets later proofs forget the chart inverse. -/
@[simp]
theorem apply_nativeLine [Add Coord] [SMul ℝ Coord]
    (ψ : Chart State Coord) (x₀ : State) (v : Coord) (t : ℝ) :
    ψ (nativeLine ψ x₀ v t) = ψ x₀ + t • v := by
  simp [nativeLine]

/-- One explicit Euler step in the selected chart, not raw coordinates.

One explicit Euler step taken in chart coordinates: evaluate the coordinate velocity `V x` at the
current state, scale it by `h`, add it to `psi x`, and map back. With the identity chart on a real
vector space this is the usual Euler step `x + h * V x`, with `h * V x` the scalar multiple of `V
x` by `h`. For the log chart `V` is a log-rate. -/
def chartEuler [Add Coord] [SMul ℝ Coord]
    (ψ : Chart State Coord) (V : State → Coord) (h : ℝ) (x : State) : State :=
  ψ.symm (ψ x + h • V x)

/-- Applying `psi` to the updated state cancels the final inverse chart: the result is the old
coordinate `psi x` plus the scalar multiple of `V x` by `h`. -/
@[simp]
theorem apply_chartEuler [Add Coord] [SMul ℝ Coord]
    (ψ : Chart State Coord) (V : State → Coord) (h : ℝ) (x : State) :
    ψ (chartEuler ψ V h x) = ψ x + h • V x := by
  simp [chartEuler]

/-! ## 2. Transported arithmetic: non-Newtonian arithmetic as conjugation -/

/-- Transported addition: add the coordinates of `x` and `y`, then map back. Its coordinates are the
sum of the coordinates (`apply_gadd`). -/
def gadd [Add β] (g : Chart α β) (x y : α) : α :=
  g.symm (g x + g y)

/-- Transported multiplication: multiply the coordinates, then map back. -/
def gmul [Mul β] (g : Chart α β) (x y : α) : α :=
  g.symm (g x * g y)

/-- Transported negation: negate the coordinate, then map back. -/
def gneg [Neg β] (g : Chart α β) (x : α) : α :=
  g.symm (-(g x))

/-- Transported subtraction: subtract the coordinates, then map back. -/
def gsub [Sub β] (g : Chart α β) (x y : α) : α :=
  g.symm (g x - g y)

/-- Transported zero: the state whose coordinate is `0`. -/
def gzero [Zero β] (g : Chart α β) : α :=
  g.symm 0

/-- Transported one: the state whose coordinate is `1`. -/
def gone [One β] (g : Chart α β) : α :=
  g.symm 1

/-- Applying `g` after a transported sum cancels the inverse chart and leaves the sum of the
coordinates. This rewrite reduces expressions with transported addition to addition of
coordinates. -/
@[simp] theorem apply_gadd [Add β] (g : Chart α β) (x y : α) :
    g (gadd g x y) = g x + g y := by
  simp [gadd]

/-- Applying `g` cancels the inverse chart in `gmul`, leaving the product of the coordinates. -/
@[simp] theorem apply_gmul [Mul β] (g : Chart α β) (x y : α) :
    g (gmul g x y) = g x * g y := by
  simp [gmul]

/-- Applying `g` cancels the inverse chart in `gneg`, leaving the negative of the coordinate. -/
@[simp] theorem apply_gneg [Neg β] (g : Chart α β) (x : α) :
    g (gneg g x) = -(g x) := by
  simp [gneg]

/-- Applying `g` cancels the inverse chart in `gsub`. This is the rewrite used for successive
differences in Section 3. -/
@[simp] theorem apply_gsub [Sub β] (g : Chart α β) (x y : α) :
    g (gsub g x y) = g x - g y := by
  simp [gsub]

/-- Applying `g` to the transported zero cancels the inverse chart and leaves `0`. -/
@[simp] theorem apply_gzero [Zero β] (g : Chart α β) :
    g (gzero g) = 0 := by
  simp [gzero]

/-- Applying `g` to the transported one cancels the inverse chart and leaves `1`. -/
@[simp] theorem apply_gone [One β] (g : Chart α β) :
    g (gone g) = 1 := by
  simp [gone]

/-- Transported addition is commutative when base addition is.

Proof: two states are equal iff their coordinates are (injectivity of the chart); the coordinates
are `g x + g y` and `g y + g x`, equal by `add_comm`. -/
theorem gadd_comm [AddCommMagma β] (g : Chart α β) (x y : α) :
    gadd g x y = gadd g y x := by
  apply g.injective
  simp [add_comm]

/-- Transported addition is associative when base addition is.

Same proof: compare coordinates and use `add_assoc` in the base. -/
theorem gadd_assoc [AddSemigroup β] (g : Chart α β) (x y z : α) :
    gadd g (gadd g x y) z = gadd g x (gadd g y z) := by
  apply g.injective
  simp [gadd, add_assoc]

/-- Transported zero is the identity when base zero is.

Precisely: the transported zero is a left identity for transported addition. Same proof: the
coordinate of the left side is `0 + g x`, which is `g x`. -/
theorem gzero_add [AddZeroClass β] (g : Chart α β) (x : α) :
    gadd g (gzero g) x = x := by
  apply g.injective
  simp [gadd, gzero]

/-- Transported additive inverse is an inverse when the base has additive inverses.

Precisely: adding the transported negative of `x` on the right gives the transported zero. Same
proof: the coordinate of the left side is `g x + -(g x)`, which is `0`. -/
theorem gadd_neg [AddGroup β] (g : Chart α β) (x : α) :
    gadd g x (gneg g x) = gzero g := by
  apply g.injective
  simp [gadd, gneg, gzero]

/-- Transported multiplication is commutative when base multiplication is.

Same proof: compare coordinates and use `mul_comm`. -/
theorem gmul_comm [CommMagma β] (g : Chart α β) (x y : α) :
    gmul g x y = gmul g y x := by
  apply g.injective
  simp [mul_comm]

/-- Transported multiplication is associative when base multiplication is.

Same proof: compare coordinates and use `mul_assoc`. -/
theorem gmul_assoc [Semigroup β] (g : Chart α β) (x y z : α) :
    gmul g (gmul g x y) z = gmul g x (gmul g y z) := by
  apply g.injective
  simp [gmul, mul_assoc]

/-- Transported one is the multiplicative identity when base one is.

Precisely: the transported one is a left identity for transported multiplication. Same proof: the
coordinate of the left side is `1 * g x`, which is `g x`. -/
theorem gone_mul [MulOneClass β] (g : Chart α β) (x : α) :
    gmul g (gone g) x = x := by
  apply g.injective
  simp [gmul, gone]

/-- Transported multiplication distributes over transported addition on the left. In coordinates the
two sides are `g x * (g y + g z)` and `g x * g y + g x * g z`, equal by `left_distrib`. Only this
law is stated here, not the other ring axioms in this form. -/
theorem gmul_gadd [NonUnitalNonAssocSemiring β] (g : Chart α β) (x y z : α) :
    gmul g x (gadd g y z) = gadd g (gmul g x y) (gmul g x z) := by
  apply g.injective
  simp [gmul, gadd, left_distrib]

/-! ## 3. Discrete generated calculus -/

-- Note on gdiff: in coordinates its value is the ordinary difference `g (f (n+1)) - g (f n)`.
/-- Discrete g-derivative: `Δ_g f n = f(n+1) ⊖_g f(n)`. -/
def gdiff [Sub β] (g : Chart α β) (f : ℕ → α) (n : ℕ) : α :=
  gsub g (f (n + 1)) (f n)

/-- Discrete g-integral: generated running sum.

Start at the transported zero. For each index `k` from `0` through `n-1`, add `f k` on the right
of the running result with `gadd`. When `n = 0` the result is the starting value. It is defined by
recursion on `n`. -/
def gsum [Zero β] [Add β] (g : Chart α β) (f : ℕ → α) : ℕ → α
  | 0     => gzero g
  | n + 1 => gadd g (gsum g f n) (f n)

/-- The empty generated sum is the transported zero (the definition). -/
@[simp] theorem gsum_zero [Zero β] [Add β] (g : Chart α β) (f : ℕ → α) :
    gsum g f 0 = gzero g := rfl

/-- One more term is added with transported addition (the definition). -/
@[simp] theorem gsum_succ [Zero β] [Add β] (g : Chart α β) (f : ℕ → α) (n : ℕ) :
    gsum g f (n + 1) = gadd g (gsum g f n) (f n) := rfl

/-- Fundamental theorem of discrete g-calculus: generated sums of generated
successive differences telescope.

Why it is true: in coordinates the running sum is the ordinary sum of the differences `g (f (k+1))
- g (f k)` for `k < n`, and this telescopes to `g (f n) - g (f 0)`. Commutativity of the
coordinate group lets the two copies of the current coordinate sit next to each other with
opposite signs and cancel; `f` is an arbitrary sequence of states. For `n = 0` both sides are the
transported zero. For the log chart on positive reals the left side is a product of ratios and the
statement is that the ratios telescope; that instance is not stated in this file. This is a
discrete analogue of the fundamental theorem of calculus; see the header for the comparison with
[WikiIndefProduct2026]. -/
theorem gFTC [AddCommGroup β] (g : Chart α β) (f : ℕ → α) (n : ℕ) :
    gsum g (gdiff g f) n = gsub g (f n) (f 0) := by
  -- induct on the number of terms `n`; both cases are proved by comparing coordinates.
  induction n with
  | zero =>
      -- n = 0: the running sum is the transported zero and `f 0` minus `f 0` is also the
      -- transported zero, since `x - x = 0` in the coordinates; simp checks this.
      apply g.injective
      simp [gsub]
  | succ n ih =>
      apply g.injective
      -- the induction hypothesis in coordinates: `g (gsum g (gdiff g f) n) = g (f n) - g (f 0)`,
      -- obtained by applying `g` to both sides.
      have ihc : g (gsum g (gdiff g f) n) = g (f n) - g (f 0) := by
        simpa [gsub] using congrArg g ih
      -- n + 1: the new coordinate is `(g (f n) - g (f 0)) + (g (f (n+1)) - g (f n))`; the `g (f n)`
      -- terms cancel, leaving `g (f (n+1)) - g (f 0)`. simp, with the induction hypothesis,
      -- finishes this identity in an additive commutative group.
      simp [gdiff, gsub, gadd, ihc]

/-- Arithmetic progression in the base.

Starting at `b`, add `c` on the right at each step. The first terms are `b`, `b + c` and `(b + c)
+ c`. -/
def aprog [Add β] (b c : β) : ℕ → β
  | 0     => b
  | n + 1 => aprog b c n + c

/-- The first term of the progression is `b` (the definition). -/
@[simp] theorem aprog_zero [Add β] (b c : β) : aprog b c 0 = b := rfl

/-- Each term is the previous term plus `c` (the definition). -/
@[simp] theorem aprog_succ [Add β] (b c : β) (n : ℕ) :
    aprog b c (n + 1) = aprog b c n + c := rfl

/-- Constant generated derivative implies arithmetic progression in coordinates.

Why it is true: the hypothesis says that each generated difference is the state with coordinate
`c`, i.e. `g (f (n+1)) - g (f n) = c`; solving for the next coordinate gives `g (f (n+1)) = g (f
n) + c`, and induction on `n` shows the coordinates form the progression starting at `g (f 0)`.
The base needs to be an additive commutative group for the rearrangements. -/
theorem const_gdiff [AddCommGroup β] (g : Chart α β) (f : ℕ → α) (c : β)
    (h : ∀ n, gdiff g f n = g.symm c) :
    ∀ n, g (f n) = aprog (g (f 0)) c n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      -- apply `g` to the hypothesis at `n`: the difference of the next and current coordinates
      -- equals `c`.
      have key : g (f (n + 1)) - g (f n) = c := by
        simpa [gdiff, gsub] using congrArg g (h n)
      -- solve for the next coordinate: `a = (a - b) + b` is an identity of abelian groups (`abel`),
      -- then replace `a - b` by `c` and swap the two summands.
      have step : g (f (n + 1)) = g (f n) + c := by
        calc
          g (f (n + 1)) = (g (f (n + 1)) - g (f n)) + g (f n) := by abel
          _ = c + g (f n) := by rw [key]
          _ = g (f n) + c := by abel
      -- assemble the induction step: the next coordinate is the current one plus `c`, the current
      -- one is the progression's term by the induction hypothesis, and adding `c` is the next term
      -- by the definition of `aprog`.
      calc
        g (f (n + 1)) = g (f n) + c := step
        _ = aprog (g (f 0)) c n + c := by rw [ih]
        _ = aprog (g (f 0)) c (n + 1) := rfl

/-- Arithmetic progression in coordinates implies constant generated derivative.

Why it is true: write `a` for the coordinate of `f n`. The progression makes the next coordinate
`a + c`, so the difference of the two coordinates is `(a + c) - a = c`, and injectivity of the
chart identifies the generated difference with the state `g.symm c`. -/
theorem aprog_const_gdiff [AddCommGroup β] (g : Chart α β) (f : ℕ → α) (c : β)
    (h : ∀ n, g (f n) = aprog (g (f 0)) c n) :
    ∀ n, gdiff g f n = g.symm c := by
  intro n
  apply g.injective
  simp [gdiff, gsub, h (n + 1), h n, aprog_succ]

/-- Straight-line theorem, exact iff form.

Hypotheses: the coordinate type is an additive commutative group; `c` is any coordinate and the
constant derivative is written as the state `g.symm c`. For the log chart (not instantiated here),
a positive sequence has constant successive ratio `exp c` exactly when `f n = f 0 * exp (n * c)`
for all `n`. -/
theorem const_gdiff_iff [AddCommGroup β] (g : Chart α β) (f : ℕ → α) (c : β) :
    (∀ n, gdiff g f n = g.symm c)
      ↔
    (∀ n, g (f n) = aprog (g (f 0)) c n) := by
  constructor
  · exact const_gdiff g f c
  · exact aprog_const_gdiff g f c

/-! ## 4. Generated means and re-coordinatization invariance -/

/-- A base mean; no order/topology assumptions yet.

A base mean is an operation `m` together with two proofs: `m a a = a` (idempotent) and `m a b = m
b a` (symmetric). No order, monotonicity or continuity is assumed, so this is more general than
the real quasi-arithmetic means of [WikiQuasiArith2026], where the coordinate type is the image
interval of the generator and `m` is the usual midpoint on it. -/
structure BMean (β : Type*) where
  m    : β → β → β
  idem : ∀ a, m a a = a
  comm : ∀ a b, m a b = m b a

/-- Quasi-arithmetic/generated mean.

Apply the chart to both states, combine the coordinates with `M.m`, and map back with the inverse
chart. A continuous injective generator `g` on a real interval is a bijection onto its image
interval; taking `M.m` to be the midpoint on that image gives the two-input quasi-arithmetic
(Kolmogorov-Nagumo) mean [WikiQuasiArith2026]. Here `g` is any bijection, so no such property is
assumed. For the log chart and the midpoint the result is the geometric mean (not stated in this
file). -/
def gmean (g : Chart α β) (M : BMean β) (x y : α) : α :=
  g.symm (M.m (g x) (g y))

/-- The mean of `x` with itself is `x`: the coordinate of the left side is `M.m (g x) (g x)`, which is
`g x` by idempotence of `M`. -/
@[simp] theorem gmean_idem (g : Chart α β) (M : BMean β) (x : α) :
    gmean g M x x = x := by
  apply g.injective
  simp [gmean, M.idem]

/-- The coordinates of the two generated means agree by `M.comm`; injectivity of the chart gives
equality of the states. -/
 theorem gmean_comm (g : Chart α β) (M : BMean β) (x y : α) :
    gmean g M x y = gmean g M y x := by
  apply g.injective
  simp [gmean, M.comm]

/-- An automorphism of the coordinate base compatible with the selected mean.

`compat` says `M.m (e.equiv a) (e.equiv b) = e.equiv (M.m a b)`: the bijection `equiv` can be
moved in and out of the mean. For the midpoint mean on the reals, `x |-> c * x` with `c` nonzero
is such a map (see `scaleMeanAuto`), and so is a translation `x |-> x + a`, which is not built in
this file. -/
structure MeanAuto (β : Type*) (M : BMean β) where
  equiv  : β ≃ β
  compat : ∀ a b, M.m (equiv a) (equiv b) = equiv (M.m a b)

/-- Post-compose a chart with a coordinate automorphism.

The new chart sends `x` to `e (g x)`: the old coordinate relabelled by `e`. -/
def recoord {M : BMean β} (g : Chart α β) (e : MeanAuto β M) : Chart α β :=
  g.trans e.equiv

/-- Mean-compatible re-coordinatization leaves the generated mean unchanged.

Hypotheses: `e` commutes with `M`. Why it is true: write `E` for `e.equiv`. In the new chart the
coordinates `E (g x)` and `E (g y)` are averaged with `M.m`; by compatibility the result is `E
(M.m (g x) (g y))`, and mapping back first undoes `E` and then `g`. This is the invariance stated
for affinely related generators in [WikiQuasiArith2026], proved here for any bijection that
commutes with the chosen base mean. The converse (equal means force a relation between charts) is
not proved.

This is the mathematical φ-demotion pattern: only invariants survive chart change. -/
theorem gmean_recoord {M : BMean β} (g : Chart α β) (e : MeanAuto β M)
    (x y : α) : gmean (recoord g e) M x y = gmean g M x y := by
  -- unfold both generated means and the composed chart; then compatibility pulls `e` out of `M`,
  -- and `e.symm (e z) = z` cancels the relabelling.
  simp only [gmean, recoord, Equiv.trans_apply, Equiv.symm_trans_apply]
  rw [e.compat]
  simp

/-- The midpoint base mean on reals.

Idempotence is `(a + a) / 2 = a` and symmetry is `a + b = b + a`; `ring` checks both identities. -/
def midpointMean : BMean ℝ where
  m a b := (a + b) / 2
  idem := by intro a; ring
  comm := by intro a b; ring

/-- Nonzero rescaling of coordinates preserves the midpoint mean. This is the

The inverse of `x |-> c * x` is `y |-> y / c`, and this needs `c` nonzero. Compatibility says that
scaling the average of `a` and `b` is the average of the scaled values, `(c * a + c * b) / 2 = c *
((a + b) / 2)`.

formal version of “log base is not observable” for generated midpoint means. -/
def scaleMeanAuto (c : ℝ) (hc : c ≠ 0) : MeanAuto ℝ midpointMean where
  equiv :=
    { toFun := fun x => c * x
      invFun := fun y => y / c
      left_inv := by
        -- first inverse law: dividing `c * x` by `c` gives `x`, using `c` nonzero; `field_simp`
        -- clears the division.
        intro x
        field_simp [hc]
      right_inv := by
        -- second inverse law: `c * (y / c) = y`, again using `c` nonzero.
        intro y
        field_simp [hc] }
  compat := by
    intro a b
    -- unfold the midpoint mean; the goal is then the identity `(c * a + c * b) / 2 = c * ((a + b) /
    -- 2)`, which `field_simp` checks.
    dsimp [midpointMean]
    field_simp [hc]

/-- Generated midpoint means are invariant under nonzero coordinate rescaling.

Hypotheses: `g` is any chart into the reals and `c` is a nonzero constant. For a real logarithm
with base `b > 0`, `b != 1`, the logarithm to base `b` is the natural-log chart rescaled by `1 /
ln b`, a nonzero constant, so the generated midpoint mean does not depend on the base (this
instance is not stated in the file). -/
theorem gmean_scale_recoord (g : Chart α ℝ) (c : ℝ) (hc : c ≠ 0) (x y : α) :
    gmean (recoord g (scaleMeanAuto c hc)) midpointMean x y =
      gmean g midpointMean x y := by
  exact gmean_recoord g (scaleMeanAuto c hc) x y

/-! ### 4b. Operation-compatible re-coordinatization

Mean compatibility is not ring compatibility.  The Mathlib layer expresses a
different operation-wise certificate (not a stronger one) with `RingEquiv` rather than a bespoke
`RingAuto` shim.
-/

/-- Post-compose a chart with a ring automorphism of the coordinate base.

Compose the chart with a ring automorphism of the coordinate type (Mathlib's `RingEquiv`). The
lemmas below use only that `e` preserves each arithmetic operation. This is a different condition
from `MeanAuto`: ring preservation does not by itself imply compatibility with a given `BMean`.
Conversely, every real translation preserves the midpoint, but a nonzero translation does not fix
zero, so it is not a ring map. -/
def recoordRing [Semiring β] (g : Chart α β) (e : β ≃+* β) : Chart α β :=
  g.trans e.toEquiv

/-- In the new chart the old sum has coordinate `e (g x + g y)`, and the new sum has coordinate `e (g
x) + e (g y)`. They agree because `e` preserves addition; injectivity of the new chart then gives
equality of the states. -/
@[simp]
theorem gadd_recoordRing [Semiring β] (g : Chart α β) (e : β ≃+* β) (x y : α) :
    gadd (recoordRing g e) x y = gadd g x y := by
  apply (recoordRing g e).injective
  simp [recoordRing, gadd]

/-- Transported multiplication does not change under a ring recoordinatization, since `e` preserves
multiplication. -/
@[simp]
theorem gmul_recoordRing [Semiring β] (g : Chart α β) (e : β ≃+* β) (x y : α) :
    gmul (recoordRing g e) x y = gmul g x y := by
  apply (recoordRing g e).injective
  simp [recoordRing, gmul]

/-- The transported zero does not change, since `e` sends `0` to `0`. -/
@[simp]
theorem gzero_recoordRing [Semiring β] (g : Chart α β) (e : β ≃+* β) :
    gzero (recoordRing g e) = gzero g := by
  apply (recoordRing g e).injective
  simp [recoordRing, gzero]

/-- The transported one does not change, since `e` sends `1` to `1`. -/
@[simp]
theorem gone_recoordRing [Semiring β] (g : Chart α β) (e : β ≃+* β) :
    gone (recoordRing g e) = gone g := by
  apply (recoordRing g e).injective
  simp [recoordRing, gone]

/-- Transported negation does not change, since `e` preserves negation; the statement assumes a ring
so that negation exists. -/
@[simp]
theorem gneg_recoordRing [Ring β] (g : Chart α β) (e : β ≃+* β) (x : α) :
    gneg (recoordRing g e) x = gneg g x := by
  apply (recoordRing g e).injective
  simp [recoordRing, gneg]

/-- Transported subtraction does not change, since `e` preserves subtraction. -/
@[simp]
theorem gsub_recoordRing [Ring β] (g : Chart α β) (e : β ≃+* β) (x y : α) :
    gsub (recoordRing g e) x y = gsub g x y := by
  apply (recoordRing g e).injective
  simp [recoordRing, gsub]

/-! ## 5. Pareto frontier discipline -/

/-- `y` dominates `x`: lower-or-equal on both objectives and strictly lower on one.

Here both objectives are to be minimized, and `Dominates f1 f2 y x` reads: `y` is at least as good
as `x` on both and strictly better on at least one. The objectives take natural-number values. -/
def Dominates (f₁ f₂ : σ → ℕ) (y x : σ) : Prop :=
  f₁ y ≤ f₁ x ∧ f₂ y ≤ f₂ x ∧ (f₁ y < f₁ x ∨ f₂ y < f₂ x)

/-- Pareto optimality for two discrete objectives.

`x` is Pareto-optimal when no point dominates it, i.e. no point improves one objective without
making the other worse. -/
def ParetoOptimal (f₁ f₂ : σ → ℕ) (x : σ) : Prop :=
  ¬ ∃ y, Dominates f₁ f₂ y x

/-- Weighted scalarization of two objectives.

The scalarized objective is `w1 * f1 x + w2 * f2 x`; minimizing it for a fixed pair of weights is
the weighted-sum method [BoydVandenberghe2004] (Sect. 4.7.4, eq. 4.60). -/
def scalarize (w₁ w₂ : ℕ) (f₁ f₂ : σ → ℕ) (x : σ) : ℕ :=
  w₁ * f₁ x + w₂ * f₂ x

/-- Soundness of scalarization: a positive-weight scalarized minimizer is Pareto-optimal.

Hypotheses: both weights are positive and `x` minimizes the scalarized objective over the whole
state type. Why it is true: if `y` dominated `x`, the weighted sum at `y` would be strictly
smaller, because positive weights keep a strict improvement strict and a non-worsening non-worse.
This is the argument in [BoydVandenberghe2004] (Sect. 4.7.4, p. 178) for strictly positive weight
vectors; here it is done separately for the two ways `y` can be strictly better. -/
theorem scalarized_min_is_pareto {f₁ f₂ : σ → ℕ} {w₁ w₂ : ℕ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) {x : σ}
    (hmin : ∀ y, scalarize w₁ w₂ f₁ f₂ x ≤ scalarize w₁ w₂ f₁ f₂ y) :
    ParetoOptimal f₁ f₂ x := by
  -- suppose, for contradiction, that some `y` dominates `x`.
  intro hex
  rcases hex with ⟨y, hle₁, hle₂, hstrict⟩
  -- minimality of `x`, compared with `y`: the weighted sum at `x` is at most the weighted sum at
  -- `y`.
  have hy := hmin y
  unfold scalarize at hy
  -- domination says one of the two objectives improves strictly; take the two cases.
  cases hstrict with
  | inl hlt₁ =>
      -- `f1` improves strictly and the weight is positive, so the weighted first term is strictly
      -- smaller at `y`.
      have s₁ : w₁ * f₁ y < w₁ * f₁ x := Nat.mul_lt_mul_of_pos_left hlt₁ hw₁
      -- the second objective does not get worse, and multiplying by a weight keeps `<=`.
      have s₂ : w₂ * f₂ y ≤ w₂ * f₂ x := Nat.mul_le_mul_left w₂ hle₂
      -- the three linear facts (minimality, one strict term, one non-strict term) add up to `sum at
      -- y < sum at x <= sum at y`, a contradiction; omega checks this linear arithmetic over the
      -- naturals, treating the products as unknowns.
      omega
  -- second case: the same argument with the roles of the two objectives swapped.
  | inr hlt₂ =>
      have s₁ : w₁ * f₁ y ≤ w₁ * f₁ x := Nat.mul_le_mul_left w₁ hle₁
      have s₂ : w₂ * f₂ y < w₂ * f₂ x := Nat.mul_lt_mul_of_pos_left hlt₂ hw₂
      omega

/-- Three-point nonconvex frontier counterexample.

The three alternatives used to show that positive weighted sums can miss a Pareto point. -/
inductive Triad where
  | left
  | middle
  | right
  deriving DecidableEq, Repr

open Triad

/-- First objective in the three-point example. -/
def bad_f₁ : Triad → ℕ
  | left   => 0
  | middle => 60
  | right  => 100

/-- Second objective in the three-point example. -/
def bad_f₂ : Triad → ℕ
  | left   => 100
  | middle => 60
  | right  => 0

/-- The middle point is Pareto-optimal.

In the plane of the two objectives the points are (0,100), (60,60) and (100,0). Left improves `f1`
but worsens `f2`, right improves `f2` but worsens `f1`, and the middle does not strictly improve
on itself. These are the three cases of the proof. -/
theorem middle_pareto : ParetoOptimal bad_f₁ bad_f₂ middle := by
  intro h
  rcases h with ⟨y, hdom⟩
  cases y <;> simp [Dominates, bad_f₁, bad_f₂] at hdom

/-- But no positive linear scalarization selects the middle point.

Why it is true: if the middle minimized `w1 * f1 + w2 * f2`, then `60 * (w1 + w2) <= 100 * w2` and
`60 * (w1 + w2) <= 100 * w1`; these give `3 * w1 <= 2 * w2` and `3 * w2 <= 2 * w1`, hence `w1 =
0`, contradicting `0 < w1`. Adding the two inequalities gives `3 * (w1 + w2) <= 2 * (w1 + w2)`, so
both natural weights are zero; the second positivity hypothesis is not used by the proof (the
build reports it unused) and is kept in the statement. Geometrically, the midpoint of the two
outer points is (50,50), strictly below (60,60) in both objectives; for positive weights its score
is the average of the two outer scores and is strictly smaller than the middle score, so one outer
point beats the middle. This illustrates the limitation shown in Fig. 4.9 (p. 179) of
[BoydVandenberghe2004]. -/
theorem middle_not_scalar_min {w₁ w₂ : ℕ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    ¬ (∀ y, scalarize w₁ w₂ bad_f₁ bad_f₂ middle
          ≤ scalarize w₁ w₂ bad_f₁ bad_f₂ y) := by
  intro hmin
  have hL := hmin left
  have hR := hmin right
  simp only [scalarize, bad_f₁, bad_f₂] at hL hR
  -- the two inequalities force `w1 <= 0`, against the hypothesis `0 < w1`; omega checks this linear
  -- arithmetic.
  omega

/-! ## 6. Positive real log chart: the analytic laboratory begins here -/

/-- Positive real state space.

The state space for multiplicative (geometric) dynamics: reals strictly greater than zero. -/
abbrev PosReal : Type := {x : ℝ // 0 < x}

/-- The logarithmic chart on positive reals.

The chart is `x |-> log x` with inverse `z |-> exp z`. The two inverse laws are `Real.exp_log` for
positive `x` and `Real.log_exp`. -/
def logChart : Chart PosReal ℝ where
  toFun x := Real.log x.1
  invFun z := ⟨Real.exp z, Real.exp_pos z⟩
  left_inv := by
    intro x
    -- equality of two positive reals is equality of their underlying reals; `exp (log x) = x` since
    -- `x > 0`.
    ext
    exact Real.exp_log x.property
  right_inv := by
    intro z
    exact Real.log_exp z

/-- A native line in log coordinates; in ordinary coordinates this is exponential.

In ordinary coordinates the value is `x0 * exp (r * t)` (see `geometricLine_eq_expFlow`). -/
def geometricLine (x₀ : PosReal) (r t : ℝ) : PosReal :=
  nativeLine logChart x₀ r t

/-- Log coordinates make geometric lines additive.

The log coordinate of the geometric line is affine in time, with initial value `log x0` and slope
`r`. This is `apply_nativeLine` for the log chart, with the scalar action written as
multiplication. -/
theorem geometricLine_logCoord (x₀ : PosReal) (r t : ℝ) :
    logChart (geometricLine x₀ r t) = logChart x₀ + t * r := by
  simpa [geometricLine, smul_eq_mul] using
    apply_nativeLine (ψ := logChart) (x₀ := x₀) (v := r) (t := t)

/-- Multiplicative/geometric Euler step: positivity is carried by the chart.

Here `g` is a log-rate field. The step sends `x` to `exp (log x + h * g x)`, i.e. `x * exp (h * g
x)`; that rewriting is not stated in the file. -/
def multiplicativeEuler (g : PosReal → ℝ) (h : ℝ) (x : PosReal) : PosReal :=
  chartEuler logChart g h x

/-- The multiplicative Euler step cannot leave positive reals.

This holds for every step size `h` and every field `g`, and it holds because the result lies in
the subtype of positive reals; the proof is the subtype's own property. It says nothing about
accuracy. The same mechanism, applying a log transform and then an Euler-type scheme in the new
coordinates, is used to keep SDE approximations positive in [YiHuZhao2020] (Sects. 2 and 4). -/
theorem multiplicativeEuler_pos (g : PosReal → ℝ) (h : ℝ) (x : PosReal) :
    0 < (multiplicativeEuler g h x).1 := by
  exact (multiplicativeEuler g h x).property


/-! ## 7. Discharged analytic obligations

These are the former named obligations from `GCC_Analysis_Obligations.lean`,
now placed in the Mathlib laboratory where the required real-analysis API lives.
-/

/-- Exponential/geometric line through a positive real state.

The exponential line `t |-> x0 * exp (r * t)`. Both factors are strictly positive, so the product
is, which gives the proof field. -/
def expFlow (x₀ : PosReal) (r : ℝ) (t : ℝ) : PosReal :=
  ⟨x₀.1 * Real.exp (r * t), mul_pos x₀.property (Real.exp_pos _)⟩

/-- Log-coordinate rate of change.

This is the derivative of the log of `f`. Where `f` is differentiable and positive, the chain rule
gives `f' / f`, the logarithm of the geometric derivative `exp (f' / f)` of [GrossmanKatz1972].
When `s |-> log (f s)` has no derivative at `t`, `deriv` returns `0` by convention, so a returned
zero alone does not establish differentiability. -/
def logRate (f : ℝ → PosReal) (t : ℝ) : ℝ :=
  deriv (fun s => Real.log (f s).1) t

/-- Exponentials have constant log-rate.

Hypotheses: none beyond `x0 > 0` (built into `PosReal`); the derivative exists because the log of
an exponential line is affine in `t`. -/
theorem logRate_expFlow (x₀ : PosReal) (r t : ℝ) :
    logRate (expFlow x₀ r) t = r := by
  unfold logRate
  -- the log of `x0 * exp (r * s)` is `log x0 + r * s`: the log of a product is the sum of the logs
  -- (both factors nonzero), and `log (exp u) = u`.
  have hfun : (fun s : ℝ => Real.log ((expFlow x₀ r s).1))
      = fun s : ℝ => Real.log x₀.1 + r * s := by
    funext s
    change Real.log (x₀.1 * Real.exp (r * s)) = Real.log x₀.1 + r * s
    rw [Real.log_mul (ne_of_gt x₀.property) (Real.exp_ne_zero _), Real.log_exp]
  rw [hfun]
  -- the derivative of `s |-> r * s` is `r` (constant multiple rule).
  have hlin : HasDerivAt (fun s : ℝ => r * s) r t := by
    simpa using (HasDerivAt.const_mul r (hasDerivAt_id t))
  -- adding a constant does not change the derivative, so the derivative of the affine function is
  -- `r`; `HasDerivAt.deriv` extracts the value.
  have h : HasDerivAt (fun s : ℝ => Real.log x₀.1 + r * s) r t :=
    hlin.const_add (Real.log x₀.1)
  exact h.deriv

/-- The native log-chart line is the exponential flow.

The proof unfolds the native line: `exp (log x0 + t * r) = exp (log x0) * exp (t * r) = x0 * exp
(r * t)`, using `exp_add`, `exp_log` for `x0 > 0` and a reordering of the product. Commutativity
of multiplication reorders the factors inside the exponential. (The build reports two of the
listed simp rules as unused.) -/
theorem geometricLine_eq_expFlow (x₀ : PosReal) (r t : ℝ) :
    geometricLine x₀ r t = expFlow x₀ r t := by
  apply Subtype.ext
  simp [geometricLine, nativeLine, logChart, expFlow, smul_eq_mul,
    Real.exp_add, Real.exp_log x₀.property, mul_comm, mul_left_comm, mul_assoc]

/-- Exponentials, stated on the lab's canonical `geometricLine`, have constant
log-rate `r`.

Same statement as `logRate_expFlow`, for the line written as a native line of the log chart; the
two functions of `t` are equal by the previous theorem. -/
theorem logRate_geometricLine (x₀ : PosReal) (r t : ℝ) :
    logRate (geometricLine x₀ r) t = r := by
  have h : geometricLine x₀ r = expFlow x₀ r :=
    funext (geometricLine_eq_expFlow x₀ r)
  rw [h]
  exact logRate_expFlow x₀ r t

/-- The open unit interval.

The state space for bounded dynamics. -/
abbrev OpenUnit : Type := {x : ℝ // 0 < x ∧ x < 1}

/-- Logistic sigmoid.

This is the standard logistic function `1 / (1 + exp (-z))` [WikiLogistic2026]. -/
def sigmoid (z : ℝ) : ℝ :=
  (1 + Real.exp (-z))⁻¹

/-- Logit coordinate on the open unit interval.

This is the log-odds `log (x / (1 - x))` [WikiLogit2026]. The subtype keeps `x` strictly inside
`(0,1)`, so the quotient is positive. -/
def logit (x : OpenUnit) : ℝ :=
  Real.log (x.1 / (1 - x.1))

/-- Sigmoid maps real coordinates into `(0,1)`.

Why it is true: let `u = exp (-z) > 0`. The reciprocal of `1 + u` is positive. For the upper
bound, `1 - sigmoid z = 1 - 1 / (1 + u) = u / (1 + u) > 0`. -/
theorem sigmoid_mem_openUnit (z : ℝ) :
    0 < sigmoid z ∧ sigmoid z < 1 := by
  unfold sigmoid
  have hu_pos : (0 : ℝ) < Real.exp (-z) := Real.exp_pos _
  have hden_pos : (0 : ℝ) < 1 + Real.exp (-z) := by positivity
  have hden_ne : 1 + Real.exp (-z) ≠ 0 := ne_of_gt hden_pos
  -- algebra: `1 - 1 / (1 + u) = u / (1 + u)` with `u = exp (-z)`; `field_simp` clears denominators
  -- and `ring` checks the identity.
  have hsub_eq :
      1 - (1 + Real.exp (-z))⁻¹ = Real.exp (-z) / (1 + Real.exp (-z)) := by
    field_simp [hden_ne]
    ring
  -- so `1 - sigmoid z` is a quotient of positive numbers, hence positive.
  have hsub_pos : (0 : ℝ) < 1 - (1 + Real.exp (-z))⁻¹ := by
    rw [hsub_eq]
    exact div_pos hu_pos hden_pos
  -- positive: the inverse of a positive number; below one: from `1 - sigmoid z > 0` by `linarith`.
  constructor
  · exact inv_pos.mpr hden_pos
  · linarith [hsub_pos]

/-- Sigmoid as a map into the open unit interval.

The values of `sigmoid` bundled with the proof that they lie in `(0,1)`. -/
def sigmoidToOpenUnit (z : ℝ) : OpenUnit :=
  ⟨sigmoid z, sigmoid_mem_openUnit z⟩

/-- Logit after sigmoid is the identity.

Why it is true: with `u = exp (-z)`, `sigmoid z = 1 / (1 + u)` and `1 - sigmoid z = u / (1 + u)`,
so the odds are `1 / u = exp z` and the log of that is `z`. This is the statement that logit
inverts the logistic function [WikiLogit2026]. -/
theorem logit_sigmoid (z : ℝ) :
    logit (sigmoidToOpenUnit z) = z := by
  unfold logit sigmoidToOpenUnit sigmoid
  dsimp
  have hu_pos : (0 : ℝ) < Real.exp (-z) := Real.exp_pos _
  have hu_ne : Real.exp (-z) ≠ 0 := Real.exp_ne_zero _
  have hden_pos : (0 : ℝ) < 1 + Real.exp (-z) := by positivity
  have hden_ne : 1 + Real.exp (-z) ≠ 0 := ne_of_gt hden_pos
  -- same identity as in `sigmoid_mem_openUnit`: `1 - 1 / (1 + u) = u / (1 + u)`.
  have hsub_eq :
      1 - (1 + Real.exp (-z))⁻¹ = Real.exp (-z) / (1 + Real.exp (-z)) := by
    field_simp [hden_ne]
    ring
  have hsub_pos : (0 : ℝ) < 1 - (1 + Real.exp (-z))⁻¹ := by
    rw [hsub_eq]
    exact div_pos hu_pos hden_pos
  have hsub_ne : 1 - (1 + Real.exp (-z))⁻¹ ≠ 0 := ne_of_gt hsub_pos
  -- the odds: with the earlier identity they are `1 / u`; here `field_simp` clears the denominators
  -- in the original expression, using the nonzero facts above, and `ring` finishes the polynomial
  -- equality.
  have key :
      ((1 + Real.exp (-z))⁻¹) / (1 - (1 + Real.exp (-z))⁻¹)
        = (Real.exp (-z))⁻¹ := by
    field_simp [hden_ne, hsub_ne, hu_ne]
    ring
  -- the log of `1 / u` is minus the log of `u`, and `log (exp (-z)) = -z`; the remaining `- (-z) =
  -- z` is `ring`.
  rw [key, Real.log_inv, Real.log_exp]
  ring

/-- Sigmoid after logit is the identity on the open unit interval.

Why it is true: with `q = x / (1 - x)`, `exp (-log q) = 1 / q = (1 - x) / x`, so `sigmoid (logit
x) = 1 / (1 + (1 - x) / x)`, and `1 + (1 - x) / x = 1 / x`. Hypothesis: `0 < x < 1`, which is what
the subtype provides. -/
theorem sigmoid_logit (x : OpenUnit) :
    sigmoid (logit x) = x.1 := by
  rcases x with ⟨x, hx⟩
  rcases hx with ⟨h0, h1⟩
  unfold sigmoid logit
  dsimp
  have hden_pos : (0 : ℝ) < 1 - x := sub_pos.mpr h1
  have hq : (0 : ℝ) < x / (1 - x) := div_pos h0 hden_pos
  -- `exp (-log q) = (exp (log q))^-1 = q^-1 = (1 - x) / x`, using that `q` is positive.
  rw [Real.exp_neg, Real.exp_log hq, inv_div]
  have hx_ne : x ≠ 0 := ne_of_gt h0
  have hfrac_pos : (0 : ℝ) < (1 - x) / x := div_pos hden_pos h0
  have hbig_pos : (0 : ℝ) < 1 + (1 - x) / x := by
    linarith [hfrac_pos]
  have hbig_ne : 1 + (1 - x) / x ≠ 0 := ne_of_gt hbig_pos
  -- `1 + (1 - x) / x` is `1 / x` (here `x` is nonzero), so its inverse is `x`; `field_simp` and
  -- `ring` check the identity.
  field_simp [hx_ne, hbig_ne]
  ring

/-- Chart-level inverse: sigmoid after logit is the identity on `OpenUnit`.

The previous theorem gives equality of the underlying reals; `Subtype.ext` lifts it to the bundled
points, which is the left inverse law of the chart below. -/
theorem sigmoidToOpenUnit_logit (x : OpenUnit) :
    sigmoidToOpenUnit (logit x) = x := by
  exact Subtype.ext (sigmoid_logit x)

/-- The logit chart `(0,1) ≃ ℝ`. Bounded states now have an honest coordinate
instrument, parallel to `logChart` for positive states.

The chart is `logit`, with inverse `sigmoidToOpenUnit`; its two inverse laws are `logit_sigmoid`
and `sigmoidToOpenUnit_logit`. -/
def logitChart : Chart OpenUnit ℝ where
  toFun := logit
  invFun := sigmoidToOpenUnit
  left_inv := sigmoidToOpenUnit_logit
  right_inv := logit_sigmoid

/-- A native line in logit coordinates: logistic-coordinate straight motion.

In ordinary coordinates this is the curve `sigmoid (logit x0 + t * v)`. Since the derivative of
`sigmoid z` is `sigmoid z * (1 - sigmoid z)`, the chain rule gives `x' = v * x * (1 - x)`, the
logistic ODE; the file proves the coordinate formula and leaves that derivative calculation
informal. -/
def logisticLine (x₀ : OpenUnit) (v t : ℝ) : OpenUnit :=
  nativeLine logitChart x₀ v t

/-- Logit coordinates make logistic lines additive: the bounded sibling of
`geometricLine_logCoord`.

The logit coordinate of the logistic line is affine in time, with initial value `logitChart x0`
and slope `v`. This is `apply_nativeLine` for the logit chart. -/
theorem logisticLine_logitCoord (x₀ : OpenUnit) (v t : ℝ) :
    logitChart (logisticLine x₀ v t) = logitChart x₀ + t * v := by
  simpa [logisticLine, smul_eq_mul] using
    apply_nativeLine (ψ := logitChart) (x₀ := x₀) (v := v) (t := t)

/-- Logistic Euler step: boundedness is carried by the chart.

The step sends `x` to `sigmoid (logit x + h * g x)`. -/
def logisticEuler (g : OpenUnit → ℝ) (h : ℝ) (x : OpenUnit) : OpenUnit :=
  chartEuler logitChart g h x

/-- The logistic Euler step cannot leave `(0,1)`. Illegal bounded states are
unrepresentable by construction.

As for the multiplicative step, this holds for every `h` and `g` because the result is a point of
the subtype `OpenUnit`; it is not a statement about accuracy. -/
theorem logisticEuler_mem (g : OpenUnit → ℝ) (h : ℝ) (x : OpenUnit) :
    0 < (logisticEuler g h x).1 ∧ (logisticEuler g h x).1 < 1 := by
  exact (logisticEuler g h x).property

end GCC
