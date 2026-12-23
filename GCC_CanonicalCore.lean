/-
# Generator Coordinate Calculus (GCC) — formal core
# Lean 4, Std only (core only — no Mathlib required)

This file formalizes the salvageable kernel of the φ-framework / non-Newtonian
calculus project, per the April 2026 verdict: "a calculus of coordinate
choices," not φ-worship.

What is PROVED here (no proof placeholders anywhere):

  1. TRANSPORT      — Every generator (bijection onto a commutative ring)
                      induces a full ring structure on its domain. The
                      "generated arithmetic" of Grossman–Katz exists for
                      *every* generator. (§2)
  2. THE RAZOR      — The generator is a ring isomorphism between the
                      generated structure and the base. Applying
                      `g.to` to both sides of a generated identity and translating
                      the parameters gives a base identity, and conversely.
                      (sect. 3)
  3. DISCRETE FTC   — The fundamental theorem of discrete g-calculus:
                      the g-sum of g-differences telescopes. Proved once,
                      for all generators simultaneously. (§4)
  4. STRAIGHT LINES — A sequence has constant g-derivative iff its image
                      under g is an arithmetic progression. Informally, taking
                      logarithms sends a positive sequence with constant successive
                      ratio to an arithmetic progression (no real logarithm
                      generator is built here). (sect. 4)
  5. MEAN INVARIANCE - A change of coordinates that preserves the chosen
                      base mean leaves the generated mean unchanged. A ring
                      automorphism of the base preserves all the generated ring
                      operations (`RingAuto`); the two notions are separate, so
                      a log-base change cannot be assumed to preserve
                      multiplication. (sect. 5, 5b)
  6. PARETO         — Any minimizer of a positive-weight scalarization is
                      Pareto-optimal. Positive weights can still miss some
                      Pareto points. Section 6 uses two natural-number
                      scores and two positive natural-number weights.

What is deliberately NOT claimed: anything analytic (limits, ℝ, measure)
— that needs Mathlib (`Equiv`, `CommRing`, `deriv`); porting notes at the end.

Idea of the argument, in plain words. Sections 2 and 3 use the two inverse laws
`g.inv (g.to a) = a` and `g.to (g.inv b) = b` to pull base-ring operations and their
laws back to the carrier `alpha`. Section 2 defines each generated operation by computing
in the base and applying `g.inv`; its law proofs use `g.to (g.inv b) = b` to simplify
nested operations and `g.inv (g.to a) = a` when an input is returned unchanged. Section 3
shows that applying `g.to` to a generated result recovers the base result. Section 4 uses the
cancellation identity `shuffle`, `(b - a) + (c - b) = c - a`
(proved in the ring lemmas before section 2), for the telescoping theorem by induction,
and turns `g.to (f (n+1)) - g.to (f n) = c` into the recurrence `u (n+1) = u n + c` for
`u n = g.to (f n)` for the straight-line theorem. Section 5 moves a coordinate change
through the mean by compatibility, then applies its inverse. Section 6 compares weighted
sums using inequalities on `Nat`.

Hypotheses worth stating once. `CRing` is only a commutative ring (no division,
no order), `Gen` is a bijection of types in universe 0, and sequences are indexed
by `Nat`. Nothing about R, continuity or differentiability is assumed or proved.
The R examples in comments (`g = log`, `g = id`) are NOT instances of a theorem
in this file: `log` is a bijection only from the positive reals onto R, and the
Lean `Gen` and `CRing` instance for R is not built here. Only the `Int` shift
generator of section 7 is an actual instance.

Known or not (statement). The statement that a bijection transports a ring
structure, so that the bijection is a ring isomorphism, is standard
transport of structure; Mathlib has it as `Equiv.commRing` and `Equiv.ringEquiv`
([MathlibTransfer2026]). The use of a generator to define a derivative and an
integral is the Grossman-Katz non-Newtonian calculus ([GrossmanKatz1972]); a
discrete forward difference operator built from a generator, with divided
differences, appears in [BoruahHazarika2016] (sect. 5; the parts we read record no fundamental
theorem or telescoping argument).
The page [WikiQuasiArith2026] defines a quasi-arithmetic mean by averaging after a
continuous injective generator on an interval and applying the inverse. Changing
the generator by an affine map of nonzero slope leaves the mean unchanged. A
minimizer of a positive-weight scalarization
being Pareto-optimal, and a Pareto point missed by every admissible nonzero weight
vector, are textbook ([BoydVandenberghe2004], sect. 4.7.4). An indefinite product reconstructs a
positive sequence from its successive ratios once the initial value is fixed.
[WikiIndefProduct2026] describes the discrete counterpart of the geometric integral.
We did not find the exact combination "one telescoping theorem and one
straight-line iff for every generator over an abstract commutative ring" stated in
the sources consulted; each step is elementary, so this says little about
whether it is written down elsewhere.

How the routes compare. Transport (section 2) and the razor (section 3): both
constructions transport operations along a bijection. For the corresponding
Mathlib declarations see [MathlibTransfer2026]. Here the chosen laws are proved one by
one with rewrites. Discrete FTC and straight lines
(section 4): the notes give no published proof of either exact statement to compare
with; here `gFTC` uses induction and `shuffle`, and the straight-line result uses the
one-step recurrence and its converse. Scalarization (section 6): the same argument as
[BoydVandenberghe2004] (a dominating point gives a strictly smaller weighted value);
the Lean proof splits on which of the two objectives improves strictly, as `Dominates`
specifies. Figure 4.9 there illustrates a Pareto point missed by weighted sums; in the
Lean example, adding the two endpoint inequalities gives a contradiction. The notes record
no published proof of this three-point example to compare with.

References
* [GrossmanKatz1972] Michael Grossman and Robert Katz, "Non-Newtonian Calculus", ISBN 0912938013
  (the notes date the consulted online text to 2006; sect. 6.8 gives the general
  two-generator calculus).
* [BoruahHazarika2016] Khirod Boruah and Bipan Hazarika, "Some basic properties of G-Calculus and
  its applications in numerical analysis", arXiv:1607.07749, 2016
  (the notes record reading sections 2, 4 and 5; the last third was not read verbatim).
* [BoydVandenberghe2004] Stephen Boyd and Lieven Vandenberghe, "Convex Optimization", Cambridge
  University Press, 2004, doi:10.1017/CBO9780511804441.
* [WikiQuasiArith2026] Wikipedia contributors, "Quasi-arithmetic mean", Wikipedia, 2026.
* [WikiIndefProduct2026] Wikipedia contributors, "Indefinite product", Wikipedia, 2026.
* [MathlibTransfer2026] Mathlib contributors, file Mathlib/Algebra/Ring/TransferInstance.lean
  (`Equiv.ringEquiv`, `Equiv.commRing`), Mathlib library, 2026.
-/

namespace GCC

/-! ## §1  Generators

A generator is a bijection `g : α ≃ β` between a carrier `α` (raw
observations) and a base `β` (the coordinate system where structure lives).
Here `Gen` is one coordinate bijection with an explicit inverse. Grossman and Katz use
separate input and output coordinates (alpha and beta, sect. 6.8 of [GrossmanKatz1972]);
see the one-to-one real generator in [BoruahHazarika2016], sect. 2. Its range B
becomes the carrier here. Restricting the codomain to B gives a bijection.
Their encoding of ordinary real coordinates as elements of B corresponds to
`g.inv`. Its inverse is `g.to`. The ring required in section 2 lives on the
coordinate side. In the GCC search loop this family is called Gamma. -/

/-- A coordinate generator: a bijection from carrier `alpha` onto base `beta`.
The fields are the forward map `to`, the backward map `inv`, and the two
inverse laws `linv` (`inv` undoes `to`) and `rinv` (`to` undoes `inv`). The
transported ring-law proofs use these laws to expose the base-ring law. It is the same data as an
`Equiv`; we use a structure so that nothing
beyond core Lean is needed. -/
structure Gen (α β : Type) where
  to   : α → β
  inv  : β → α
  linv : ∀ a, inv (to a) = a
  rinv : ∀ b, to (inv b) = b

variable {α β : Type}

/-- Minimal commutative-ring axioms: core `Add`, `Mul` and `Neg` plus the constants and
laws used here. (In Mathlib this is `CommRing`.)
The fields `zero` and `one` are the constants; `add_neg` makes `-a` the additive
inverse; `left_distrib` is the only distributive law, which is enough because
`mul_comm` gives the other side. A few Mathlib axioms (`add_zero`, `mul_one`,
`zero_mul`) are absent: they follow from these, and we prove only those that
are used. -/
class CRing (β : Type) extends Add β, Mul β, Neg β where
  zero : β
  one  : β
  add_assoc    : ∀ a b c : β, a + b + c = a + (b + c)
  add_comm     : ∀ a b : β, a + b = b + a
  zero_add     : ∀ a : β, zero + a = a
  add_neg      : ∀ a : β, a + -a = zero
  mul_assoc    : ∀ a b c : β, a * b * c = a * (b * c)
  mul_comm     : ∀ a b : β, a * b = b * a
  one_mul      : ∀ a : β, one * a = a
  left_distrib : ∀ a b c : β, a * (b + c) = a * b + a * c

section RingLemmas
variable [CRing β]

/-- Left cancellation by the additive inverse: `-a + a = 0`. It is `add_neg`
with the two summands swapped by commutativity. -/
theorem neg_add_cancel (a : β) : -a + a = CRing.zero := by
  rw [CRing.add_comm]; exact CRing.add_neg a

/-- Zero is also a right identity: `a + 0 = a`, from `zero_add` and commutativity. -/
theorem add_zero' (a : β) : a + CRing.zero = a := by
  rw [CRing.add_comm]; exact CRing.zero_add a

/-- Right cancellation by the additive inverse: `(a+b)-a=b`. -/
theorem add_right_neg_cancel (a b : β) : (a + b) + -a = b := by
  -- swap to `(b + a) + -a`, regroup to `b + (a + -a)`, then `a + -a = 0` and `b + 0 = b`
  rw [CRing.add_comm a b, CRing.add_assoc, CRing.add_neg, add_zero']

/-- Telescoping shuffle: `(b - a) + (c - b) = c - a`, spelled with `+ -`. -/
theorem shuffle (a b c : β) : (b + -a) + (c + -b) = c + -a := by
  -- Swap the terms in both brackets to get `(-a + b) + (-b + c)`, regroup as
  -- `-a + ((b + -b) + c)`, cancel `b + -b`, and swap the two remaining terms.
  rw [CRing.add_comm b (-a), CRing.add_assoc,
      CRing.add_comm c (-b), ← CRing.add_assoc b (-b) c,
      CRing.add_neg, CRing.zero_add, CRing.add_comm (-a) c]

end RingLemmas

/-! ## §2  Generated arithmetic (transport of structure)

Pull the base operations back through the generator. This is the entire
mechanical content of "non-Newtonian arithmetic": `x ⊕ y = g⁻¹(g x + g y)`. -/

/-- Generated addition `x (+) y = g^-1(g x + g y)`: add in the base, pull back. -/
def gadd  (g : Gen α β) [CRing β] (x y : α) : α := g.inv (g.to x + g.to y)
/-- Generated multiplication `x (*) y = g^-1(g x * g y)`. -/
def gmul  (g : Gen α β) [CRing β] (x y : α) : α := g.inv (g.to x * g.to y)
/-- Generated negation `g^-1(-(g x))`. -/
def gneg  (g : Gen α β) [CRing β] (x : α)   : α := g.inv (-(g.to x))
/-- Generated subtraction `g^-1(g x + -(g y))`: add the additive inverse in the base. -/
def gsub  (g : Gen α β) [CRing β] (x y : α) : α := g.inv (g.to x + -(g.to y))
/-- The generated zero `g^-1(0)`: the element whose coordinate is zero. If the carrier
already has a zero the two can differ; for the shift by `c` of section 7 it is `-c`. -/
def gzero (g : Gen α β) [CRing β] : α := g.inv CRing.zero
/-- The generated one `g^-1(1)`. -/
def gone  (g : Gen α β) [CRing β] : α := g.inv CRing.one

/-- TRANSPORT: generated addition is commutative … -/
theorem gadd_comm (g : Gen α β) [CRing β] (x y : α) :
    gadd g x y = gadd g y x := by
  -- both sides are `g.inv` of a sum; the sums agree by commutativity in `beta`
  unfold gadd; rw [CRing.add_comm]

/-- … and associative … -/
theorem gadd_assoc (g : Gen α β) [CRing β] (x y z : α) :
    gadd g (gadd g x y) z = gadd g x (gadd g y z) := by
  -- on each side `rinv` cancels the inner `g.to (g.inv _)`; the two arguments of the
  -- remaining `g.inv` are two groupings of the same three base coordinates
  unfold gadd; rw [g.rinv, g.rinv, CRing.add_assoc]

/-- … with identity `gzero` … -/
theorem gzero_add (g : Gen α β) [CRing β] (x : α) :
    gadd g (gzero g) x = x := by
  -- first `g.to (g.inv 0)` becomes `0`; the base sum reduces to `g.to x`; `linv` turns
  -- `g.inv (g.to x)` into `x`
  unfold gadd gzero; rw [g.rinv, CRing.zero_add, g.linv]

/-- … and inverses. -/
theorem gadd_neg (g : Gen α β) [CRing β] (x : α) :
    gadd g x (gneg g x) = gzero g := by
  -- let `a = g.to x`; by `rinv` the coordinate of `gneg g x` is `-a`; the base sum `a + -a`
  -- is zero, and mapping it back gives `gzero g`
  unfold gadd gneg gzero; rw [g.rinv, CRing.add_neg]

/-- Generated multiplication is commutative … -/
theorem gmul_comm (g : Gen α β) [CRing β] (x y : α) :
    gmul g x y = gmul g y x := by
  unfold gmul; rw [CRing.mul_comm]

/-- … associative … -/
theorem gmul_assoc (g : Gen α β) [CRing β] (x y z : α) :
    gmul g (gmul g x y) z = gmul g x (gmul g y z) := by
  unfold gmul; rw [g.rinv, g.rinv, CRing.mul_assoc]

/-- … unital … -/
theorem gone_mul (g : Gen α β) [CRing β] (x : α) :
    gmul g (gone g) x = x := by
  -- same as `gzero_add`: `1 * g.to x = g.to x`, then `linv`
  unfold gmul gone; rw [g.rinv, CRing.one_mul, g.linv]

/-- … and distributes over generated addition. The whole ring transports. -/
theorem gmul_gadd (g : Gen α β) [CRing β] (x y z : α) :
    gmul g x (gadd g y z) = gadd g (gmul g x y) (gmul g x z) := by
  -- three `rinv` collapses expose the base distributive law inside the common outer `g.inv`
  unfold gmul gadd; rw [g.rinv, g.rinv, g.rinv, CRing.left_distrib]

/-! ## §3  The Razor

`g.to` is a ring isomorphism from the generated structure to the base.
Consequence: a statement about the ring operations, with its parameters translated
through `g.to`, holds in generated coordinates exactly when it holds in the base.
Extra structure such as an order needs its own compatibility condition: under
`g.to x = -x` on the integers the generated zero is `0` and the generated one is `-1`, so
the generated zero exceeds the generated one in the usual integer order. Rewriting the same ring
identity in these coordinates preserves
its truth. -/

/-- `g.to` turns generated addition into base addition. This is exactly the statement
that `g.to` preserves `+`; it is `rinv` applied once. -/
theorem razor_add (g : Gen α β) [CRing β] (x y : α) :
    g.to (gadd g x y) = g.to x + g.to y := by
  unfold gadd; exact g.rinv _

/-- `g.to` turns generated multiplication into base multiplication (`rinv` once). -/
theorem razor_mul (g : Gen α β) [CRing β] (x y : α) :
    g.to (gmul g x y) = g.to x * g.to y := by
  unfold gmul; exact g.rinv _

/-- `g.to` sends the generated zero to the base zero (`rinv` once). -/
theorem razor_zero (g : Gen α β) [CRing β] :
    g.to (gzero g) = CRing.zero := by
  unfold gzero; exact g.rinv _

/-- `g.to` sends the generated one to the base one (`rinv` once). Together with the
three lemmas above and bijectivity, `g.to` is a ring isomorphism. Preservation of
negation and subtraction follows by unfolding them and applying `rinv`. -/
theorem razor_one (g : Gen α β) [CRing β] :
    g.to (gone g) = CRing.one := by
  unfold gone; exact g.rinv _

/-! ## §4  Discrete non-Newtonian calculus

Sequences `f : Nat → α`. The g-derivative is the generated difference of
successive terms; the g-integral is the generated running sum. Each is the classical
operation on the coordinates `g.to (f n)` (forward difference, or sum of the first `n`
terms from index zero) followed by `g.inv`, so the Fundamental Theorem is
proved once for *all* generators: it applies to every `Gen` whose base has a
`CRing` instance. -/

/-- Discrete g-derivative: `Δ_g f n = f(n+1) ⊖_g f(n)`. -/
def gdiff (g : Gen α β) [CRing β] (f : Nat → α) (n : Nat) : α :=
  gsub g (f (n + 1)) (f n)

/-- Discrete g-integral: generated running sum. -/
def gsum (g : Gen α β) [CRing β] (f : Nat → α) : Nat → α
  | 0     => g.inv CRing.zero
  | n + 1 => gadd g (gsum g f n) (f n)

/-- The empty g-sum is the generated zero. True by definition. -/
theorem gsum_zero (g : Gen α β) [CRing β] (f : Nat → α) :
    gsum g f 0 = g.inv CRing.zero := rfl

/-- One more term: `gsum f (n+1) = gsum f n (+) f n`. True by definition. -/
theorem gsum_succ (g : Gen α β) [CRing β] (f : Nat → α) (n : Nat) :
    gsum g f (n + 1) = gadd g (gsum g f n) (f n) := rfl

/-- FUNDAMENTAL THEOREM of discrete g-calculus:
the g-sum of the g-derivative telescopes to a g-difference of endpoints.
At `g = id` this is the classical discrete FTC; at `g = log` it is the
multiplicative analogue of the telescoping sum: on positive reals generated
addition is multiplication and generated subtraction is division, so the product of the
first `n` successive ratios is `f n / f 0` (informal; this file builds no real-number
instance). -/
theorem gFTC (g : Gen α β) [CRing β] (f : Nat → α) (n : Nat) :
    gsum g (gdiff g f) n = gsub g (f n) (f 0) := by
  induction n with
  | zero =>
    -- the empty sum is `g.inv 0`; for `a = g.to (f 0)` the endpoint difference is
    -- `g.inv (a + -a)`, also `g.inv 0`
    show g.inv CRing.zero = gsub g (f 0) (f 0)
    unfold gsub
    rw [CRing.add_neg]
  | succ n ih =>
    -- by the induction hypothesis the running sum so far is the generated difference from
    -- `f 0` to `f n`; add the next generated difference, from `f n` to `f (n+1)`
    rw [gsum_succ, ih]
    unfold gadd gdiff gsub
    -- let `a`, `b`, `c` be the coordinates of `f 0`, `f n`, `f (n+1)`; the two inner inverse
    -- pairs cancel, the left side is `g.inv ((b - a) + (c - b))`, and `shuffle` makes it
    -- `g.inv (c - a)`
    rw [g.rinv, g.rinv, shuffle]

/-- Arithmetic progression in the base: it starts at `b`, and the term at index `n` is `b` with `n`
copies of `c` added. -/
def aprog [CRing β] (b c : β) : Nat → β
  | 0     => b
  | n + 1 => aprog b c n + c

/-- One step of the progression adds `c`. True by definition. -/
theorem aprog_succ [CRing β] (b c : β) (n : Nat) :
    aprog b c (n + 1) = aprog b c n + c := rfl

/-- STRAIGHT LINES: if a sequence has constant g-derivative `g.inv c` (that is, every
`gdiff g f n` equals the generated element `g^-1 c`), then its image under `g` is an
arithmetic progression with common difference `c`.

Instantiations (informal):
  * identity generator on any `CRing` (for example `Int`): `gdiff` is `f (n+1) - f n`, and
    this is the ordinary constant-difference recurrence;
  * g = log on positive reals: a coordinate increment `c` is the constant ratio `exp c`,
    so the sequence is geometric. The real-number case is not built in this file. -/
theorem const_gdiff (g : Gen α β) [CRing β] (f : Nat → α) (c : β)
    (h : ∀ n, gdiff g f n = g.inv c) :
    ∀ n, g.to (f n) = aprog (g.to (f 0)) c n := by
  intro n
  -- induction on `n`: `g.to (f 0)` is the start of the progression by definition
  induction n with
  | zero => rfl
  | succ n ih =>
    -- Step 1: apply `g.to` to the hypothesis at `n`; the `g.to (g.inv _)` collapse gives
    -- `g.to (f (n+1)) + -(g.to (f n)) = c` in the base
    have key : g.to (f (n + 1)) + -(g.to (f n)) = c := by
      have h2 := congrArg g.to (h n)
      unfold gdiff gsub at h2
      rw [g.rinv, g.rinv] at h2
      exact h2
    have h3 : (g.to (f (n + 1)) + -(g.to (f n))) + g.to (f n)
            = c + g.to (f n) := by rw [key]
    -- Step 2: add `g.to (f n)` to both sides; the left side regroups to
    -- `g.to (f (n+1)) + (-(g.to (f n)) + g.to (f n))`, which is `g.to (f (n+1))`
    rw [CRing.add_assoc, neg_add_cancel, add_zero'] at h3
    -- Step 3: expand the next progression term as the current term plus `c`; use `ih` backwards
    -- to replace the current term by `g.to (f n)`; `h3` replaces the left side by
    -- `c + g.to (f n)`, and commutativity finishes
    rw [aprog_succ, ← ih, h3, CRing.add_comm]

/-- Converse straight-line theorem: if the image under `g` is an arithmetic
progression with difference `c`, then the discrete g-derivative is constant. -/
theorem aprog_const_gdiff (g : Gen α β) [CRing β] (f : Nat → α) (c : β)
    (h : ∀ n, g.to (f n) = aprog (g.to (f 0)) c n) :
    ∀ n, gdiff g f n = g.inv c := by
  intro n
  -- substitute the two progression terms: if the current coordinate is `p`, the next is
  -- `p + c`, so the argument of `g.inv` becomes `(p + c) + -p = c` and the difference is `g.inv c`
  unfold gdiff gsub
  rw [h (n + 1), h n, aprog_succ, add_right_neg_cancel]

/-- STRAIGHT LINES, exact iff form: constant g-derivative is equivalent to
being an arithmetic progression after applying the generator. -/
theorem const_gdiff_iff (g : Gen α β) [CRing β] (f : Nat → α) (c : β) :
    (∀ n, gdiff g f n = g.inv c)
      ↔
    (∀ n, g.to (f n) = aprog (g.to (f 0)) c n) := by
  constructor
  · exact const_gdiff g f c
  · exact aprog_const_gdiff g f c

/-! ## §5  Quasi-arithmetic means and the φ-demotion theorem

Generated means and changes of generator. The generated mean `M_g(x,y) = g^-1(m(g x, g y))`
takes the base mean `m` of the two coordinates and maps the result back. The theorem
below proves that composing the generator with a bijection that preserves the fixed base
mean leaves the generated mean unchanged. An informal real example follows.
Every continuous bijection preserving midpoints on the real line is affine.
Subtract its value at zero to obtain h with h(0) = 0. The midpoint identity
gives h(2x) = 2h(x), hence h(x+y) = h(x) + h(y). It follows that h(q) = q*h(1)
on the rationals and then on the reals by continuity. Conversely, an affine
map of nonzero slope is a midpoint-preserving bijection.
For a logarithm base `b > 0`, `b != 1`, the
change of base scales coordinates by `1/log b`; this leaves the geometric mean
unchanged. A scale other than 1 changes transported multiplication: for example the
generated product of the natural base with itself changes from `exp 1` to `exp (1/log b)`
(section 5b). The two generated rings are still isomorphic: send `x` to `h.inv (g.to x)`,
where `g` is the old generator and `h` the new one; applied termwise this map also carries
generated differences and running sums to their counterparts. -/

/-- A base mean: idempotent (`m a a = a`) and symmetric. No monotonicity or
continuity is required, so this is weaker than a mean in the sense of [WikiQuasiArith2026]. -/
structure BMean (β : Type) where
  m    : β → β → β
  idem : ∀ a, m a a = a
  comm : ∀ a b, m a b = m b a

/-- Quasi-arithmetic (generated) mean `g^-1(m (g x) (g y))`; see [WikiQuasiArith2026],
where `m` is the arithmetic average. The standard quasi-arithmetic mean is the case
where `m` is the real arithmetic midpoint and the coordinate map is continuous and
injective on an interval; `BMean` is more general (it allows, for example, `min`). -/
def gmean (g : Gen α β) (M : BMean β) (x y : α) : α :=
  g.inv (M.m (g.to x) (g.to y))

/-- The generated mean of `x` with itself is `x`: idempotence of `m`, then `linv`. -/
theorem gmean_idem (g : Gen α β) (M : BMean β) (x : α) :
    gmean g M x x = x := by
  unfold gmean; rw [M.idem, g.linv]

/-- The generated mean is symmetric, from symmetry of `m`. -/
theorem gmean_comm (g : Gen α β) (M : BMean β) (x y : α) :
    gmean g M x y = gmean g M y x := by
  unfold gmean; rw [M.comm]

/-- An automorphism of the base compatible with the mean `M`: a bijection `phi` with inverse
`psi` such that `M.m (phi a) (phi b) = phi (M.m a b)`. For `M = midpoint` over R the continuous
ones are exactly the maps `t |-> p*t + q` with `p != 0` (background, from Jensen's
functional equation: not from [WikiQuasiArith2026] and not proved here). -/
structure MeanAuto (β : Type) (M : BMean β) where
  φ      : β → β
  ψ      : β → β
  linv   : ∀ b, ψ (φ b) = b
  rinv   : ∀ b, φ (ψ b) = b
  compat : ∀ a b, M.m (φ a) (φ b) = φ (M.m a b)

/-- Re-coordinatize a generator by post-composing with an automorphism: the new forward
map is `phi o g.to` and the new backward map is `g.inv o psi`. -/
def recoord {M : BMean β} (g : Gen α β) (e : MeanAuto β M) : Gen α β where
  to   := fun a => e.φ (g.to a)
  inv  := fun b => g.inv (e.ψ b)
  linv := by
    intro a
    -- `psi` undoes `phi`, then `g.inv` undoes `g.to`
    show g.inv (e.ψ (e.φ (g.to a))) = a
    rw [e.linv, g.linv]
  rinv := by
    intro b
    -- `g.to` undoes `g.inv`, then `phi` undoes `psi`
    show e.φ (g.to (g.inv (e.ψ b))) = b
    rw [g.rinv, e.rinv]

/-- phi-DEMOTION (scale-invariance direction): changing coordinates leaves the generated mean
unchanged whenever applying the coordinate change before the base mean `M` gives the same
result as applying it afterward (the `compat` field). It says nothing about other
operations (see `RingAuto`). -/
theorem gmean_recoord {M : BMean β} (g : Gen α β) (e : MeanAuto β M)
    (x y : α) : gmean (recoord g e) M x y = gmean g M x y := by
  show g.inv (e.ψ (M.m (e.φ (g.to x)) (e.φ (g.to y))))
     = g.inv (M.m (g.to x) (g.to y))
  -- compatibility moves `phi` outside `m`, and `psi (phi _)` cancels, leaving the right side
  rw [e.compat, e.linv]

/-! ### §5b  Operation-compatible re-coordinatization

Mean invariance is not ring invariance.  A post-coordinate change may preserve
one selected mean while failing to preserve multiplication, zero, one, or
negation.  This section makes the precision layer explicit: operation-wise
invariance is certified only when the re-coordinatization is compatible with
that operation.

The lemmas below prove invariance under a base ring automorphism. For an
informal illustration, multiplying log coordinates by a nonzero scalar
preserves addition and midpoints. It need not preserve multiplication.
The real logarithm example is outside the formal development.
-/

/-- A base bijection preserving addition, multiplication, negation, zero and one. These
conditions give the invariance lemmas below for generated arithmetic. It is not
comparable to `MeanAuto`: a `MeanAuto` preserves a chosen base mean, and which ring
automorphisms also preserve that mean depends on the mean. -/
structure RingAuto (β : Type) [CRing β] where
  φ        : β → β
  ψ        : β → β
  linv     : ∀ b, ψ (φ b) = b
  rinv     : ∀ b, φ (ψ b) = b
  map_add  : ∀ a b, φ (a + b) = φ a + φ b
  map_mul  : ∀ a b, φ (a * b) = φ a * φ b
  map_neg  : ∀ a, φ (-a) = -(φ a)
  map_zero : φ CRing.zero = CRing.zero
  map_one  : φ CRing.one = CRing.one

/-- Re-coordinate a generator by post-composing with a ring automorphism of the
base (same construction as `recoord`, with `RingAuto` in place of `MeanAuto`). -/
def recoordRing (g : Gen α β) [CRing β] (r : RingAuto β) : Gen α β where
  to   := fun a => r.φ (g.to a)
  inv  := fun b => g.inv (r.ψ b)
  linv := by
    intro a
    show g.inv (r.ψ (r.φ (g.to a))) = a
    rw [r.linv, g.linv]
  rinv := by
    intro b
    show r.φ (g.to (g.inv (r.ψ b))) = b
    rw [g.rinv, r.rinv]

/-- Operation-wise invariance certificate for generated addition. -/
theorem gadd_recoordRing (g : Gen α β) [CRing β] (r : RingAuto β) (x y : α) :
    gadd (recoordRing g r) x y = gadd g x y := by
  unfold gadd recoordRing
  -- `phi` preserves `+`, so `phi a + phi b = phi (a + b)`; then `psi (phi _)` cancels
  change g.inv (r.ψ (r.φ (g.to x) + r.φ (g.to y))) = g.inv (g.to x + g.to y)
  rw [← r.map_add, r.linv]

/-- Operation-wise invariance certificate for generated multiplication. -/
theorem gmul_recoordRing (g : Gen α β) [CRing β] (r : RingAuto β) (x y : α) :
    gmul (recoordRing g r) x y = gmul g x y := by
  unfold gmul recoordRing
  change g.inv (r.ψ (r.φ (g.to x) * r.φ (g.to y))) = g.inv (g.to x * g.to y)
  rw [← r.map_mul, r.linv]

/-- Operation-wise invariance certificate for generated negation. -/
theorem gneg_recoordRing (g : Gen α β) [CRing β] (r : RingAuto β) (x : α) :
    gneg (recoordRing g r) x = gneg g x := by
  unfold gneg recoordRing
  change g.inv (r.ψ (-(r.φ (g.to x)))) = g.inv (-(g.to x))
  rw [← r.map_neg, r.linv]

/-- Operation-wise invariance certificate for generated subtraction. -/
theorem gsub_recoordRing (g : Gen α β) [CRing β] (r : RingAuto β) (x y : α) :
    gsub (recoordRing g r) x y = gsub g x y := by
  unfold gsub recoordRing
  -- preservation of negation and addition puts `phi` around the whole base difference;
  -- then `psi` cancels `phi`, leaving the original base difference inside `g.inv`
  change g.inv (r.ψ (r.φ (g.to x) + -(r.φ (g.to y)))) = g.inv (g.to x + -(g.to y))
  rw [← r.map_neg, ← r.map_add, r.linv]

/-- Operation-wise invariance certificate for generated zero. -/
theorem gzero_recoordRing (g : Gen α β) [CRing β] (r : RingAuto β) :
    gzero (recoordRing g r) = gzero g := by
  unfold gzero recoordRing
  -- write the zero on both sides as `phi 0`; on the left `psi (phi 0)` becomes `0`;
  -- on the right `phi 0` becomes `0` by `map_zero`
  change g.inv (r.ψ CRing.zero) = g.inv CRing.zero
  rw [← r.map_zero, r.linv, r.map_zero]

/-- Operation-wise invariance certificate for generated one. -/
theorem gone_recoordRing (g : Gen α β) [CRing β] (r : RingAuto β) :
    gone (recoordRing g r) = gone g := by
  unfold gone recoordRing
  change g.inv (r.ψ CRing.one) = g.inv CRing.one
  rw [← r.map_one, r.linv, r.map_one]

/-! ## §6  Scalarization vs the Pareto frontier

The MetaSearch example uses two natural-number scores and two positive
natural-number weights. Every minimizer of this weighted sum is
Pareto-optimal, so scalarization is *sound*. It is not *complete*: the three-point
example below has a Pareto-optimal point that minimizes no positively weighted sum. -/

variable {σ : Type}

/-- `y` dominates `x`: at least as good on both objectives, strictly
better on one. -/
def Dominates (f₁ f₂ : σ → Nat) (y x : σ) : Prop :=
  f₁ y ≤ f₁ x ∧ f₂ y ≤ f₂ x ∧ (f₁ y < f₁ x ∨ f₂ y < f₂ x)

/-- Weighted scalarization of two objectives. -/
def scalarize (w₁ w₂ : Nat) (f₁ f₂ : σ → Nat) (x : σ) : Nat :=
  w₁ * f₁ x + w₂ * f₂ x

/-- Multiplying both sides of `a <= b` by `k` keeps the inequality (monotonicity of `*`
on `Nat`). -/
theorem mul_le_mul_left' (k : Nat) {a b : Nat} (h : a ≤ b) :
    k * a ≤ k * b :=
  Nat.mul_le_mul (Nat.le_refl k) h

/-- Multiplying both sides of `a < b` by a positive `k` keeps the inequality strict.
The proof is by hand: `a < b` means `a + 1 <= b`, and `k` times a successor is
`k * a + k`. -/
theorem mul_lt_mul_left' {k a b : Nat} (hk : 0 < k) (h : a < b) :
    k * a < k * b := by
  -- a < b is definitionally a + 1 ≤ b over Nat
  -- multiply `a + 1 <= b` by `k` and expand `k * (a + 1)` to get `h2`; since `k > 0`, `h3` gives
  -- `k * a < k * a + k`; chain `h3` with `h2`
  have h1 : k * (a + 1) ≤ k * b := Nat.mul_le_mul (Nat.le_refl k) h
  have h2 : k * a + k ≤ k * b := by
    have e : k * (a + 1) = k * a + k := Nat.mul_succ k a
    rw [← e]; exact h1
  have h3 : k * a < k * a + k := by
    have x := Nat.add_lt_add_left hk (k * a)
    rw [Nat.add_zero] at x
    exact x
  exact Nat.lt_of_lt_of_le h3 h2

/-- SOUNDNESS OF SCALARIZATION: a minimizer of any positive-weight
scalarization is Pareto-optimal (no point dominates it). -/
theorem scalarized_min_is_pareto {f₁ f₂ : σ → Nat} {w₁ w₂ : Nat}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) {x : σ}
    (hmin : ∀ y, scalarize w₁ w₂ f₁ f₂ x ≤ scalarize w₁ w₂ f₁ f₂ y) :
    ¬ ∃ y, Dominates f₁ f₂ y x := by
  -- Suppose some `y` dominates `x`. Then `x` has a weighted sum at most that of `y`,
  -- but the dominating `y` has one of the two weighted terms strictly smaller and the
  -- other no larger, so its weighted sum is strictly smaller: a contradiction.
  intro hex
  cases hex with
  | intro y hdom =>
    have hle₁ := hdom.1
    have hle₂ := hdom.2.1
    have hstrict := hdom.2.2
    have hy := hmin y
    unfold scalarize at hy
    -- weak inequalities scaled by the (nonnegative) weights
    have c₁ : w₁ * f₁ y ≤ w₁ * f₁ x := mul_le_mul_left' w₁ hle₁
    have c₂ : w₂ * f₂ y ≤ w₂ * f₂ x := mul_le_mul_left' w₂ hle₂
    cases hstrict with
    | inl h =>
      -- first objective strictly better: first term strictly smaller (weight positive),
      -- second term not larger; so `y`'s sum is `< x`'s, contradicting `hy`
      have s : w₁ * f₁ y < w₁ * f₁ x := mul_lt_mul_left' hw₁ h
      have t1 : w₁ * f₁ y + w₂ * f₂ y < w₁ * f₁ x + w₂ * f₂ y :=
        Nat.add_lt_add_right s (w₂ * f₂ y)
      have t2 : w₁ * f₁ x + w₂ * f₂ y ≤ w₁ * f₁ x + w₂ * f₂ x :=
        Nat.add_le_add_left c₂ (w₁ * f₁ x)
      exact Nat.lt_irrefl _
        (Nat.lt_of_le_of_lt hy (Nat.lt_of_lt_of_le t1 t2))
    | inr h =>
      have s : w₂ * f₂ y < w₂ * f₂ x := mul_lt_mul_left' hw₂ h
      have t1 : w₁ * f₁ y + w₂ * f₂ y ≤ w₁ * f₁ x + w₂ * f₂ y :=
        Nat.add_le_add_right c₁ (w₂ * f₂ y)
      have t2 : w₁ * f₁ x + w₂ * f₂ y < w₁ * f₁ x + w₂ * f₂ x :=
        Nat.add_lt_add_left s (w₁ * f₁ x)
      exact Nat.lt_irrefl _
        (Nat.lt_of_le_of_lt hy (Nat.lt_of_le_of_lt t1 t2))

/-! ### A finite counterexample: Pareto-optimal does not imply scalarized-minimal. -/

/-- A three-element type, the finite example for the counterexample below. -/
inductive Triad where
  | left
  | middle
  | right
  deriving DecidableEq, Repr

open Triad

/-- First objective of the counterexample: `0`, `60`, `100` on `left`, `middle`, `right`. -/
def bad_f₁ : Triad → Nat
  | left   => 0
  | middle => 60
  | right  => 100

/-- Second objective: `100`, `60`, `0`. Under positive weights the point `(50,50)`, the
midpoint of the endpoint score pairs `(0,100)` and `(100,0)`, costs less than `(60,60)`;
its cost is the average of the endpoint costs; since that average is strictly below the cost of
`middle`, at least one endpoint is strictly cheaper than `middle`. -/
def bad_f₂ : Triad → Nat
  | left   => 100
  | middle => 60
  | right  => 0

/-- The middle point `(60,60)` is Pareto-optimal among
`(0,100), (60,60), (100,0)`. -/
theorem middle_pareto : ¬ ∃ y, Dominates bad_f₁ bad_f₂ y middle := by
  intro h
  cases h with
  | intro y hdom =>
    -- check the three candidates for a dominating point: `left` is worse on the second
    -- objective (100 > 60), `right` is worse on the first (100 > 60), and `middle` is not
    -- strictly better than itself; `simp` evaluates these numeric facts
    cases y <;> simp [Dominates, bad_f₁, bad_f₂] at hdom

/-- But no positive-weight linear scalarization can select that middle point.
Thus varying the positive weights cannot recover every Pareto point in this example. -/
theorem middle_not_scalar_min {w₁ w₂ : Nat}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    ¬ (∀ y, scalarize w₁ w₂ bad_f₁ bad_f₂ middle
          ≤ scalarize w₁ w₂ bad_f₁ bad_f₂ y) := by
  intro hmin
  have hL := hmin left
  have hR := hmin right
  simp only [scalarize, bad_f₁, bad_f₂] at hL hR
  -- hL: `60 w1 + 60 w2 <= 100 w2`, hR: `60 w1 + 60 w2 <= 100 w1`. Adding gives
  -- `120 (w1+w2) <= 100 (w1+w2)`, impossible for `w1 + w2 > 0`; `omega` checks this
  omega

/-! ## §7  Executable demos (sanity, not proof) -/

/-- An integer coordinate shift: the forward map adds `c`, the inverse subtracts `c`. -/
def shift (c : Int) : Gen Int Int where
  to   := fun a => a + c
  inv  := fun b => b - c
  linv := by intro a; show a + c - c = a; omega
  rinv := by intro b; show b - c + c = b; omega

/-- The integer ring used in the shift examples. -/
instance : CRing Int where
  toAdd := inferInstance
  toMul := inferInstance
  toNeg := inferInstance
  zero  := 0
  one   := 1
  add_assoc    := by intro a b c; omega
  add_comm     := by intro a b; omega
  zero_add     := by intro a; omega
  add_neg      := by intro a; omega
  mul_assoc    := Int.mul_assoc
  mul_comm     := Int.mul_comm
  one_mul      := Int.one_mul
  left_distrib := Int.mul_add

-- Shift-generated addition: g⁻¹(g 10 + g 20) with g = (·+5) gives 35.
#eval gadd (shift 5) 10 20        -- expected: 35
#eval gzero (shift 5)             -- expected: -5  (the generated zero!)
#eval gadd (shift 5) 10 (gzero (shift 5))  -- expected: 10 (identity law, live)

/-- The recurrence for `3 * (1.5)^n`, evaluated in floating point. The six terms used below are
represented exactly; large indices can overflow. -/
def geom : Nat → Float
  | 0     => 3.0
  | n + 1 => geom n * 1.5

-- For each of the five pairs, `exp (log v - log u)` approximates `v / u`; the exact real ratio
-- is 1.5 for every pair. This illustrates the logarithm example of `const_gdiff`; it is not a proof.
#eval (List.range 5).map fun n =>
  Float.exp (Float.log (geom (n + 1)) - Float.log (geom n))

/-! ## §8  Porting notes (Mathlib) and non-claims

To upgrade this skeleton in a Mathlib project:
  · `Gen α β`            ↦ `Equiv α β` (`α ≃ β`)
  · `CRing`              ↦ `CommRing` / `Field`
  · §2–§3                ↦ `Equiv.commRing` (transport of structure is
                           one line in Mathlib; the razor is `RingEquiv`)
  * sect. 4 analytic version: let `g.to` be a bijection from the carrier onto the reals and
    put `u x = g.to (f x)`. Where `u` is differentiable, define the generated derivative as
    `g.inv (u' x)`, and the generated integral of `h` by integrating `g.to (h x)` and
    applying `g.inv`. For `u` continuously differentiable on an open interval containing
    the closed interval between a and b, the ordinary FTC gives `g.inv (u b - u a)`
    for the generated integral of the generated derivative.
  * sect. 5, real midpoint preservers: classifying the continuous or monotone preserving
    bijections needs Jensen's functional equation. (The Kolmogorov-Nagumo representation
    theorem is a different statement, about when a mean has a quasi-arithmetic form.)
  · §5b ring layer       ↦ `RingEquiv` should replace `RingAuto`; operation-wise
                           invariance becomes transport through a ring equivalence.
  · §6 converse failure  ↦ already represented by the three-point frontier
                           counterexample above.

Convention note for the analytic bullet: the two-coordinate convention is described in
sect. 6.8 of [GrossmanKatz1972]. With input generator alpha = id and output generator
beta, our `g.to` corresponds to the inverse of beta and `g.inv` to beta.

NON-CLAIMS, recorded so the file cannot be quoted beyond its content:
no theorem here gives an optimality result for the golden ratio or for any other
generator on a physical system; comparing generator choices for an application needs a
specified system and score (MDL-scored search), which is outside the prover's remit.
The theorems are stated for general generators; none singles out the golden ratio.
-/

end GCC