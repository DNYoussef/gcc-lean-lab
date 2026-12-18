/-
# Lane C4: registry entries proved (2026-11-22)

Lean counterparts of entries in meta-calculus-portfolio docs/FORMULA_CLAIMS.json,
taken from the agreed PROVABLE_NOW queue of the Lane C triage
(private audit notes, not published).
Where an entry is only a definition, the theorems state the defining
properties the registry or its authority record asserts. Scope differences
from the registry wording are stated in the docstrings and in
docs/THEOREM_MAP.md section 6. ASCII only (repository rule).

What the file proves, in plain words (section numbers are those of the headings below).
1-2.  The identity, exponential and logarithm maps are charts (bijections onto their ranges); the
      arithmetic they induce is ordinary arithmetic, or `x * y`, `x ^ log y`, log-sum-exp.
3-4.  A star-derivative: with a chart `a` on the argument and `b` on the value, the limit of the
      b-quotient is `L` exactly when `b o f o a^-1` has ordinary derivative `b L`. Identity charts give
      the usual derivative, (identity, log) the geometric one, (log, log) the bigeometric one.
5.    The bigeometric derivative of positive `f` (equal to a differentiable `F`) is `exp (x F'(x) / F(x))`.
6-8.  Weight functions (continuous and positive), the meta-measure `int u`, the meta-change.
9.    A bijection onto R turns its source set into a field (Mathlib `Equiv.field`).
10-11. The entropy chart `S |-> exp (S / S_ref)`; algebra of the Schwarzschild radius.
12.   Shannon entropy is nonnegative, zero at a certain outcome, `log N` at the uniform distribution,
      and at most `log N`; for probability vectors with N > 1 the normalized entropy lies in [0, 1].
13.   The thermal kernel `sech^2 (E / 2kT) / 4kT` is minus the derivative of the Fermi function.
14.   The four-particle form `ds/s - dt/t` restricted to `s + t = C` has coefficient `1/s + 1/t`.
15-17. Black-hole entropy and its first law; the mass history `(M0^3 - 3 K t)^(1/3)` of blackbody
      evaporation and the evaporation time; a Gamma-function integral.
18-20. The angle between rays, spectral functions on an orthonormal eigenbasis, stationary states.
21-22. Von Neumann entropy as `-Tr (rho log rho)`; stationarity and the diffusion-distance identity.
23-24. The real block embedding of complex matrices; a spinor sign rule.

Idea of the argument. Three techniques recur. (a) Transport along a bijection: a statement about
generated arithmetic is the real-number statement read through an equivalence, so it is proved by
unfolding the definitions and rewriting. (b) Calculus identities: derivatives are `HasDerivAt` facts
built from the chain, product and quotient rules, and a closing `ring` or `field_simp` checks an
identity between rational expressions. (c) Finite sums and matrices: Jensen's inequality for the
concave function `-x log x` (entropy bound), the spectral theorem for Hermitian matrices, and
block-matrix multiplication.

Known results and how the routes compare.
* Star-calculus. [GrossmanKatz1972] introduces the bigeometric derivative, which the authors' web site
  calls scale free and closely related to elasticity. The form `exp (x f'(x) / f(x))`, the statement
  that a general calculus is the classical calculus of `beta^-1 o f o alpha` mapped back, and the
  section and page numbers (Sect. 4.3, 6.8) come from an earlier recorded reading and were not
  rechecked. The site has no table of contents, so the section numbers in the headings (5.3, 6.1,
  6.3) are the registry's and were not checked. We did not find a proof of these statements in the
  sources consulted, so we make no route claim for sections 3-5. The meta-calculus of sections 6-8
  is the registry's formulas; [Gro1981] was a catalogue entry only.
* Transported arithmetic. [Czachor2016] (Sect. II) defines the four operations from a bijection onto
  a subset of R and says associativity, commutativity and distributivity are easily verified (details
  deferred to an earlier preprint). Route: variant. The bijection here is onto R, so Mathlib's
  `Equiv.field` gives the whole field by transport.
* Shannon entropy. [Shannon1948] Sect. 6 lists, after Theorem 2, that H = 0 only for a certain
  outcome and that H is largest, `log n`, when all probabilities are equal, with an intuitive remark
  and no proof in the text we read; [WikiEntropy2026] states the same bound without a proof. We found
  no published proof to compare with; ours is Jensen's inequality for `negMulLog`.
* Fermi kernel. The logistic function has derivative `(1/4) sech^2 (x/2)` [WikiLogistic2026]; the
  Fermi occupation is the logistic function of `-E / kT`. Route: variant; ours differentiates
  `1 / (1 + exp (E/kT))` by the reciprocal rule and rewrites `cosh` in exponentials. The Zandvliet
  2022 source named in the heading was not located, so it is not cited.
* Four-point form. [ArkaniHamed2017] (Introduction) pulls `ds/s - dt/t` back to `s + t = c` and gets
  `ds (1/s + 1/t)`. Route: same one-line pullback, stated here as a derivative of `log s - log (C - s)`.
* Black holes. [WikiHawking2026] gives the temperature, the photon power and the lifetime; [WikiBHT2026]
  gives `S = k_B A / (4 l_P^2)`. They give formulas, not derivations, so there is no route to compare.
  For the first law, our algebra differentiates `4 pi k_B G M^2 / (hbar c)`.
* Gamma integral. [WikiGamma2026] (Sect. 2.1) has the integral definition and `Gamma n = (n - 1)!`.
* Angle between rays. [WikiFS2026] gives the Fubini-Study distance as an arccosine of the overlap.
  [Braunstein1994] was read as an abstract only and is cited for the statistical distance, nothing more.
* Stationary states and spectral functions. [Tokmakoff2014] (Sect. 1.4 of the edition we opened) has
  the phase evolution of an eigenstate and that a function of an operator acts on its eigenstates by
  the function of the eigenvalue.
* Von Neumann entropy. [Almheiri2021] (eq. (4.1)) and [WikiVN2026] give the trace form, the eigenvalue
  form and the bounds. Ours diagonalises with the spectral theorem and uses the cyclic trace.
* Diffusion distance. [Coifman2006] Proposition 1 and Appendix A (eq. A.1), see section 22. Route:
  variant: theirs expands in an orthonormal basis of a weighted space for a symmetric kernel; ours is
  a purely algebraic identity for a pi-orthonormal eigenbasis.
* Real embedding. [Hoffreumon2025] eq. (2) is the block map on Hermitian matrices. The matrix-product
  statements proved here were not found in the text we read.
* Spinor crossing. [Dixon2013] Sect. 5.2; see section 24.

References
* [GrossmanKatz1972] Michael Grossman and Robert Katz, "Non-Newtonian Calculus", Lee Press, 1972,
  ISBN 0912938013.
* [Gro1981] Jane Grossman, "Meta-Calculus: Differential and Integral", 1981, ISBN 0977117022
  (catalogue entry only).
* [WikiElasticity2026] Wikipedia contributors, "Elasticity of a function", Wikipedia, 2026.
* [Czachor2016] Marek Czachor, "Relativity of arithmetic as a fundamental symmetry of physics",
  Quantum Studies: Mathematics and Foundations 3, 123-133, 2016, arXiv:1412.8583.
* [Shannon1948] Claude E. Shannon, "A Mathematical Theory of Communication", Bell System Technical
  Journal, 1948 (full text opened; no identifier seen).
* [WikiEntropy2026] Wikipedia contributors, "Entropy (information theory)", Wikipedia, 2026.
* [WikiLogistic2026] Wikipedia contributors, "Logistic function", Wikipedia, 2026.
* [ArkaniHamed2017] Nima Arkani-Hamed, Yuntao Bai, Song He and Gongwang Yan, "Scattering Forms and the
  Positive Geometry of Kinematics, Color and the Worldsheet", JHEP 05 (2018) 096, arXiv:1711.09102.
* [WikiHawking2026] Wikipedia contributors, "Hawking radiation", Wikipedia, 2026.
* [WikiBHT2026] Wikipedia contributors, "Black hole thermodynamics", Wikipedia, 2026.
* [WikiSepVar2026] Wikipedia contributors, "Separation of variables", Wikipedia, 2026.
* [WikiGamma2026] Wikipedia contributors, "Gamma function", Wikipedia, 2026.
* [WikiFS2026] Wikipedia contributors, "Fubini-Study metric", Wikipedia, 2026.
* [Braunstein1994] Samuel L. Braunstein and Carlton M. Caves, "Statistical distance and the geometry of
  quantum states", Physical Review Letters 72, 3439-3442, 1994 (abstract only; no identifier seen).
* [Tokmakoff2014] Andrei Tokmakoff, "Time Dependent Quantum Mechanics and Spectroscopy", lecture notes,
  2014 edition on Chemistry LibreTexts (no identifier seen).
* [Almheiri2021] Ahmed Almheiri, Thomas Hartman, Juan Maldacena, Edgar Shaghoulian and Amirhossein
  Tajdini, "The entropy of Hawking radiation", Reviews of Modern Physics 93, 035002, 2021,
  arXiv:2006.06872.
* [WikiVN2026] Wikipedia contributors, "Von Neumann entropy", Wikipedia, 2026.
* [Coifman2006] Ronald R. Coifman and Stephane Lafon, "Diffusion maps", Applied and Computational
  Harmonic Analysis 21, 5-30, 2006, doi:10.1016/j.acha.2006.04.006.
* [Hoffreumon2025] Timothee Hoffreumon and Mischa P. Woods, "The Locality of Quantum Theory Does Not
  Require Complex Numbers", arXiv:2504.02808, 2025.
* [Dixon2013] Lance J. Dixon, "A brief introduction to modern amplitude methods", CERN-2014-008,
  pp. 31-67, 2013, arXiv:1310.5353.
-/

import GccLeanLab.LaneC

noncomputable section

open MeasureTheory Set Filter Topology

namespace GCC

/-! ## 1. F002, F003, F004: identity, exponential and logarithmic generators

meta_calculus/core/generators.py classes `Identity`, `Exponential`, `Log`:
each implements a forward map, a derivative and an inverse. Here a generator `alpha` maps ordinary
numbers into its range, a `Chart` `g = alpha^-1` (a bijection, see Capstone.lean) reads them back, and
the arithmetic on generated values is `gadd g x y = g^-1 (g x + g y)`
and `gmul g x y = g^-1 (g x * g y)`. The proofs unfold these definitions and use Mathlib's
derivative facts for `exp` and `log`. -/

/-- F002: the identity generator `alpha(x) = x`, a chart on R. -/
def idGen : Chart Real Real := Equiv.refl Real

/-- The identity chart sends `x` to `x`; true by definition. -/
theorem idGen_apply (x : Real) : idGen x = x := rfl

/-- The inverse of the identity chart is the identity; true by definition. -/
theorem idGen_symm_apply (y : Real) : idGen.symm y = y := rfl

/-- Python `Identity.derivative` returns 1: the identity has derivative 1 at every point (Mathlib's
`hasDerivAt_id'`). -/
theorem idGen_hasDerivAt (x : Real) : HasDerivAt (fun t => idGen t) 1 x :=
  hasDerivAt_id' x

/-- Identity-generated arithmetic is ordinary arithmetic: `gadd idGen x y = x + y`, since mapping by
the identity changes nothing. -/
theorem gadd_idGen (x y : Real) : gadd idGen x y = x + y := rfl

/-- Identity-generated multiplication is ordinary multiplication. -/
theorem gmul_idGen (x y : Real) : gmul idGen x y = x * y := rfl

/-- `logChart` read as a function: the chart sends a positive real `x` to the real number `log x`;
true by definition. -/
theorem logChart_apply (x : PosReal) : logChart x = Real.log x.1 := rfl

/-- F003: the exponential generator `alpha(x) = exp(x)`, a chart from R onto
the positive reals; its inverse is `log`. -/
def expGen : Chart Real PosReal := logChart.symm

/-- The exponential generator sends `x` to `exp x`, read as a positive real. -/
theorem expGen_apply (x : Real) : (expGen x).1 = Real.exp x := rfl

/-- The inverse of the exponential generator is the logarithm. -/
theorem expGen_symm_apply (y : PosReal) : expGen.symm y = Real.log y.1 := rfl

/-- Python `Exponential.derivative` returns `exp(x)`. -/
theorem expGen_hasDerivAt (x : Real) :
    HasDerivAt (fun t => (expGen t).1) (Real.exp x) x :=
  Real.hasDerivAt_exp x

/-- The range is exactly (0, inf), Mathlib's `Real.range_exp`; Python's inverse returns NaN off it. -/
theorem range_expGen : Set.range (fun x => (expGen x).1) = Set.Ioi 0 :=
  Real.range_exp

/-- exp-generated addition on (0, inf) is ordinary multiplication. -/
theorem gadd_logChart (x y : PosReal) : (gadd logChart x y).1 = x.1 * y.1 := by
  -- Unfold the exp-chart sum: it is `exp (log x + log y)`, by the definition of the chart and its
  -- inverse.
  change Real.exp (Real.log x.1 + Real.log y.1) = x.1 * y.1
  -- `exp` turns a sum into a product, and `exp (log x) = x` for `x > 0`; so the value is `x * y`.
  rw [Real.exp_add, Real.exp_log x.2, Real.exp_log y.2]

/-- exp-generated multiplication is `x ^ log y`. -/
theorem gmul_logChart (x y : PosReal) :
    (gmul logChart x y).1 = x.1 ^ Real.log y.1 := by
  -- Unfold the exp-chart product: it is `exp (log x * log y)`.
  change Real.exp (Real.log x.1 * Real.log y.1) = x.1 ^ Real.log y.1
  -- For `x > 0`, Mathlib defines the real power `x ^ s` as `exp (log x * s)`; this is exactly that
  -- form.
  rw [Real.rpow_def_of_pos x.2]

/-- The zero of exp-generated arithmetic is `exp 0 = 1`. -/
theorem gzero_logChart : (gzero logChart).1 = 1 := Real.exp_zero

/-- F004: the logarithmic generator `alpha(x) = ln(x)` on its domain (0, inf);
its inverse is `exp`. -/
def logGen : Chart PosReal Real := logChart

/-- The logarithmic generator sends `x > 0` to `log x`; true by definition. -/
theorem logGen_apply (x : PosReal) : logGen x = Real.log x.1 := rfl

/-- The inverse of the logarithmic generator is `exp`; true by definition. -/
theorem logGen_symm_apply (y : Real) : (logGen.symm y).1 = Real.exp y := rfl

/-- Python `Log.derivative` returns `1/x` for `x > 0`: Mathlib's `Real.hasDerivAt_log` for `x /= 0`,
rewritten as `1 / x`. -/
theorem logGen_hasDerivAt {x : Real} (hx : 0 < x) :
    HasDerivAt Real.log (1 / x) x := by
  rw [one_div]
  exact Real.hasDerivAt_log hx.ne'

/-- The exponential generator is the inverse chart of the logarithmic generator; true by definition. -/
theorem expGen_eq_logGen_symm : expGen = logGen.symm := rfl

/-- ln-generated addition on R is log-sum-exp. -/
theorem gadd_logGen_symm (x y : Real) :
    gadd logGen.symm x y = Real.log (Real.exp x + Real.exp y) := rfl

/-- ln-generated multiplication on R is ordinary addition. -/
theorem gmul_logGen_symm (x y : Real) : gmul logGen.symm x y = x + y := by
  -- Unfold ln-multiplication: it is `log (exp x * exp y)`, by the definition of the chart.
  change Real.log (Real.exp x * Real.exp y) = x + y
  -- `exp x * exp y = exp (x + y)`, and `log (exp s) = s`; so the value is `x + y`.
  rw [<- Real.exp_add, Real.log_exp]

/-! ## 2. NNC_GENERATOR (Grossman-Katz 1972, section 5.3)

A generator is a one-to-one map `alpha : R -> R`. It is an equivalence of R onto its range A, and
alpha-arithmetic on A is: pull the two numbers back by alpha^-1, add or multiply, push forward
by alpha. The section number is the registry's; see [GrossmanKatz1972] in the header. -/

/-- NNC_GENERATOR: a one-to-one `alpha : R -> R` is an equivalence of R onto its
range A, the realm of alpha-arithmetic. -/
def nncGen (alpha : Real -> Real) (h : Function.Injective alpha) :
    Equiv Real (Set.range alpha) :=
  Equiv.ofInjective alpha h

/-- The chart `nncGen alpha h` sends `x` to `alpha x`; true by definition. -/
theorem nncGen_apply (alpha : Real -> Real) (h : Function.Injective alpha)
    (x : Real) : (nncGen alpha h x).1 = alpha x := rfl

/-- alpha carries ordinary addition to alpha-addition on A: the alpha-sum of `alpha x` and `alpha y`
is `alpha (x + y)`. -/
theorem nncGen_add (alpha : Real -> Real) (h : Function.Injective alpha)
    (x y : Real) :
    gadd (nncGen alpha h).symm (nncGen alpha h x) (nncGen alpha h y)
      = nncGen alpha h (x + y) := by
  -- Unfold `gadd`: the alpha-sum is alpha of (the preimage of `alpha x` plus the preimage of `alpha
  -- y`); the preimages are `x` and `y`, so the value is `alpha (x + y)`. `simp` cancels the inverse
  -- pairs.
  simp [gadd]

/-- alpha carries ordinary multiplication to alpha-multiplication on A: the alpha-product of `alpha
x` and `alpha y` is `alpha (x * y)`; same argument as for addition. -/
theorem nncGen_mul (alpha : Real -> Real) (h : Function.Injective alpha)
    (x y : Real) :
    gmul (nncGen alpha h).symm (nncGen alpha h x) (nncGen alpha h y)
      = nncGen alpha h (x * y) := by
  simp [gmul]

/-- The identity map is one-to-one, hence a generator. -/
theorem id_isGenerator : Function.Injective (fun x : Real => x) :=
  fun _ _ h => h

/-- `exp` is one-to-one, by Mathlib's `Real.exp_injective`. -/
theorem exp_isGenerator : Function.Injective Real.exp := Real.exp_injective

/-- The map `x |-> sqrt |x|` (an earlier candidate generator, `Sqrt`) is not a generator: it takes
the same value at 1 and -1, so it is not one-to-one. -/
theorem sqrtAbs_not_isGenerator :
    Not (Function.Injective (fun x : Real => Real.sqrt |x|)) := by
  intro h
  -- Injectivity would force `1 = -1`, because `sqrt |1| = sqrt |-1|`.
  have h1 := @h 1 (-1) (by simp)
  -- `1 = -1` is false in the reals, a contradiction.
  norm_num at h1

/-! ## 3. NNC_STAR_ISOMORPHISM (Grossman-Katz 1972, section 6.1)

Charts are the inverses of generators: `a = alpha^-1 : A -> R`,
`b = beta^-1 : B -> R`. The star-isomorphism `iota = beta o alpha^-1 : A -> B` carries
alpha-arithmetic to beta-arithmetic. Each identity below is proved the same way: two elements
of B are equal when their b-images are (`b` is injective), and the b-image of each side
simplifies to a real-number expression. Section number as in the registry. -/

variable {X Y : Type*}

/-- Generated division `g^-1 (g x / g y)`. -/
def gdiv {A B : Type*} [Div B] (g : Chart A B) (x y : A) : A :=
  g.symm (g x / g y)

/-- The chart of a generated quotient is the quotient of the charts: `g (gdiv g x y) = g x / g y`. -/
@[simp] theorem apply_gdiv {A B : Type*} [Div B] (g : Chart A B) (x y : A) :
    g (gdiv g x y) = g x / g y := by
  simp [gdiv]

/-- NNC_STAR_ISOMORPHISM: `iota = beta o alpha^-1 : A -> B`. -/
def iota (a : Chart X Real) (b : Chart Y Real) : Equiv X Y := a.trans b.symm

/-- `iota` first applies `a` to land in R, then returns by `b^-1`; true by definition. -/
theorem iota_apply (a : Chart X Real) (b : Chart Y Real) (x : X) :
    iota a b x = b.symm (a x) := rfl

/-- Reading `iota x` through `b` gives back `a x`: `iota` only changes the chart. -/
@[simp] theorem b_iota (a : Chart X Real) (b : Chart Y Real) (x : X) :
    b (iota a b x) = a x := by
  simp [iota]

/-- Generator form: `iota(alpha t) = beta t`, i.e. `iota(x) = beta(alpha^-1 x)`. -/
theorem iota_nncGen (alpha beta : Real -> Real) (ha : Function.Injective alpha)
    (hb : Function.Injective beta) (t : Real) :
    (iota (nncGen alpha ha).symm (nncGen beta hb).symm (nncGen alpha ha t)).1
      = beta t := by
  -- Unfold `iota`: it sends `alpha t` to `beta` of the `a`-coordinate of `alpha t`, which is `t`; so
  -- the value is `beta t`.
  simp [iota, nncGen_apply]

/-- `iota` is one-to-one and onto B; it is an equivalence by construction. -/
theorem iota_bijective (a : Chart X Real) (b : Chart Y Real) :
    Function.Bijective (iota a b) :=
  (iota a b).bijective

/-- `iota` carries generated addition to generated addition: `iota (x (+)_a y) = iota x (+)_b iota
y`. -/
theorem iota_gadd (a : Chart X Real) (b : Chart Y Real) (x y : X) :
    iota a b (gadd a x y) = gadd b (iota a b x) (iota a b y) := by
  -- Compare b-images; `simp` rewrites both sides with `b_iota` and the chart formula for generated
  -- addition, and they become the same real sum.
  apply b.injective
  simp

/-- `iota` carries generated subtraction to generated subtraction. -/
theorem iota_gsub (a : Chart X Real) (b : Chart Y Real) (x y : X) :
    iota a b (gsub a x y) = gsub b (iota a b x) (iota a b y) := by
  -- Compare b-images; both sides become the same real difference.
  apply b.injective
  simp

/-- `iota` carries generated multiplication to generated multiplication. -/
theorem iota_gmul (a : Chart X Real) (b : Chart Y Real) (x y : X) :
    iota a b (gmul a x y) = gmul b (iota a b x) (iota a b y) := by
  -- Compare b-images; both sides become the same real product.
  apply b.injective
  simp

/-- `iota` carries generated division to generated division. -/
theorem iota_gdiv (a : Chart X Real) (b : Chart Y Real) (x y : X) :
    iota a b (gdiv a x y) = gdiv b (iota a b x) (iota a b y) := by
  -- Compare b-images; both sides become the same real quotient.
  apply b.injective
  simp

/-- `iota` carries the generated zero to the generated zero. -/
theorem iota_gzero (a : Chart X Real) (b : Chart Y Real) :
    iota a b (gzero a) = gzero b := by
  -- Compare b-images; both sides have b-image 0.
  apply b.injective
  simp

/-- `iota` carries the generated one to the generated one. -/
theorem iota_gone (a : Chart X Real) (b : Chart Y Real) :
    iota a b (gone a) = gone b := by
  -- Compare b-images; both sides have b-image 1.
  apply b.injective
  simp

/-- Order: under the chart-induced orders (`x <_alpha y` iff `a x < a y`),
iota preserves and reflects order. -/
theorem iota_lt_iff (a : Chart X Real) (b : Chart Y Real) (x y : X) :
    b (iota a b x) < b (iota a b y) <-> a x < a y := by
  simp

/-! ## 4. NNC_STAR_DERIVATIVE (Grossman-Katz 1972, section 6.3)

The star-derivative of `f : A -> B` at `x0` is the limit, in the topologies carried over by the
charts, of the b-quotient of the b-change of `f` over the b-change of the argument. Main fact
(`starTendsto_quot_iff`): that limit is `L` exactly when the coordinate representative
`b o f o a^-1 : R -> R` has the ordinary derivative `b L`. So the star-calculus is the ordinary
calculus read through two charts; [GrossmanKatz1972] describes the general calculus this way (an
earlier reading, not rechecked; see the header). Section number as in the registry. -/

/-- The beta-quotient of beta-changes
`[f(x) -_beta f(x0)] /_beta [iota(x) -_beta iota(x0)]`. -/
def starQuot (a : Chart X Real) (b : Chart Y Real) (f : X -> Y) (x0 x : X) : Y :=
  gdiv b (gsub b (f x) (f x0)) (gsub b (iota a b x) (iota a b x0))

/-- The b-image of the star quotient is the ordinary difference quotient of the coordinate values,
`(b (f x) - b (f x0)) / (a x - a x0)`. -/
theorem b_starQuot (a : Chart X Real) (b : Chart Y Real) (f : X -> Y)
    (x0 x : X) :
    b (starQuot a b f x0 x) = (b (f x) - b (f x0)) / (a x - a x0) := by
  simp [starQuot]

/-- The coordinate representative `beta^-1 o f o alpha` on R. -/
def coordRep (a : Chart X Real) (b : Chart Y Real) (f : X -> Y) : Real -> Real :=
  fun t => b (f (a.symm t))

/-- The *-limit, read through the charts: x tends to x0 in the alpha-topology
(punctured) and values converge in the beta-topology. -/
def StarTendsto (a : Chart X Real) (b : Chart Y Real) (F : X -> Y) (x0 : X)
    (L : Y) : Prop :=
  Tendsto (fun t => b (F (a.symm t))) (nhdsWithin (a x0) (compl {a x0}))
    (nhds (b L))

/-- The *-derivative value: `b^-1` of Mathlib's `deriv` of the coordinate representative at `a x0`. It is the
star-derivative when the representative is differentiable there; otherwise `deriv` is 0 and the value is
`b^-1 0`. -/
def starDeriv (a : Chart X Real) (b : Chart Y Real) (f : X -> Y) (x0 : X) : Y :=
  b.symm (deriv (coordRep a b f) (a x0))

/-- NNC_STAR_DERIVATIVE: the *-limit of the beta-quotient is L exactly when the coordinate
representative has classical derivative `b L` at `a x0`. No hypotheses beyond the charts. -/
theorem starTendsto_quot_iff (a : Chart X Real) (b : Chart Y Real) (f : X -> Y)
    (x0 : X) (L : Y) :
    StarTendsto a b (starQuot a b f x0) x0 L
      <-> HasDerivAt (coordRep a b f) (b L) (a x0) := by
  -- A function has derivative `c` at a point exactly when its slope (difference quotient) tends to `c`
  -- as the second point tends to the first without equalling it; this is Mathlib's slope
  -- characterisation of the derivative.
  rw [hasDerivAt_iff_tendsto_slope]
  -- Both sides are limits of functions of t; they are the same function, so compare them pointwise.
  refine tendsto_congr (fun t => ?_)
  -- At the point t, the star quotient has b-image `(b (f (a^-1 t)) - b (f x0)) / (t - a x0)`, which is
  -- the slope of the coordinate representative between `a x0` and `t`.
  rw [b_starQuot, slope_def_field]
  simp [coordRep]

/-- Where the coordinate representative is differentiable at `a x0` (hypothesis `hf`) the *-limit
exists and is `starDeriv`; the value lies in B by its type. -/
theorem starTendsto_starDeriv {a : Chart X Real} {b : Chart Y Real} {f : X -> Y}
    {x0 : X} (hf : DifferentiableAt Real (coordRep a b f) (a x0)) :
    StarTendsto a b (starQuot a b f x0) x0 (starDeriv a b f x0) := by
  -- By the main equivalence it suffices to show the representative has derivative `b (starDeriv ...)`
  -- at `a x0`.
  rw [starTendsto_quot_iff]
  -- `starDeriv` is `b^-1` of the ordinary derivative, and `b (b^-1 y) = y`, so the target value is the
  -- ordinary `deriv` of the representative.
  simp only [starDeriv, Equiv.apply_symm_apply]
  -- A function differentiable at a point has derivative equal to its `deriv`.
  exact hf.hasDerivAt

/-- *-limits are unique: if the b-quotient has *-limit `L` then `L` equals `starDeriv`. -/
theorem starTendsto_unique {a : Chart X Real} {b : Chart Y Real} {f : X -> Y}
    {x0 : X} {L : Y} (h : StarTendsto a b (starQuot a b f x0) x0 L) :
    L = starDeriv a b f x0 := by
  -- Turn the limit statement into `HasDerivAt` of the representative with value `b L`.
  rw [starTendsto_quot_iff] at h
  -- Elements of B are equal when their b-images are, since `b` is injective.
  apply b.injective
  simp only [starDeriv, Equiv.apply_symm_apply]
  -- A function with derivative `b L` has `deriv` equal to `b L` (derivatives are unique).
  exact h.deriv.symm

/-- beta-additivity: if the coordinate representatives of `f` and `g` are differentiable at `a x0`,
the star-derivative of the b-sum `f (+)_b g` is the b-sum of the star-derivatives. -/
theorem starDeriv_gadd {a : Chart X Real} {b : Chart Y Real} {f g : X -> Y}
    {x0 : X} (hf : DifferentiableAt Real (coordRep a b f) (a x0))
    (hg : DifferentiableAt Real (coordRep a b g) (a x0)) :
    starDeriv a b (fun x => gadd b (f x) (g x)) x0
      = gadd b (starDeriv a b f x0) (starDeriv a b g x0) := by
  -- The coordinate representative of a b-sum is the pointwise ordinary sum of the representatives,
  -- because `b` turns b-addition into addition.
  have hrep : coordRep a b (fun x => gadd b (f x) (g x))
      = fun t => coordRep a b f t + coordRep a b g t := by
    funext t
    simp [coordRep]
  -- Compare b-images: the left is the derivative of the sum of the coordinate representatives, the right is
  -- the sum of their derivatives (sum rule), all at `a x0`.
  apply b.injective
  simp only [starDeriv, Equiv.apply_symm_apply, apply_gadd]
  rw [hrep]
  -- Sum rule: the derivative of a sum of differentiable functions is the sum of the derivatives.
  exact (hf.hasDerivAt.add hg.hasDerivAt).deriv

/-- beta-homogeneity: for a constant `c` in B and a differentiable representative of `f`, the
star-derivative of `c (x)_b f` is `c (x)_b` the star-derivative of `f`. -/
theorem starDeriv_gmul_const {a : Chart X Real} {b : Chart Y Real} {f : X -> Y}
    {x0 : X} (c : Y) (hf : DifferentiableAt Real (coordRep a b f) (a x0)) :
    starDeriv a b (fun x => gmul b c (f x)) x0 = gmul b c (starDeriv a b f x0) := by
  -- The representative of `c (x)_b f` is the real constant `b c` times the representative of `f`.
  have hrep : coordRep a b (fun x => gmul b c (f x))
      = fun t => b c * coordRep a b f t := by
    funext t
    simp [coordRep]
  apply b.injective
  simp only [starDeriv, Equiv.apply_symm_apply, apply_gmul]
  -- Constant-multiple rule: `(k g)' = k g'` for a differentiable `g`.
  rw [hrep, deriv_const_mul _ hf]

/-- Identity charts give the classical derivative: `starDeriv` is `deriv` (true by definition). -/
theorem starDeriv_classical (f : Real -> Real) (x : Real) :
    starDeriv (Equiv.refl Real) (Equiv.refl Real) f x = deriv f x := rfl

/-- For a positive-valued function whose real form is differentiable at `x`, the identity chart
on arguments and the log chart on values give the geometric derivative at `x`. -/
theorem starDeriv_geometric (f : Real -> PosReal) (x : Real)
    (hf : DifferentiableAt Real (fun t => (f t).1) x) :
    (starDeriv (Equiv.refl Real) logChart f x).1
      = geomDeriv (fun t => (f t).1) x := by
  -- For a positive differentiable function the geometric derivative is `exp` of the ordinary derivative
  -- of `log f` (`geomDeriv_eq_exp_deriv_log`, which needs `f x /= 0`, true because `f x` is a `PosReal`).
  rw [geomDeriv_eq_exp_deriv_log hf (f x).2.ne']
  -- The star-derivative with the log chart on values is that same expression by definition.
  rfl

/-- Log on both axes: the bigeometric derivative of MetaCalculus.lean (the two definitions coincide,
so the proof is `rfl`). -/
theorem starDeriv_bigeometric (f : PosReal -> PosReal) (x : PosReal) :
    (starDeriv logChart logChart f x).1 = bgDerivMul f x := rfl

/-! ## 5. BG_DERIVATIVE (Grossman-Katz 1972, section 4.3)

The bigeometric derivative uses the log chart on both argument and value. Let `f` map positive reals
to positive reals and agree there with a real function `F` differentiable at `x > 0`. Then it equals
`exp (x F'(x) / F(x))`, the exponential of the elasticity
(the derivative of `log F` with respect to `log x`, see [WikiElasticity2026]). [GrossmanKatz1972]
has the form `exp (x f'(x) / f(x))`, from an earlier reading that was not rechecked (header). Section
number as in the
registry. -/

/-- For positive `x`, `x0` and positive values of `f`, the bigeometric quotient has the form
`(f(x)/f(x0))^(1/(ln x - ln x0))` (positivity is carried by `PosReal`). The Lean equality also holds at
`x = x0`, where both sides are 1 because Lean's `y / 0 = 0` makes the exponent 0. -/
theorem starQuot_logChart (f : PosReal -> PosReal) (x0 x : PosReal) :
    (starQuot logChart logChart f x0 x).1
      = ((f x).1 / (f x0).1) ^ (1 / (Real.log x.1 - Real.log x0.1)) := by
  -- A positive real equals `exp` of its logarithm; apply this to the quotient.
  have hq : (starQuot logChart logChart f x0 x).1
      = Real.exp (logChart (starQuot logChart logChart f x0 x)) :=
    (Real.exp_log (starQuot logChart logChart f x0 x).2).symm
  -- The log of the quotient is `(log f x - log f x0) / (log x - log x0)` (`b_starQuot`); write the
  -- target power `y ^ s` as `exp (s log y)` for `y = f x / f x0 > 0`, and split the log of a ratio into
  -- a difference of logs.
  rw [hq, b_starQuot, Real.rpow_def_of_pos (div_pos (f x).2 (f x0).2),
    Real.log_div (f x).2.ne' (f x0).2.ne']
  simp only [logChart_apply]
  -- Both sides are `exp` of something, so compare the exponents.
  congr 1
  -- The exponents agree: dividing by `log x - log x0` is multiplying by its reciprocal.
  ring

/-- BG_DERIVATIVE, log form: if `f` agrees with a real function `F` on the positive reals (`hF`) and
`F` is differentiable at `x` (`hd`), the bigeometric log-derivative is the elasticity `x F'(x) /
F(x)`. -/
theorem bgDeriv_eq_elasticity (f : PosReal -> PosReal) (F : Real -> Real)
    (hF : forall x : PosReal, (f x).1 = F x.1) (x : PosReal)
    (hd : DifferentiableAt Real F x.1) :
    bgDeriv f x = x.1 * deriv F x.1 / F x.1 := by
  unfold bgDeriv
  -- In the log chart the argument is `u = log x`, so `f (exp u) = F (exp u)` by the agreement
  -- hypothesis; rewrite the function accordingly.
  have hfun : (fun u : Real => Real.log (f (logChart.symm u)).1)
      = fun u => Real.log (F (Real.exp u)) := by
    funext u
    rw [hF]
    rfl
  rw [hfun]
  -- `exp (log x) = x` for `x > 0`.
  have hexp : Real.exp (Real.log x.1) = x.1 := Real.exp_log x.2
  -- `F x = (f x).1` is positive because `f` takes values in the positive reals, so it is nonzero; this
  -- is needed to differentiate `log F`.
  have hFx : Ne (F x.1) 0 := by
    rw [<- hF x]
    exact (f x).2.ne'
  -- `F` has derivative `deriv F x` at the point `exp (log x)`, which is `x`.
  have hF' : HasDerivAt F (deriv F x.1) (Real.exp (Real.log x.1)) := by
    rw [hexp]
    exact hd.hasDerivAt
  -- Chain rule: `F o exp` has derivative `F'(exp u) * exp u` at `u = log x`; then the log of a
  -- nonvanishing differentiable function has derivative (its derivative) / (its value)
  -- (`HasDerivAt.log`).
  have h2 := (hF'.comp (Real.log x.1) (Real.hasDerivAt_exp (Real.log x.1))).log
    (by simp only [Function.comp_apply, hexp]; exact hFx)
  -- Read off the derivative as a number.
  have h3 : deriv (fun u => Real.log (F (Real.exp u))) (Real.log x.1)
      = deriv F x.1 * Real.exp (Real.log x.1)
        / Function.comp F Real.exp (Real.log x.1) := h2.deriv
  -- Substitute, then use `exp (log x) = x`: the value is `F'(x) * x / F(x)`; `ring` reorders the
  -- product into `x * F'(x) / F(x)`.
  rw [h3]
  simp only [Function.comp_apply, hexp]
  ring

/-- BG_DERIVATIVE: `D_BG[f](x) = exp(x F'(x) / F(x))`, under the same hypotheses as
`bgDeriv_eq_elasticity`. -/
theorem bgDerivMul_eq_exp_elasticity (f : PosReal -> PosReal) (F : Real -> Real)
    (hF : forall x : PosReal, (f x).1 = F x.1) (x : PosReal)
    (hd : DifferentiableAt Real F x.1) :
    bgDerivMul f x = Real.exp (x.1 * deriv F x.1 / F x.1) := by
  -- `bgDerivMul` is `exp` of the log-derivative `bgDeriv` by definition; insert the previous theorem.
  rw [bgDerivMul, bgDeriv_eq_elasticity f F hF x hd]

/-! ## 6. META_WEIGHT_DOMAIN (Grossman 1981, section 2.2)

A weight is a continuous positive function on R. With input weight `u` and output weight `v`,
the meta-derivative multiplies `deriv f` by `v / u` (`metaDeriv`, imported) and the meta-integral
(`metaIntegral`, in LaneC.lean) weights the integrand by `u`. These
are the registry's formulas. [Gro1981] was available to us as a catalogue entry only (header), so
we do not say what the book states. -/

/-- META_WEIGHT_DOMAIN: a weight function is continuous and positive on R. -/
def IsWeight (w : Real -> Real) : Prop := Continuous w /\ forall x, 0 < w x

/-- The constant function 1 is a weight. -/
theorem isWeight_one : IsWeight (fun _ => 1) :=
  And.intro continuous_const (fun _ => one_pos)

/-- `exp` is a weight: continuous (`Real.continuous_exp`) and positive. -/
theorem isWeight_exp : IsWeight Real.exp :=
  And.intro Real.continuous_exp Real.exp_pos

/-- Products of weights are weights: products of continuous functions are continuous, and products
of positive numbers are positive. -/
theorem IsWeight.mul {u v : Real -> Real} (hu : IsWeight u) (hv : IsWeight v) :
    IsWeight (fun x => u x * v x) :=
  And.intro (hu.1.mul hv.1) (fun x => mul_pos (hu.2 x) (hv.2 x))

/-- The ratio `v/u` that scales the meta-derivative is itself a weight. -/
theorem IsWeight.div {u v : Real -> Real} (hu : IsWeight u) (hv : IsWeight v) :
    IsWeight (fun x => v x / u x) :=
  And.intro (hv.1.div hu.1 (fun x => (hu.2 x).ne')) (fun x => div_pos (hv.2 x) (hu.2 x))

/-- Not every function is a weight. -/
theorem not_isWeight_id : Not (IsWeight (fun x : Real => x)) := by
  intro h
  -- A weight is positive at 0, but the identity function is 0 there.
  have := h.2 0
  -- `0 < 0` is false, a contradiction.
  norm_num at this

/-- For weights `u` and `v`, `metaDeriv u v f a` is positive exactly when Mathlib's `deriv f a` is positive,
since the scale factor `v a / u a` is positive. -/
theorem metaDeriv_pos_iff {u v : Real -> Real} (hu : IsWeight u) (hv : IsWeight v)
    (f : Real -> Real) (a : Real) :
    0 < metaDeriv u v f a <-> 0 < deriv f a := by
  -- The factor `v a / u a` is a quotient of positive numbers.
  have hc : 0 < v a / u a := div_pos (hv.2 a) (hu.2 a)
  -- The meta-derivative is `(v a / u a) * deriv f a`.
  unfold metaDeriv
  -- A positive factor does not change the sign of a product: `c * d > 0` with `c > 0` iff `d > 0`.
  exact Iff.intro (fun h => (pos_iff_pos_of_mul_pos h).mp hc) (fun h => mul_pos hc h)

/-- For weights `u` and `v`, `metaDeriv u v f a` is zero exactly when Mathlib's `deriv f a` is zero,
since the scale factor `v a / u a` is nonzero. -/
theorem metaDeriv_eq_zero_iff {u v : Real -> Real} (hu : IsWeight u)
    (hv : IsWeight v) (f : Real -> Real) (a : Real) :
    metaDeriv u v f a = 0 <-> deriv f a = 0 := by
  unfold metaDeriv
  simp [(hv.2 a).ne', (hu.2 a).ne']

/-- META_FTC_I holds for every weight pair: for `u` a weight, `f` continuous on `[r, s]` and `r < x
< s`, the meta-derivative of the meta-integral up to `x` is `v x * f x`. -/
theorem meta_ftc_I_of_weight {u v f : Real -> Real} {r s x : Real}
    (hu : IsWeight u) (hf : ContinuousOn f (Icc r s)) (hx : r < x /\ x < s) :
    metaDeriv u v (fun t => metaIntegral u f r t) x = v x * f x :=
  meta_ftc_I hu.1 hu.2 hf hx

/-! ## 7. META_MEASURE_ARGUMENT (Grossman 1981, section 2.3)

The registry takes the meta-measure of `[r, s]` as the integral of the weight over it. The limit over
arithmetic partitions is not formalized (docs/THEOREM_MAP.md, section 6). -/

/-- META_MEASURE_ARGUMENT: the meta-measure of [r, s] is `int_r^s u`. -/
def metaMeasure (u : Real -> Real) (r s : Real) : Real :=
  intervalIntegral (fun x => u x) r s volume

/-- It is the meta-integral of the constant 1. -/
theorem metaMeasure_eq_metaIntegral_one (u : Real -> Real) (r s : Real) :
    metaMeasure u r s = metaIntegral u (fun _ => 1) r s := by
  simp [metaMeasure, metaIntegral]

/-- Unit weight gives the oriented length `s - r`: the length when `r <= s`, its negative otherwise. -/
theorem metaMeasure_one (r s : Real) : metaMeasure (fun _ => 1) r s = s - r := by
  simp [metaMeasure]

/-- A weight gives every nondegenerate interval (`r < s`) positive meta-measure: a continuous positive
function has a positive integral over an interval of positive length. -/
theorem metaMeasure_pos {u : Real -> Real} (hu : IsWeight u) {r s : Real}
    (hrs : r < s) : 0 < metaMeasure u r s :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (hu.1.intervalIntegrable r s)
    (fun x _ => hu.2 x) hrs

/-- Additive over adjacent intervals. -/
theorem metaMeasure_add {u : Real -> Real} (hu : IsWeight u) (r s t : Real) :
    metaMeasure u r s + metaMeasure u s t = metaMeasure u r t :=
  intervalIntegral.integral_add_adjacent_intervals (hu.1.intervalIntegrable r s)
    (hu.1.intervalIntegrable s t)

/-- For the weight `exp` the meta-measure of `[r, s]` is `exp s - exp r` (Mathlib's `integral_exp`). -/
theorem metaMeasure_exp (r s : Real) :
    metaMeasure Real.exp r s = Real.exp s - Real.exp r :=
  integral_exp

/-! ## 8. META_CHANGE_ARGUMENT (Grossman 1981, section 2.4)

`metaChange v f r s = int_r^s v(x) f'(x) dx` is defined in LaneC.lean. -/

/-- Unfolding the definition: `metaChange v f r s` is the integral of `v x * f'(x)` from `r` to `s`. -/
theorem metaChange_def (v f : Real -> Real) (r s : Real) :
    metaChange v f r s = intervalIntegral (fun x => v x * deriv f x) r s volume :=
  rfl

/-- The meta-change is the v-meta-integral of f'. -/
theorem metaChange_eq_metaIntegral (v f : Real -> Real) (r s : Real) :
    metaChange v f r s = metaIntegral v (deriv f) r s := rfl

/-- The rejected reading: `v` evaluated at the function value, with integrand `v (f x) * f'(x)`
instead of `v x * f'(x)`. -/
def metaChangeAtValue (v f : Real -> Real) (r s : Real) : Real :=
  intervalIntegral (fun x => v (f x) * deriv f x) r s volume

/-- The argument reading is a different number from the value reading:
v = exp, f(x) = x + 1 on [0, 1] gives `e - 1` against `e^2 - e`. -/
theorem metaChange_ne_atValue :
    Ne (metaChange Real.exp (fun x => x + 1) 0 1)
      (metaChangeAtValue Real.exp (fun x => x + 1) 0 1) := by
  -- The derivative of `x + 1` is the constant 1.
  have hd : deriv (fun x : Real => x + 1) = fun _ => 1 := by
    funext x
    simp
  -- Substitute the derivative: both integrands lose the factor `f' = 1`.
  simp only [metaChange, metaChangeAtValue, hd, mul_one]
  -- The argument reading integrates `exp` from 0 to 1 (`integral_exp`); the value reading integrates
  -- `exp (x + 1)`, which is `exp` over the shifted interval from 1 to 2.
  rw [integral_exp, intervalIntegral.integral_comp_add_right (fun x => Real.exp x)]
  rw [integral_exp]
  -- Suppose the two numbers were equal: `exp 1 - exp 0 = exp (1 + 1) - exp (0 + 1)`.
  intro h
  -- `e > 2`, from `exp x > x + 1` for `x /= 0`.
  have he : (2 : Real) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : Ne (1 : Real) 0)
    linarith
  have h2 : Real.exp (1 + 1) = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
  -- Rewrite `h` as `e - 1 = e * e - e`, that is `e^2 - 2e + 1 = 0`, i.e. `(e - 1)^2 = 0`.
  rw [zero_add, Real.exp_zero, h2] at h
  -- `nlinarith` finds the contradiction: `e > 2` gives `(e - 1)^2 > 1`, against `(e - 1)^2 = 0`; it
  -- needs the product of `he` with itself.
  nlinarith

/-! ## 9. CZACHOR_TRANSPORTED_ARITHMETIC (Czachor 2016, section II)

`gadd f x y = f^-1 (f x + f y)` and `gmul f x y = f^-1 (f x * f y)` are
defined in Capstone.lean, which also transports commutativity,
associativity, identities, inverses and distributivity. Here the whole field
structure is transported at once. [Czachor2016] (Sect. II) defines the four operations from a
bijection onto a subset of R and states associativity, commutativity and distributivity; here the
bijection is onto all of R, so inverses exist too and the whole field comes by transport. -/

/-- A bijection `f : X -> R` makes X a field (Mathlib `Equiv.field`). -/
abbrev czachorField (f : Chart X Real) : Field X := f.field

/-- Its addition is Czachor's `x (+) y = f^-1 (f x + f y)`. -/
theorem czachor_add (f : Chart X Real) (x y : X) :
    letI := czachorField f
    x + y = gadd f x y := rfl

/-- Its multiplication is Czachor's `x (*) y = f^-1 (f x * f y)`. -/
theorem czachor_mul (f : Chart X Real) (x y : X) :
    letI := czachorField f
    x * y = gmul f x y := rfl

/-- f is additive for the transported structure. -/
theorem czachor_map_add (f : Chart X Real) (x y : X) :
    letI := czachorField f
    f (x + y) = f x + f y :=
  Equiv.apply_symm_apply f _

/-- f is multiplicative for the transported structure. -/
theorem czachor_map_mul (f : Chart X Real) (x y : X) :
    letI := czachorField f
    f (x * y) = f x * f y :=
  Equiv.apply_symm_apply f _

/-! ## 10. BH_ENTROPY_CHART

The chart `S |-> exp (S / S_ref)` from R onto the positive reals, for a reference entropy
S_ref > 0 (registry: `max(k_B, S_BH(M0))`). It is strictly increasing, turns sums into products, and
has derivative `S_star * S' / S_ref` along a history; it relabels entropy values and keeps their
order. S_BH(M0) is a free real parameter here and units are not modelled. -/

/-- `S_ref = max(k_B, S_BH(M0))`. -/
def bhSRef (kB SBH0 : Real) : Real := max kB SBH0

/-- The reference entropy is positive whenever `k_B > 0`, since it is at least `k_B`. -/
theorem bhSRef_pos {kB : Real} (SBH0 : Real) (hk : 0 < kB) : 0 < bhSRef kB SBH0 :=
  lt_max_of_lt_left hk

/-- The reference entropy is at least each of its two arguments. -/
theorem le_bhSRef (kB SBH0 : Real) : kB <= bhSRef kB SBH0 /\ SBH0 <= bhSRef kB SBH0 :=
  And.intro (le_max_left _ _) (le_max_right _ _)

/-- `S -> exp(S / S_ref)` is a chart from R onto (0, inf), inverse
`S_ref * log`. -/
def bhEntropyChart (Sref : Real) (h : 0 < Sref) : Chart Real PosReal where
  toFun S := Subtype.mk (Real.exp (S / Sref)) (Real.exp_pos _)
  invFun y := Sref * Real.log y.1
  left_inv S := by
    -- Left inverse: `log (exp t) = t`, so the goal becomes `Sref * (S / Sref) = S`.
    simp only [Real.log_exp]
    -- Cancel `Sref`, which is positive by `h`.
    field_simp
  right_inv y := by
    -- Two positive reals are equal when their underlying real values are.
    apply Subtype.ext
    -- The underlying value is `exp (Sref * log y / Sref)`.
    change Real.exp (Sref * Real.log y.1 / Sref) = y.1
    -- `Sref` cancels, leaving `exp (log y) = y`, true for `y > 0`.
    rw [show Sref * Real.log y.1 / Sref = Real.log y.1 by field_simp, Real.exp_log y.2]

/-- BH_ENTROPY_CHART: `S_star = exp(S / S_ref)` with `S_ref = max(k_B, S_BH(M0))`. -/
def bhEntropyStar (kB SBH0 : Real) (hk : 0 < kB) : Chart Real PosReal :=
  bhEntropyChart (bhSRef kB SBH0) (bhSRef_pos SBH0 hk)

/-- The registry chart sends `S` to `exp (S / max kB SBH0)`; true by definition. -/
theorem bhEntropyStar_apply (kB SBH0 : Real) (hk : 0 < kB) (S : Real) :
    (bhEntropyStar kB SBH0 hk S).1 = Real.exp (S / max kB SBH0) := rfl

/-- Entropy order is preserved: the chart adds no dynamics. -/
theorem bhEntropyChart_strictMono (Sref : Real) (h : 0 < Sref) :
    StrictMono (fun S => (bhEntropyChart Sref h S).1) := by
  intro S T hST
  -- Unfold the chart: compare `exp (S/Sref)` with `exp (T/Sref)`.
  change Real.exp (S / Sref) < Real.exp (T / Sref)
  -- `exp` is strictly increasing, so compare the exponents.
  rw [Real.exp_lt_exp]
  -- `S < T` and `Sref > 0` give `S / Sref < T / Sref`.
  exact div_lt_div_of_pos_right hST h

/-- Additive entropies become multiplicative chart values. -/
theorem bhEntropyChart_add (Sref : Real) (h : 0 < Sref) (S T : Real) :
    (bhEntropyChart Sref h (S + T)).1
      = (bhEntropyChart Sref h S).1 * (bhEntropyChart Sref h T).1 := by
  -- The chart value at `S + T` is `exp ((S + T) / Sref)`; the right side is `exp (S/Sref) * exp
  -- (T/Sref)`.
  change Real.exp ((S + T) / Sref) = Real.exp (S / Sref) * Real.exp (T / Sref)
  -- Split the sum in the exponent; `exp` turns a sum into a product.
  rw [add_div, Real.exp_add]

/-- Along any differentiable entropy history, `d S_star / dt = S_star * S' / S_ref`. Since
`S_star / S_ref > 0`, the chart value's rate has the same sign as the rate `S'` of the entropy. -/
theorem bhEntropyChart_hasDerivAt (Sref : Real) (h : 0 < Sref) {S : Real -> Real}
    {S' t : Real} (hS : HasDerivAt S S' t) :
    HasDerivAt (fun t => (bhEntropyChart Sref h (S t)).1)
      ((bhEntropyChart Sref h (S t)).1 * (S' / Sref)) t :=
  -- Chain rule: `S / Sref` has derivative `S' / Sref` (`HasDerivAt.div_const`), and `exp` of a
  -- differentiable function has derivative `exp (..)` times that (`HasDerivAt.exp`).
  (hS.div_const Sref).exp

/-! ## 11. SCHWARZSCHILD_RADIUS

Algebra for the definition `r_s = 2 G M / c^2`. The metric and its derivation from the Einstein
equations are not formalized. -/

/-- `r_s = 2 G M / c^2`. -/
def schwarzschildRadius (G M c : Real) : Real := 2 * G * M / c ^ 2

/-- The radius is positive when `G`, `M` and `c` are: a product of positive numbers over a positive
power. -/
theorem schwarzschildRadius_pos {G M c : Real} (hG : 0 < G) (hM : 0 < M)
    (hc : 0 < c) : 0 < schwarzschildRadius G M c :=
  div_pos (mul_pos (mul_pos two_pos hG) hM) (pow_pos hc 2)

/-- Proportional to mass. -/
theorem schwarzschildRadius_mul (G M c k : Real) :
    schwarzschildRadius G (k * M) c = k * schwarzschildRadius G M c := by
  unfold schwarzschildRadius
  -- `2 G (k M) / c^2 = k (2 G M / c^2)`: an identity of rational expressions.
  ring

/-- The radius is additive in the mass: `r_s (M + N) = r_s (M) + r_s (N)`. -/
theorem schwarzschildRadius_add (G M N c : Real) :
    schwarzschildRadius G (M + N) c
      = schwarzschildRadius G M c + schwarzschildRadius G N c := by
  unfold schwarzschildRadius
  -- `2 G (M + N) / c^2 = 2 G M / c^2 + 2 G N / c^2`: an identity of rational expressions.
  ring

/-- For `G /= 0` and `c /= 0`, the mass is recovered from the radius by multiplying it by `c^2 / (2 G)`. -/
theorem mass_of_schwarzschildRadius {G M c : Real} (hG : Ne G 0) (hc : Ne c 0) :
    schwarzschildRadius G M c * c ^ 2 / (2 * G) = M := by
  unfold schwarzschildRadius
  -- `field_simp` clears `c^2` and `2 G` (nonzero by `hG`, `hc`), leaving a trivial identity.
  field_simp

/-- The metric factor `1 - r_s / r` vanishes exactly at `r = r_s`, for `r /= 0`. -/
theorem schwarzschild_factor_eq_zero_iff (G M c : Real) {r : Real} (hr : Ne r 0) :
    1 - schwarzschildRadius G M c / r = 0 <-> r = schwarzschildRadius G M c := by
  -- `1 - r_s / r = 0` iff `r_s / r = 1` iff `r_s = r` (for `r /= 0`); the two `eq_comm` rewrites only
  -- turn the equations the right way round.
  rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hr, eq_comm]

/-! ## 12. SHANNON_NORMALIZED_ENTROPY (Shannon 1948, Theorem 2)

Mathlib's `Real.negMulLog x = -x * log x` with `log 0 = 0` carries the
convention `0 * log 0 = 0`. In [Shannon1948], Theorem 2 gives the form of H; the properties proved
here (H = 0 at a certain outcome, maximum `log n` at equal probabilities) are listed in Sect. 6 after
it, with an intuitive remark and no proof in the text we read. The bound `H <= log N` is proved below
by Jensen's inequality for the concave function `negMulLog` with equal weights `1/N`. -/

variable {I : Type*} [Fintype I]

/-- `H = -sum p_i log p_i`, in nats. -/
def shannonH (p : I -> Real) : Real := Finset.sum Finset.univ (fun i => Real.negMulLog (p i))

/-- `H / log N`; Mathlib's `log 1 = 0` and `x / 0 = 0` give 0 when N = 1, the
project convention. -/
def shannonNorm (p : I -> Real) : Real := shannonH p / Real.log (Fintype.card I)

/-- Probability vector: nonnegative entries that sum to 1. -/
def IsProb (p : I -> Real) : Prop :=
  (forall i, 0 <= p i) /\ Finset.sum Finset.univ p = 1

/-- The Mathlib form of `shannonH` is the usual `-sum p log p`. -/
theorem shannonH_eq (p : I -> Real) :
    shannonH p = -Finset.sum Finset.univ (fun i => p i * Real.log (p i)) := by
  simp [shannonH, Real.negMulLog, Finset.sum_neg_distrib]

/-- `0 * log 0 = 0`, because Mathlib's `Real.log 0` is 0. -/
theorem zero_mul_log_zero : (0 : Real) * Real.log 0 = 0 := by simp

/-- Each probability is at most 1: it is one nonnegative term of a sum equal to 1. -/
theorem IsProb.le_one {p : I -> Real} (hp : IsProb p) (i : I) : p i <= 1 := by
  -- Replace 1 by the sum of all the probabilities.
  rw [<- hp.2]
  -- One term of a sum of nonnegative terms is at most the whole sum.
  exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)

/-- `H >= 0` for a probability vector: each term `-p log p` is nonnegative when `0 <= p <= 1`. -/
theorem shannonH_nonneg {p : I -> Real} (hp : IsProb p) : 0 <= shannonH p :=
  Finset.sum_nonneg (fun i _ => Real.negMulLog_nonneg (hp.1 i) (hp.le_one i))

/-- A certain outcome has entropy zero. -/
theorem shannonH_single [DecidableEq I] (j : I) :
    shannonH (Pi.single j (1 : Real)) = 0 := by
  -- A sum is 0 when every term is 0.
  apply Finset.sum_eq_zero
  intro i _
  -- Split into the index `j` that carries all the mass and the others.
  by_cases h : i = j
  next =>
    -- At `i = j` the term is `-1 * log 1 = 0`.
    subst h
    simp
  next =>
    -- Elsewhere `p i = 0`, and `0 * log 0 = 0`.
    simp [h]

/-- The uniform distribution has entropy `log N`. -/
theorem shannonH_uniform (hN : 0 < Fintype.card I) :
    shannonH (fun _ : I => 1 / (Fintype.card I : Real)) = Real.log (Fintype.card I) := by
  -- `N` is a positive natural number, so as a real number it is nonzero.
  have hN' : Ne (Fintype.card I : Real) 0 := by exact_mod_cast hN.ne'
  -- The sum has `N` equal terms, each `-(1/N) * log (1/N) = (1/N) * log N` (`Real.log_inv`).
  simp [shannonH, Real.negMulLog, Real.log_inv, Finset.sum_const, Finset.card_univ]
  -- `N * ((1/N) * log N) = log N`, since `N /= 0`.
  field_simp

/-- For every probability vector, `H <= log N`; the uniform vector attains the bound. -/
theorem shannonH_le_log {p : I -> Real} (hp : IsProb p) :
    shannonH p <= Real.log (Fintype.card I) := by
  -- `N` is positive: an empty index type cannot carry a probability vector whose entries sum to 1.
  have hN : (0 : Real) < Fintype.card I := by
    rcases Nat.eq_zero_or_pos (Fintype.card I) with h | h
    next =>
      exfalso
      -- If `N = 0` the index type is empty, and the sum over it is 0, not 1.
      have hE : IsEmpty I := Fintype.card_eq_zero_iff.mp h
      have h2 := hp.2
      simp at h2
    next =>
      exact_mod_cast h
  -- Jensen's inequality for the concave function `-x log x` with equal weights `1/N`: the average of
  -- the values `negMulLog (p i)` is at most the value at the average of the `p i`. The weights are
  -- nonnegative and sum to 1.
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ => Inv.inv (Fintype.card I : Real)) (p := p)
    (fun i _ => inv_nonneg.mpr hN.le)
    (by simp [Finset.sum_const, Finset.card_univ, hN.ne'])
    (fun i _ => hp.1 i)
  -- Scalar multiplication on the reals is multiplication.
  simp only [smul_eq_mul] at hJ
  -- Pull the constant `1/N` out of both sums; the average of the `p i` is `(1/N) * 1 = 1/N`, using `sum
  -- p = 1`.
  rw [<- Finset.mul_sum, <- Finset.mul_sum, hp.2, mul_one] at hJ
  -- The value at the average: `negMulLog (1/N) = (1/N) * log N`.
  have hn : Real.negMulLog (Inv.inv (Fintype.card I : Real))
      = Inv.inv (Fintype.card I : Real) * Real.log (Fintype.card I) := by
    simp [Real.negMulLog, Real.log_inv]
  rw [hn] at hJ
  -- Now `(1/N) * H <= (1/N) * log N` with `1/N > 0`; cancel the positive factor to get `H <= log N`.
  exact le_of_mul_le_mul_left hJ (inv_pos.mpr hN)

/-- For a probability vector on `N > 1` outcomes the normalized entropy lies in [0, 1]. -/
theorem shannonNorm_mem {p : I -> Real} (hp : IsProb p) (hN : 1 < Fintype.card I) :
    0 <= shannonNorm p /\ shannonNorm p <= 1 := by
  -- `N > 1`, so `log N > 0`.
  have hlog : 0 < Real.log (Fintype.card I) :=
    Real.log_pos (by exact_mod_cast hN)
  constructor
  next =>
    -- `H / log N >= 0`: a nonnegative number over a positive one.
    exact div_nonneg (shannonH_nonneg hp) hlog.le
  next =>
    -- For `log N > 0`, `H / log N <= 1` is the same as `H <= log N`.
    rw [shannonNorm, div_le_one hlog]
    exact shannonH_le_log hp

/-- At the uniform distribution the normalized entropy is 1 when `N > 1`: `H / log N = log N / log
N`. -/
theorem shannonNorm_uniform (hN : 1 < Fintype.card I) :
    shannonNorm (fun _ : I => 1 / (Fintype.card I : Real)) = 1 := by
  have hlog : 0 < Real.log (Fintype.card I) :=
    Real.log_pos (by exact_mod_cast hN)
  -- `H = log N` at the uniform distribution (`shannonH_uniform`), and `log N / log N = 1` for `log N /=
  -- 0`.
  rw [shannonNorm, shannonH_uniform (by omega), div_self hlog.ne']

/-- Project convention: a one-element signal has normalized entropy 0. -/
theorem shannonNorm_card_one (hN : Fintype.card I = 1) (p : I -> Real) :
    shannonNorm p = 0 := by
  simp [shannonNorm, hN]

/-! ## 13. STM_FERMI_DERIVATIVE (Zandvliet 2022, eq. B2)

The Fermi occupation `1 / (1 + exp (E / kT))` is the logistic function of `-E / kT`; the logistic function
has derivative `(1/4) sech^2 (x/2)` [WikiLogistic2026], which gives the kernel below by the chain
rule. The equation number in the heading is the registry's: we did not locate that paper in the
sources consulted, so it was not checked. -/

/-- Fermi-Dirac occupation `1 / (1 + exp(E / kT))`, E measured from the Fermi
level, `kT = k_B T`. -/
def fermi (kT E : Real) : Real := Inv.inv (1 + Real.exp (E / kT))

/-- `K(E) = sech(E / (2 kT))^2 / (4 kT)`. -/
def stmKernel (kT E : Real) : Real := (Inv.inv (Real.cosh (E / (2 * kT)))) ^ 2 / (4 * kT)

/-- STM_FERMI_DERIVATIVE: for `kT > 0` the thermal kernel is minus the energy derivative of the
Fermi occupation, `-d fermi / dE = stmKernel`. -/
theorem fermi_hasDerivAt {kT : Real} (hT : 0 < kT) (E : Real) :
    HasDerivAt (fermi kT) (-stmKernel kT E) E := by
  -- The denominator `1 + exp (E / kT)` has derivative `exp (E/kT) * (1/kT)`, by the chain rule.
  have hx : HasDerivAt (fun E => 1 + Real.exp (E / kT)) (Real.exp (E / kT) * (1 / kT)) E :=
    (((hasDerivAt_id' E).div_const kT).exp).const_add 1
  -- The denominator is positive.
  have hpos : 0 < 1 + Real.exp (E / kT) := by positivity
  -- Reciprocal rule: `(1/g)' = -g' / g^2`, valid since `g /= 0`.
  have h := hx.inv hpos.ne'
  -- Reduce to an equality of the two derivative values.
  convert h using 1
  unfold stmKernel
  -- Write `E / kT` as two copies of `x = E / (2 kT)`, so that `exp (E/kT) = exp x * exp x`.
  have hsplit : E / kT = E / (2 * kT) + E / (2 * kT) := by
    field_simp
    ring
  -- `exp x > 0`, needed to clear denominators.
  have he : 0 < Real.exp (E / (2 * kT)) := Real.exp_pos _
  -- Write `cosh x = (exp x + exp (-x)) / 2` and `exp (-x) = 1 / exp x`.
  rw [Real.cosh_eq, hsplit, Real.exp_add, Real.exp_neg]
  -- Clear the denominators; `ring` then checks the remaining polynomial identity in `exp x`, which says
  -- `1 / (4 cosh^2 x) = exp (2x) / (1 + exp (2x))^2`.
  field_simp
  ring

/-- The kernel is positive for `kT > 0`. -/
theorem stmKernel_pos {kT : Real} (hT : 0 < kT) (E : Real) : 0 < stmKernel kT E := by
  unfold stmKernel
  -- `cosh` is positive.
  have := Real.cosh_pos (E / (2 * kT))
  -- `1 / cosh^2` over `4 kT` is positive, a positive quotient of positive terms.
  positivity

/-- Even in E. -/
theorem stmKernel_neg (kT E : Real) : stmKernel kT (-E) = stmKernel kT E := by
  unfold stmKernel
  -- `cosh` is even: move the sign into the argument and drop it.
  rw [neg_div, Real.cosh_neg]

/-- The kernel equals `1 / (4 kT)` at the Fermi level `E = 0`, where `cosh 0 = 1`. -/
theorem stmKernel_zero (kT : Real) : stmKernel kT 0 = 1 / (4 * kT) := by
  simp [stmKernel]

/-! ## 14. AMPLITUDE_FOUR_POINT_ASSOCIAHEDRON (Arkani-Hamed, Bai, He, Yan 2017)

On the open segment `0 < s < C` of the line `s + t = C`, `ds/s - dt/t = d(log s - log(C - s))`.
[ArkaniHamed2017] (Introduction,
eq. (1.1) in the PDF) writes the four-particle form `ds/s - dt/t`, notes `ds + dt = 0` on the line
`s + t = c`, and reads off the coefficient `1/s + 1/t`. One-forms are not formalized here; the
theorems are about that coefficient as a function of `s`. -/

/-- The pullback coefficient with respect to ds is `1/s + 1/t`, t = C - s. -/
theorem fourPoint_pullback {C s : Real} (hs : 0 < s) (hsC : s < C) :
    HasDerivAt (fun x => Real.log x - Real.log (C - x)) (1 / s + 1 / (C - s)) s := by
  -- The derivative of `log` at `s > 0` is `1/s`.
  have h1 := Real.hasDerivAt_log hs.ne'
  -- `C - x` has derivative `-1`, so `log (C - x)` has derivative `-1 / (C - s)` (needs `C - s /= 0`,
  -- true since `s < C`).
  have h2 := ((hasDerivAt_id' s).const_sub C).log (by linarith : Ne (C - s) 0)
  -- The difference of the two logs has derivative `1/s - (-1/(C - s))`.
  convert h1.sub h2 using 1
  -- `1/s + 1/(C - s)` equals `1/s - (-1 / (C - s))`.
  ring

/-- The coefficient of `ds` in the canonical one-form is `C / (s t)` with `t = C - s`: `1/s + 1/(C - s)`
equals `C / (s (C - s))` by a common denominator (needs `s /= 0` and `C - s /= 0`). -/
theorem fourPoint_canonical {C s : Real} (hs : Ne s 0) (hsC : Ne (C - s) 0) :
    1 / s + 1 / (C - s) = C / (s * (C - s)) := by
  -- Clear denominators.
  field_simp
  -- The numerators agree: `(C - s) + s = C`.
  ring

/-- Positive on the interior 0 < s < C. -/
theorem fourPoint_pos {C s : Real} (hs : 0 < s) (hsC : s < C) :
    0 < 1 / s + 1 / (C - s) := by
  -- `C - s > 0` because `s < C`.
  have : 0 < C - s := by linarith
  -- A sum of positive reciprocals is positive.
  positivity

/-- The scalar coefficient `1/s + 1/t` is unchanged when the boundaries `s` and `t` are exchanged. -/
theorem fourPoint_symm (C s : Real) :
    1 / (C - s) + 1 / (C - (C - s)) = 1 / s + 1 / (C - s) := by
  -- `C - (C - s) = s`, so the two terms swap places; `ring` reorders the sum.
  rw [sub_sub_cancel]
  ring

/-- For `C > 0`, `s * (1/s + 1/(C - s))` tends to 1 as `s` tends to 0 from the right. By `fourPoint_symm`,
the same scalar coefficient times `t = C - s` tends to 1 as `t` tends to 0; in the coordinate `t` the
one-form itself has residue -1, because `ds = -dt`. -/
theorem fourPoint_residue {C : Real} (hC : 0 < C) :
    Tendsto (fun s => s * (1 / s + 1 / (C - s))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  -- The function `1 + s / (C - s)` is continuous at 0, because `C - 0 = C /= 0`.
  have hcont : ContinuousAt (fun s : Real => 1 + s / (C - s)) 0 := by
    apply ContinuousAt.add continuousAt_const
    exact continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by simp [hC.ne'])
  have h1 : Tendsto (fun s : Real => 1 + s / (C - s)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    -- Its value at 0 is 1.
    have h := hcont.tendsto
    simp only [zero_div, add_zero] at h
    -- Restrict from a full neighbourhood of 0 to the right-hand one.
    exact h.mono_left nhdsWithin_le_nhds
  -- For `s /= 0` the target function equals `1 + s / (C - s)`, so the two limits agree.
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : Ne s 0 := ne_of_gt hs
  -- `s * (1/s) = 1` for `s /= 0`, and `s * (1/(C - s)) = s / (C - s)`.
  rw [mul_add, mul_one_div_cancel hs0, mul_one_div]

/-! ## 15. BH_RADIATION_ENTROPY

The Bekenstein-Hawking entropy (registry BEKENSTEIN_HAWKING_ENTROPY, r_s form)
and the Hawking temperature (HAWKING_TEMPERATURE) enter as definitions; the
physics behind them is not formalized. For comparison, [WikiBHT2026] gives the entropy as
`k_B A / (4 l_P^2)` with horizon area `A` and Planck length `l_P`, and [WikiHawking2026] gives the
temperature `hbar c^3 / (8 pi G M k_B)`. -/

/-- `S_BH = k_B c^3 pi r_s^2 / (G hbar)`. -/
def bhEntropy (kB c G hbar M : Real) : Real :=
  kB * c ^ 3 * Real.pi * schwarzschildRadius G M c ^ 2 / (G * hbar)

/-- `T_H = hbar c^3 / (8 pi G M k_B)`. -/
def hawkingTemp (hbar c G M kB : Real) : Real :=
  hbar * c ^ 3 / (8 * Real.pi * G * M * kB)

/-- Expanding `r_s = 2 G M / c^2`: `S_BH = 4 pi k_B G M^2 / (hbar c)`, for `c`, `G`, `hbar` nonzero. -/
theorem bhEntropy_eq {kB c G hbar : Real} (hc : Ne c 0) (hG : Ne G 0)
    (hh : Ne hbar 0) (M : Real) :
    bhEntropy kB c G hbar M = 4 * Real.pi * kB * G * M ^ 2 / (hbar * c) := by
  -- Unfold the two definitions.
  unfold bhEntropy schwarzschildRadius
  -- Clear denominators (`c`, `G`, `hbar` nonzero); `ring` shows both sides equal the same monomial in
  -- `M`.
  field_simp
  ring

/-- First law `dS_BH/dM = c^2 / T_H` (energy `E = M c^2`), for `k_B`, `c`, `G`, `hbar`, `M` all
nonzero. -/
theorem bhEntropy_hasDerivAt {kB c G hbar M : Real} (hk : Ne kB 0) (hc : Ne c 0)
    (hG : Ne G 0) (hh : Ne hbar 0) (hM : Ne M 0) :
    HasDerivAt (bhEntropy kB c G hbar) (c ^ 2 / hawkingTemp hbar c G M kB) M := by
  -- By `bhEntropy_eq`, S_BH is a constant times `M * M`.
  have hfun : bhEntropy kB c G hbar
      = fun M => 4 * Real.pi * kB * G / (hbar * c) * (M * M) := by
    funext M
    rw [bhEntropy_eq hc hG hh]
    ring
  -- Replace the function, then differentiate `M * M` by the product rule to get `M + M`, keeping the
  -- constant prefactor by the constant-multiple rule.
  rw [hfun]
  have h := ((hasDerivAt_id' M).mul (hasDerivAt_id' M)).const_mul
    (4 * Real.pi * kB * G / (hbar * c))
  -- Reduce to an equality of derivative values.
  convert h using 1
  -- With `T_H = hbar c^3 / (8 pi G M k_B)`, the target `c^2 / T_H` is `8 pi k_B G M / (hbar c)`, which
  -- is `4 pi k_B G / (hbar c) * (M + M)`; `field_simp` and `ring` check this.
  unfold hawkingTemp
  have hpi : Ne Real.pi 0 := Real.pi_ne_zero
  field_simp
  ring

/-- `S_rad = (4/3) (S_BH(M0) - S_BH(M))`. -/
def radEntropy (S0 S : Real) : Real := 4 / 3 * (S0 - S)

/-- `S_closure = -(1/3) (S_BH(M0) - S_BH(M))`. -/
def closureEntropy (S0 S : Real) : Real := -(1 / 3) * (S0 - S)

/-- Bookkeeping: radiation plus closure equals the entropy the hole lost. -/
theorem radEntropy_add_closure (S0 S : Real) :
    radEntropy S0 S + closureEntropy S0 S = S0 - S := by
  -- `4/3 x + (-1/3) x = x`: linear arithmetic.
  unfold radEntropy closureEntropy
  ring

/-- S_BH is nondecreasing in the mass on `M >= 0` when kB >= 0 and c, G, hbar are positive: it is a
nonnegative multiple of `M^2`. -/
theorem bhEntropy_mono {kB c G hbar M M0 : Real} (hk : 0 <= kB) (hc : 0 < c)
    (hG : 0 < G) (hh : 0 < hbar) (hM : 0 <= M) (hMM : M <= M0) :
    bhEntropy kB c G hbar M <= bhEntropy kB c G hbar M0 := by
  -- Replace both sides by the closed form `4 pi k_B G M^2 / (hbar c)`.
  rw [bhEntropy_eq hc.ne' hG.ne' hh.ne', bhEntropy_eq hc.ne' hG.ne' hh.ne']
  -- `0 <= M <= M0` gives `M^2 <= M0^2`: `M0^2 - M^2 = (M0 - M)^2 + 2 M (M0 - M)` is nonnegative.
  have h2 : M ^ 2 <= M0 ^ 2 := by nlinarith
  -- The prefactor `4 pi k_B G` is nonnegative.
  have hK : 0 <= 4 * Real.pi * kB * G := by
    have := Real.pi_pos
    positivity
  -- Multiply the inequality by the nonnegative prefactor, then divide by `hbar c > 0`.
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK) (by positivity)

/-- If kB >= 0, c, G, hbar are positive and `0 <= M <= M0`, the radiation entropy is nonnegative and the
closure term nonpositive. -/
theorem radEntropy_nonneg {kB c G hbar M M0 : Real} (hk : 0 <= kB) (hc : 0 < c)
    (hG : 0 < G) (hh : 0 < hbar) (hM : 0 <= M) (hMM : M <= M0) :
    0 <= radEntropy (bhEntropy kB c G hbar M0) (bhEntropy kB c G hbar M) /\
      closureEntropy (bhEntropy kB c G hbar M0) (bhEntropy kB c G hbar M) <= 0 := by
  -- `S_BH (M) <= S_BH (M0)` by monotonicity.
  have := bhEntropy_mono hk hc hG hh hM hMM
  -- Both claims are linear in that inequality: `(4/3)(S0 - S) >= 0` and `-(1/3)(S0 - S) <= 0`;
  -- `linarith` closes them.
  unfold radEntropy closureEntropy
  constructor <;> linarith

/-- Blackbody emission model: radiation carries entropy `4 / (3 T_H)` times its energy, so
`dS_rad = (4/3) dE_rad / T` with `dE_rad = -c^2 dM` at `T = T_H`; by the first law this is
`dS_rad = -(4/3) dS_BH`. -/
theorem radEntropy_hasDerivAt {kB c G hbar M M0 : Real} (hk : Ne kB 0) (hc : Ne c 0)
    (hG : Ne G 0) (hh : Ne hbar 0) (hM : Ne M 0) :
    HasDerivAt (fun M => radEntropy (bhEntropy kB c G hbar M0) (bhEntropy kB c G hbar M))
      (4 / 3 * (-(c ^ 2) / hawkingTemp hbar c G M kB)) M := by
  -- By the first law `S_BH` has derivative `c^2 / T_H`; so `S0 - S_BH` has derivative its negative, and
  -- the constant `4/3` multiplies it.
  have h := ((bhEntropy_hasDerivAt hk hc hG hh hM).const_sub
    (bhEntropy kB c G hbar M0)).const_mul (4 / 3 : Real)
  -- Reduce to an equality of derivative values.
  convert h using 1
  -- `4/3 * (-(c^2) / T_H) = 4/3 * (-(c^2 / T_H))`.
  ring

/-! ## 16. BH_BLACKBODY_EVAPORATION

Blackbody power `P = 4 pi r_s^2 sigma T_H^4` and mass loss `dM/dt = -P / c^2`. With the registry's
formulas this is `dM/dt = -K / M^2` (`bhPower_div`), a separable equation ([WikiSepVar2026]), and we
check by differentiation that `M(t) = (M0^3 - 3 K t)^(1/3)` solves it where `M0^3 - 3 K t > 0`.
[WikiHawking2026] gives the
power `hbar c^6 / (15360 pi G^2 M^2)` (pure photon emission from the horizon) and the lifetime
`5120 pi G^2 M^3 / (hbar c^4)`, with no derivation to compare with. -/

/-- `sigma = pi^2 k_B^4 / (60 hbar^3 c^2)`. -/
def stefanBoltzmann (kB hbar c : Real) : Real :=
  Real.pi ^ 2 * kB ^ 4 / (60 * hbar ^ 3 * c ^ 2)

/-- Blackbody power `P = (4 pi r_s^2) sigma T_H^4`. -/
def bhPower (kB hbar c G M : Real) : Real :=
  4 * Real.pi * schwarzschildRadius G M c ^ 2 * stefanBoltzmann kB hbar c
    * hawkingTemp hbar c G M kB ^ 4

/-- `K = hbar c^4 / (15360 pi G^2)`. -/
def evapK (hbar c G : Real) : Real := hbar * c ^ 4 / (15360 * Real.pi * G ^ 2)

/-- The registry's rate `hbar c^4 / (15360 pi G^2 M^2)` is `K / M^2`. -/
theorem evapK_div (hbar c G M : Real) :
    evapK hbar c G / M ^ 2 = hbar * c ^ 4 / (15360 * Real.pi * G ^ 2 * M ^ 2) := by
  unfold evapK
  -- `a / b / c = a / (b * c)`.
  rw [div_div]

/-- For nonzero `kB`, `hbar`, `c`, `G` and `M`, `P / c^2 = K / M^2`. -/
theorem bhPower_div {kB hbar c G M : Real} (hk : Ne kB 0) (hh : Ne hbar 0)
    (hc : Ne c 0) (hG : Ne G 0) (hM : Ne M 0) :
    bhPower kB hbar c G M / c ^ 2 = evapK hbar c G / M ^ 2 := by
  -- Unfold `P = 4 pi r_s^2 sigma T_H^4` with `sigma`, `T_H`, `r_s` and `K` written out.
  unfold bhPower stefanBoltzmann hawkingTemp schwarzschildRadius evapK
  have hpi : Ne Real.pi 0 := Real.pi_ne_zero
  -- Clear all denominators (`k_B`, `hbar`, `c`, `G`, `M` and `pi` nonzero); `ring` then checks that
  -- both sides are the same monomial, the powers of `k_B` cancelling.
  field_simp
  ring

/-- Mass history `M(t) = (M0^3 - 3 K t)^(1/3)`. -/
def evapMass (K M0 t : Real) : Real := (M0 ^ 3 - 3 * K * t) ^ ((1 : Real) / 3)

/-- `t_evap = 5120 pi G^2 M0^3 / (hbar c^4)`. -/
def evapTime (hbar c G M0 : Real) : Real :=
  5120 * Real.pi * G ^ 2 * M0 ^ 3 / (hbar * c ^ 4)

/-- For `M0^3 - 3 K t > 0` the mass history has derivative `-K / M(t)^2`: it solves `M' = -K / M^2`. -/
theorem evapMass_hasDerivAt {K M0 t : Real} (hw : 0 < M0 ^ 3 - 3 * K * t) :
    HasDerivAt (evapMass K M0) (-K / evapMass K M0 t ^ 2) t := by
  -- The term `M0^3` is constant in `t`, and `-3 K t` has derivative `-(3 K)`.
  have hlin : HasDerivAt (fun t => M0 ^ 3 - 3 * K * t) (-(3 * K)) t := by
    have := ((hasDerivAt_id' t).const_mul (3 * K)).const_sub (M0 ^ 3)
    convert this using 1
    ring
  -- Power rule for the positive base `w = M0^3 - 3 K t` and exponent `1/3`: `(w^(1/3))' = (1/3) w^(1/3
  -- - 1) w'`.
  have h := hlin.rpow_const (p := (1 : Real) / 3) (Or.inl hw.ne')
  convert h using 1
  -- `(w^(1/3))^2 * w^(1/3 - 1) = 1`: the exponents add to `2/3 + (1/3 - 1) = 0`.
  have key : ((M0 ^ 3 - 3 * K * t) ^ ((1 : Real) / 3)) ^ 2
      * (M0 ^ 3 - 3 * K * t) ^ ((1 : Real) / 3 - 1) = 1 := by
    rw [sq, <- Real.rpow_add hw, <- Real.rpow_add hw]
    norm_num
  -- `M(t)^2` is nonzero: a positive base to a real power, squared.
  have hne : Ne (((M0 ^ 3 - 3 * K * t) ^ ((1 : Real) / 3)) ^ 2) 0 := by positivity
  -- Clear the denominator `M(t)^2`. The goal becomes `-K = -K * A` with `A = M(t)^2 * w^(1/3 - 1)`; its
  -- left side minus its right side is `K * (A - 1)`, which `key` makes 0, so `linear_combination K * key`
  -- closes the goal.
  unfold evapMass
  rw [div_eq_iff hne]
  linear_combination K * key

/-- At `t = 0` the mass is `M0` (for `M0 >= 0`). -/
theorem evapMass_zero {K M0 : Real} (hM0 : 0 <= M0) : evapMass K M0 0 = M0 := by
  unfold evapMass
  -- At `t = 0` the mass is `(M0^3)^(1/3)`.
  rw [mul_zero, sub_zero, show (1 : Real) / 3 = Inv.inv ((3 : Nat) : Real) by norm_num]
  -- The cube root undoes the cube for a nonnegative base.
  exact Real.pow_rpow_inv_natCast hM0 (by norm_num)

/-- At `t_evap` the radicand `M0^3 - 3 K t` vanishes, so the mass history is 0 there (hbar, c, G nonzero). -/
theorem evapMass_evapTime {hbar c G M0 : Real} (hh : Ne hbar 0) (hc : Ne c 0)
    (hG : Ne G 0) : evapMass (evapK hbar c G) M0 (evapTime hbar c G M0) = 0 := by
  unfold evapMass
  -- At `t_evap` we have `3 K t = M0^3`: substitute `K` and `t_evap` and the product simplifies.
  have h0 : M0 ^ 3 - 3 * evapK hbar c G * evapTime hbar c G M0 = 0 := by
    unfold evapK evapTime
    have hpi : Ne Real.pi 0 := Real.pi_ne_zero
    -- Clear denominators (`hbar`, `c`, `G`, `pi` nonzero); `ring` finishes.
    field_simp
    ring
  -- `0 ^ (1/3) = 0`, since the exponent is nonzero.
  rw [h0, Real.zero_rpow (by norm_num)]

/-- BH_BLACKBODY_EVAPORATION: for nonzero `kB`, `hbar`, `c`, `G`, and while `M0^3 - 3 K t > 0` (for `K > 0`,
that is `t < t_evap`), the mass history solves
`dM/dt = -P/c^2 = -hbar c^4 / (15360 pi G^2 M^2)`. -/
theorem evapMass_solves {kB hbar c G M0 t : Real} (hk : Ne kB 0) (hh : Ne hbar 0)
    (hc : Ne c 0) (hG : Ne G 0) (hw : 0 < M0 ^ 3 - 3 * evapK hbar c G * t) :
    HasDerivAt (evapMass (evapK hbar c G) M0)
      (-(bhPower kB hbar c G (evapMass (evapK hbar c G) M0 t) / c ^ 2)) t := by
  -- `M(t) /= 0`: a positive number to a real power is positive.
  have hM : Ne (evapMass (evapK hbar c G) M0 t) 0 := (Real.rpow_pos_of_pos hw _).ne'
  -- Replace `P / c^2` by `K / M^2` (`bhPower_div`) and move the sign: `-(a / b) = -a / b`.
  rw [bhPower_div hk hh hc hG hM, <- neg_div]
  -- That is the ODE statement just proved.
  exact evapMass_hasDerivAt hw

/-! ## 17. COSMOLOGY_REGULATED_VACUUM

For `E_c > 0`, substituting `t = E / E_c` turns the integral, before the factor `1 / (4 pi^2)`, into
`E_c^4 * Gamma 4` with `Gamma 4 = 3! = 6`; the
integral definition and `Gamma n = (n - 1)!` are in [WikiGamma2026] (Sect. 2.1). Mathlib supplies the
Gamma integral as `Real.integral_rpow_mul_exp_neg_mul_Ioi`. -/

/-- Phase-space prefactor `(1/2) 4 pi / (2 pi)^3 = 1 / (4 pi^2)`. -/
theorem vacuum_prefactor :
    (1 / 2 : Real) * (4 * Real.pi) / (2 * Real.pi) ^ 3 = 1 / (4 * Real.pi ^ 2) := by
  have hpi : Ne Real.pi 0 := Real.pi_ne_zero
  -- Clear denominators (`pi` nonzero); `ring` checks `(1/2) * 4 pi / (8 pi^3) = 1 / (4 pi^2)`.
  field_simp
  ring

/-- COSMOLOGY_REGULATED_VACUUM: for `E_c > 0`,
`int_0^inf E^3 exp(-E/E_c) / (4 pi^2) dE = 3 E_c^4 / (2 pi^2)`. -/
theorem regulated_vacuum {Ec : Real} (hE : 0 < Ec) :
    integral (volume.restrict (Ioi 0))
        (fun E : Real => E ^ 3 * Real.exp (-E / Ec) / (4 * Real.pi ^ 2))
      = 3 * Ec ^ 4 / (2 * Real.pi ^ 2) := by
  -- Mathlib's Gamma integral: for `a > 0`, `r > 0` the integral of `t^(a - 1) exp (-(r t))` over `(0, inf)`
  -- is `(1/r)^a * Gamma a`; here `a = 4` and `r = 1 / E_c > 0`.
  have hG := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 4) (r := 1 / Ec)
    (by norm_num) (by positivity)
  -- Rewrite our integrand `E^3 exp (-E / E_c)` in the shape `t^(4 - 1) exp (-(1/E_c * t))` of the Gamma
  -- integral.
  have hcongr : integral (volume.restrict (Ioi 0))
        (fun E : Real => E ^ 3 * Real.exp (-E / Ec))
      = integral (volume.restrict (Ioi 0))
        (fun t : Real => t ^ ((4 : Real) - 1) * Real.exp (-(1 / Ec * t))) := by
    -- The two integrands agree pointwise on `(0, inf)`.
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    -- `4 - 1 = 3` as a natural-number power.
    rw [show (4 : Real) - 1 = ((3 : Nat) : Real) by norm_num, Real.rpow_natCast]
    congr 2
    -- The exponents `-E / E_c` and `-(1/E_c * E)` agree.
    ring
  -- `Gamma 4 = 3! = 6` (`Real.Gamma_nat_eq_factorial`).
  have hGamma : Real.Gamma 4 = 6 := by
    rw [show (4 : Real) = ((3 : Nat) : Real) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  -- `(1 / (1 / E_c))^4 = E_c^4`.
  have hp : (1 / (1 / Ec)) ^ (4 : Real) = Ec ^ 4 := by
    rw [one_div_one_div, show (4 : Real) = ((4 : Nat) : Real) by norm_num, Real.rpow_natCast]
  -- Pull the constant `1 / (4 pi^2)` out of the integral, then apply the Gamma integral and the two
  -- helper values.
  rw [integral_div, hcongr, hG, hp, hGamma]
  have hpi : Ne Real.pi 0 := Real.pi_ne_zero
  -- The left side is `E_c^4 * 6 / (4 pi^2)`, equal to `3 E_c^4 / (2 pi^2)`; `field_simp` and `ring`
  -- check this (`pi` nonzero).
  field_simp
  ring

/-! ## 18. QUANTUM_PROJECTIVE_ANGLE (Braunstein-Caves 1994)

The angle `arccos (|<psi|phi>| / (|psi| |phi|))` between two rays is the Fubini-Study distance on
projective space [WikiFS2026] (section "In bra-ket coordinate notation"), with values in [0, pi/2].
[Braunstein1994] (abstract only) introduces a statistical distance between quantum states; we did
not read its body and do not say that it contains this formula. -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Complex E]

/-- `d(psi, phi) = arccos(|<psi|phi>| / (|psi| |phi|))` on a complex inner product space. For a zero
vector Mathlib's `x / 0 = 0` gives the angle pi/2. -/
def projAngle (psi phi : E) : Real :=
  Real.arccos (norm (inner Complex psi phi) / (norm psi * norm phi))

/-- Ray invariance: nonzero complex rescaling of either vector (in particular a global phase) leaves
the angle unchanged. -/
theorem projAngle_smul {c d : Complex} (hc : Ne c 0) (hd : Ne d 0) (psi phi : E) :
    projAngle (HSMul.hSMul c psi) (HSMul.hSMul d phi) = projAngle psi phi := by
  unfold projAngle
  -- The product of the moduli `|c| |d|` is nonzero for nonzero scalars.
  have hcd : Ne (norm c * norm d) 0 :=
    mul_ne_zero (norm_ne_zero_iff.mpr hc) (norm_ne_zero_iff.mpr hd)
  -- The inner product is conjugate-linear in the first slot and linear in the second, so scaling
  -- multiplies its modulus by `|c| |d|` (a number and its conjugate have the same modulus).
  have key : norm (inner Complex (HSMul.hSMul c psi) (HSMul.hSMul d phi))
      = (norm c * norm d) * norm (inner Complex psi phi) := by
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj]
    ring
  -- Norms scale by the moduli of the scalars (`norm_smul`).
  have key2 : norm (HSMul.hSMul c psi) * norm (HSMul.hSMul d phi)
      = (norm c * norm d) * (norm psi * norm phi) := by
    rw [norm_smul, norm_smul]
    ring
  -- Cancel the common nonzero factor `|c| |d|` from numerator and denominator.
  rw [key, key2, mul_div_mul_left _ _ hcd]

/-- The angle is symmetric: `|<psi|phi>| = |<phi|psi>|`, and the product of the norms commutes. -/
theorem projAngle_comm (psi phi : E) : projAngle psi phi = projAngle phi psi := by
  unfold projAngle
  -- The modulus of the inner product is symmetric, and the product of norms commutes.
  rw [norm_inner_symm, mul_comm (norm psi)]

/-- A nonzero vector makes angle 0 with itself: the overlap is `|psi|^2`, so the ratio is 1 and
`arccos 1 = 0`. -/
theorem projAngle_self {psi : E} (h : Ne psi 0) : projAngle psi psi = 0 := by
  unfold projAngle
  -- A nonzero vector has nonzero norm.
  have hn : Ne (norm psi) 0 := norm_ne_zero_iff.mpr h
  -- `<psi|psi> = |psi|^2`, so its modulus is `|psi| * |psi|`.
  have hi : norm (inner Complex psi psi) = norm psi * norm psi := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [sq]
  -- The ratio is 1, and `arccos 1 = 0`.
  rw [hi, div_self (mul_ne_zero hn hn), Real.arccos_one]

/-- The angle is nonnegative, since `arccos` is. -/
theorem projAngle_nonneg (psi phi : E) : 0 <= projAngle psi phi :=
  Real.arccos_nonneg _

/-- The angle never exceeds pi/2: `arccos` of a nonnegative number is at most pi/2, and the argument
is a modulus over a product of norms, hence nonnegative. (Cauchy-Schwarz would show the argument is
at most 1; that is neither used nor proved here.) -/
theorem projAngle_le_pi_div_two (psi phi : E) : projAngle psi phi <= Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr
    (div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

/-- Orthogonal vectors have angle pi/2: the numerator is 0 and `arccos 0 = pi/2`. -/
theorem projAngle_of_inner_eq_zero {psi phi : E} (h : inner Complex psi phi = 0) :
    projAngle psi phi = Real.pi / 2 := by
  simp [projAngle, h, Real.arccos_zero]

/-! ## 20. QUANTUM_SPECTRAL_FUNCTION (Tokmakoff 2007, after eq. 1.15)

For an orthonormal eigenbasis, a function of an operator is defined by the spectral sum below.
[Tokmakoff2014] (Sect. 1.4 of the edition we opened) states that an eigenstate of an operator is an
eigenstate of any function of it. The year and equation number in the heading are the registry's;
the equation labels of the edition we opened differ, so they were not matched. -/

variable {J : Type*} [Fintype J]

/-- `f(H) v = sum_n f(E_n) <n|v> |n>` for an orthonormal eigenbasis b with
real energies e. -/
def specFun (b : OrthonormalBasis J Complex E) (e : J -> Real) (f : Real -> Complex)
    (v : E) : E :=
  Finset.sum Finset.univ (fun i => HSMul.hSMul (f (e i) * inner Complex (b i) v) (b i))

/-- Pairing the basis vector `b i` with a combination `sum c_k b_k` returns the coefficient `c i`,
by orthonormality. -/
theorem inner_basis_sum (b : OrthonormalBasis J Complex E) (c : J -> Complex) (i : J) :
    inner Complex (b i) (Finset.sum Finset.univ (fun k => HSMul.hSMul (c k) (b k)))
      = c i := by
  classical
  -- Orthonormality says `<b i|b k>` is 1 if `i = k` and 0 otherwise, so only the `k = i` term of the
  -- sum survives.
  simp [orthonormal_iff_ite.mp b.orthonormal]

/-- QUANTUM_SPECTRAL_FUNCTION: `f(H)|n> = f(E_n)|n>`. The function sends `b j` to `f (e j)` times `b j`;
taking `f x = (x : Complex)` gives the operator that sends `b j` to `e j` times `b j`, that is
`H|n> = E_n|n>`. -/
theorem specFun_basis (b : OrthonormalBasis J Complex E) (e : J -> Real)
    (f : Real -> Complex) (j : J) :
    specFun b e f (b j) = HSMul.hSMul (f (e j)) (b j) := by
  classical
  unfold specFun
  -- Apply the definition to `b j`: the coefficient of `b i` is `f (e i) * <b i|b j>`, which is `f (e j)` for
  -- `i = j` and 0 otherwise (orthonormality), leaving `f (e j) * b j`.
  simp [orthonormal_iff_ite.mp b.orthonormal]

/-- The constant function 1 gives the identity operator. -/
theorem specFun_one (b : OrthonormalBasis J Complex E) (e : J -> Real) (v : E) :
    specFun b e (fun _ => 1) v = v := by
  -- Every coefficient is `1 * <b i|v>`, and `sum <b i|v> b i = v` is the expansion of `v` in an
  -- orthonormal basis (`b.sum_repr'`).
  simp [specFun, b.sum_repr']

/-- Applying the spectral function for `g` and then the one for `f` gives the spectral function of the
pointwise product: `(f g)(H) = f(H) g(H)`. -/
theorem specFun_mul (b : OrthonormalBasis J Complex E) (e : J -> Real)
    (f g : Real -> Complex) (v : E) :
    specFun b e f (specFun b e g v) = specFun b e (fun x => f x * g x) v := by
  -- Both sides are sums over the basis; compare them term by term.
  unfold specFun
  refine Finset.sum_congr rfl (fun i _ => ?_)
  -- The coefficient of `b i` in `specFun b e g v` is `g (e i) * <b i|v>` (by `inner_basis_sum`), so the
  -- The coefficient of `b i` on the left is `f (e i) * (g (e i) * <b i|v>)`, which is
  -- `(f g) (e i) * <b i|v>` after regrouping.
  simp only [inner_basis_sum, mul_assoc]

end Hilbert

/-! ## 19. QUANTUM_STATIONARY_STATE (Tokmakoff 2007, eqs. 1.8-1.9)

An eigenvector of a time-independent Hamiltonian evolves by the phase `exp (-i E_n t / hbar)`:
[Tokmakoff2014] (Sect. 1.4 of the edition we opened) has `exp (-i H t / hbar) |n> =
exp (-i E_n t / hbar) |n>`. The equation numbers in the heading are the registry's and were not
matched to that edition. Here we check, for nonzero `hbar`, that this path solves the Schroedinger
equation; the norm identity holds for every `hbar`. -/

section Stationary

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace Complex H]

/-- The phase `exp(-i E_n t / hbar)`, written with a real angle. -/
def stationaryPhase (En hbar t : Real) : Complex :=
  Complex.exp (((-(En * t / hbar) : Real) : Complex) * Complex.I)

/-- The real-angle phase equals the registry form `exp (-(i E_n t / hbar))`: both are `exp` of the
same complex number. -/
theorem stationaryPhase_eq (En hbar t : Real) :
    stationaryPhase En hbar t = Complex.exp (-(Complex.I * En * t / hbar)) := by
  unfold stationaryPhase
  -- Same exponential, so compare the exponents.
  congr 1
  -- Push the real-to-complex cast through the quotient.
  push_cast
  -- `-(E t / hbar) * i = -(i E t / hbar)`.
  ring

/-- `psi_n(t) = exp(-i E_n t / hbar) psi_n(0)`. -/
def stationaryState (psi0 : H) (En hbar t : Real) : H :=
  HSMul.hSMul (stationaryPhase En hbar t) psi0

/-- At `t = 0` the phase is `exp 0 = 1`, so the state is `psi0`. -/
theorem stationaryState_zero (psi0 : H) (En hbar : Real) :
    stationaryState psi0 En hbar 0 = psi0 := by
  simp [stationaryState, stationaryPhase]

/-- The phase has derivative `phase * (-(E_n / hbar) * i)` in `t`: the chain rule for `exp` of the
linear function `-(E_n t / hbar) * i`. -/
theorem stationaryPhase_hasDerivAt (En hbar t : Real) :
    HasDerivAt (stationaryPhase En hbar)
      (stationaryPhase En hbar t * (((-(En / hbar)) : Real) * Complex.I)) t := by
  -- The real angle `-(E_n t / hbar)` has derivative `-(E_n / hbar)`.
  have hg : HasDerivAt (fun t : Real => -(En * t / hbar)) (-(En / hbar)) t := by
    have := (((hasDerivAt_id' t).const_mul En).div_const hbar).neg
    convert this using 1
    ring
  -- Multiply by `i` and apply `exp`: the derivative of `exp (g t * i)` is `exp (g t * i) * (g' * i)`.
  exact (hg.ofReal_comp.mul_const Complex.I).cexp

/-- QUANTUM_STATIONARY_STATE: if `Ham` is a continuous linear operator, `hbar /= 0` and `Ham psi0 =
E_n psi0` with `E_n` real, then `psi (t) = exp (-i E_n t / hbar) psi0` has a derivative `psi'` with
`i hbar psi' = Ham psi (t)`. -/
theorem stationaryState_schrodinger (Ham : ContinuousLinearMap (RingHom.id Complex) H H)
    {psi0 : H} {En hbar : Real} (hh : Ne hbar 0)
    (heig : Ham psi0 = HSMul.hSMul (En : Complex) psi0) (t : Real) :
    exists psi' : H, HasDerivAt (fun t => stationaryState psi0 En hbar t) psi' t /\
      HSMul.hSMul (Complex.I * hbar) psi' = Ham (stationaryState psi0 En hbar t) := by
  -- Exhibit the derivative: the phase's derivative times the constant vector `psi0`
  -- (`HasDerivAt.smul_const`); what remains is the Schroedinger equation.
  refine Exists.intro _
    (And.intro ((stationaryPhase_hasDerivAt En hbar t).smul_const psi0) ?_)
  -- `Ham` is linear, so `Ham (phase * psi0) = phase * Ham psi0 = phase * (E_n psi0)`; regroup the
  -- scalars on both sides.
  rw [stationaryState, map_smul, heig, smul_smul, smul_smul]
  -- The vector `psi0` is common to both sides; compare the scalar coefficients.
  congr 1
  have hh' : Ne (hbar : Complex) 0 := by exact_mod_cast hh
  -- `hbar * (-(E_n / hbar)) = -E_n`, for `hbar /= 0`.
  have hc : (hbar : Complex) * (-((En : Complex) / hbar)) = -En := by
    field_simp
  push_cast
  -- The coefficient identity `(i hbar) * (phase * (-(E_n/hbar) * i)) = phase * E_n` follows from `hbar
  -- * (-(E_n/hbar)) = -E_n` and `i^2 = -1`; `linear_combination` checks it with those two equations.
  linear_combination (stationaryPhase En hbar t * Complex.I ^ 2) * hc
    - (stationaryPhase En hbar t * En) * Complex.I_sq

/-- The norm is retained: `|psi_n(t)| = |psi_n(0)|`, since the phase has modulus 1. -/
theorem norm_stationaryState (psi0 : H) (En hbar t : Real) :
    norm (stationaryState psi0 En hbar t) = norm psi0 := by
  -- The norm of a scalar multiple is `|phase| * |psi0|`, and `exp (real angle * i)` has modulus 1.
  rw [stationaryState, norm_smul, stationaryPhase, Complex.norm_exp_ofReal_mul_I, one_mul]

end Stationary

/-! ## 21. BH_STATE_ENTROPY (Almheiri et al. 2021, eq. 4.1)

[Almheiri2021] (Sect. 4, eq. (4.1)) defines the fine-grained entropy `S_vN = -Tr[rho log rho]`;
[WikiVN2026] gives its eigenvalue form `-sum p log p` and the bounds `0 <= S <= ln N` for dimension N.
Here the logarithm is applied to each eigenvalue in an orthonormal eigenbasis (zero is assigned at a zero
eigenvalue), and the trace is computed with the spectral theorem. -/

section Matrices

open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Von Neumann entropy from the eigenvalues, `-sum p log p` with `0 log 0 = 0`; for a density matrix
(positive semidefinite, trace one) this is its von Neumann entropy. -/
def vonNeumann {rho : Matrix n n Complex} (h : rho.IsHermitian) : Real :=
  shannonH h.eigenvalues

/-- Eigenvalue function `U diag(log p) U*` used in the entropy trace, with Mathlib's `Real.log` on the real
eigenvalues (`log 0 = 0` there). For positive definite matrices it is the usual matrix logarithm. -/
def matLog {rho : Matrix n n Complex} (h : rho.IsHermitian) : Matrix n n Complex :=
  (h.eigenvectorUnitary : Matrix n n Complex)
    * Matrix.diagonal (fun i => ((Real.log (h.eigenvalues i) : Real) : Complex))
    * star (h.eigenvectorUnitary : Matrix n n Complex)

/-- BH_STATE_ENTROPY: with `matLog` as above, `-Tr(rho log rho) = -sum p log p` (eigenvalues). -/
theorem neg_trace_mul_matLog {rho : Matrix n n Complex} (h : rho.IsHermitian) :
    -(rho * matLog h).trace = ((vonNeumann h : Real) : Complex) := by
  -- `U` is the unitary of eigenvectors of `rho`, from the spectral theorem for the Hermitian matrix
  -- `rho`.
  set U : Matrix n n Complex := (h.eigenvectorUnitary : Matrix n n Complex) with hUdef
  -- Unitarity: `U* U = 1`.
  have hU : star U * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  -- Spectral theorem: `rho = U diag (eigenvalues) U*`.
  have hrho : rho = U * Matrix.diagonal (fun i => ((h.eigenvalues i : Real) : Complex))
      * star U := by
    conv_lhs => rw [h.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, hUdef, Function.comp_def]
  -- Substitute this form of `rho` in `rho * matLog`.
  have e1 : rho * matLog h
      = U * Matrix.diagonal (fun i => ((h.eigenvalues i : Real) : Complex)) * star U
        * (U * Matrix.diagonal (fun i => ((Real.log (h.eigenvalues i) : Real) : Complex))
          * star U) :=
    congrArg (fun M => M * matLog h) hrho
  -- Multiply out: the inner `U* U` cancels and the diagonal matrices multiply entrywise, giving `U diag
  -- (p log p) U*`.
  have e2 : U * Matrix.diagonal (fun i => ((h.eigenvalues i : Real) : Complex)) * star U
        * (U * Matrix.diagonal (fun i => ((Real.log (h.eigenvalues i) : Real) : Complex))
          * star U)
      = U * Matrix.diagonal
          (fun i => ((h.eigenvalues i * Real.log (h.eigenvalues i) : Real) : Complex))
        * star U := by
    -- Regroup the product so that `U* U` sits between the two diagonal matrices.
    calc _ = U * (Matrix.diagonal (fun i => ((h.eigenvalues i : Real) : Complex))
            * (star U * U)
            * Matrix.diagonal (fun i => ((Real.log (h.eigenvalues i) : Real) : Complex)))
            * star U := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          -- Cancel `U* U = 1`, multiply the diagonals entrywise, and check each entry `p * log p` (as a
          -- complex number).
          rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 3
          funext i
          push_cast
          ring
  -- The trace of `U D U*` is the trace of `D` (cyclic property of the trace, with `U* U = 1`), and the
  -- trace of a diagonal matrix is the sum of its entries.
  rw [e1, e2, Matrix.trace_mul_comm, <- Matrix.mul_assoc, hU, Matrix.one_mul,
    Matrix.trace_diagonal]
  -- The negated sum of `p log p` is `shannonH p`, because `negMulLog p = -p log p`.
  simp [vonNeumann, shannonH, Real.negMulLog, Finset.sum_neg_distrib]

/-- A density matrix (positive semidefinite, trace one) has a probability vector
of eigenvalues. -/
theorem density_isProb {rho : Matrix n n Complex} (hpsd : rho.PosSemidef)
    (htr : rho.trace = 1) : IsProb hpsd.isHermitian.eigenvalues := by
  -- The eigenvalues of a positive semidefinite matrix are nonnegative.
  refine And.intro (fun i => hpsd.eigenvalues_nonneg i) ?_
  -- For a Hermitian matrix the trace is the sum of the eigenvalues; the trace of a density matrix is 1.
  have h := hpsd.isHermitian.trace_eq_sum_eigenvalues
  rw [htr] at h
  -- Move the equation from the complex numbers to the reals: the real sum of the eigenvalues, cast to
  -- `C`, equals 1, so the real sum is 1.
  have h2 : ((Finset.sum Finset.univ hpsd.isHermitian.eigenvalues : Real) : Complex) = 1 := by
    push_cast
    exact h.symm
  exact_mod_cast h2

/-- `0 <= S_vN <= log N` for density matrices. -/
theorem vonNeumann_bounds {rho : Matrix n n Complex} (hpsd : rho.PosSemidef)
    (htr : rho.trace = 1) :
    0 <= vonNeumann hpsd.isHermitian /\
      vonNeumann hpsd.isHermitian <= Real.log (Fintype.card n) :=
  And.intro (shannonH_nonneg (density_isProb hpsd htr))
    (shannonH_le_log (density_isProb hpsd htr))

/-! ## 22. MULTIMETRIC_DIFFUSION_COORDINATES (Coifman-Lafon 2006, Prop. 1)

[Coifman2006] (Sect. 2) builds a Markov chain `P = D^-1 W` from a symmetric kernel `W`, notes that
its stationary distribution is `d / sum d` and that it is reversible; Proposition 1 says the
diffusion map (coordinates `lam_l^t psi_l`) embeds the data so that Euclidean distance equals
diffusion distance up to a stated relative accuracy, and Appendix A (eq. A.1) gives the full
spectral expansion behind it, with the weight `1/pi`. Here we prove the matrix identity for all N
modes from an assumed pi-orthonormal right eigenbasis. The stationarity proof uses the symmetry of
`W`; Coifman and Lafon obtain an orthonormal basis by symmetrizing the kernel, while here that weighted
basis is assumed. Truncation is not covered. Route: variant. -/

omit [DecidableEq n] in
/-- Stationarity of `pi_u = d_u / sum d` for `P = D^-1 W` with W symmetric and positive row sums `d`
(if W is also nonnegative, P is a Markov transition matrix). -/
theorem diffusion_stationary (W : Matrix n n Real) (hW : W.transpose = W) (d : n -> Real)
    (hd : forall u, d u = Finset.sum Finset.univ (fun v => W u v))
    (hpos : forall u, 0 < d u) (v : n) :
    Finset.sum Finset.univ
        (fun u => d u / Finset.sum Finset.univ d * (W u v / d u))
      = d v / Finset.sum Finset.univ d := by
  -- Each term simplifies: `(d u / S) * (W u v / d u) = W u v / S = W v u / S`, using `d u /= 0` and the
  -- symmetry of `W`; here `S` is the sum of all degrees.
  have h1 : forall u, d u / Finset.sum Finset.univ d * (W u v / d u)
      = W v u / Finset.sum Finset.univ d := by
    intro u
    have hu := (hpos u).ne'
    -- `S` is positive: it is at least the single positive term `d u`.
    have hS : 0 < Finset.sum Finset.univ d :=
      lt_of_lt_of_le (hpos u)
        (Finset.single_le_sum (fun i _ => (hpos i).le) (Finset.mem_univ u))
    -- Symmetry of `W`: `W u v = W v u`.
    have hsym : W u v = W v u := congrFun (congrFun hW v) u
    rw [hsym]
    -- Cancel `d u`, which is nonzero.
    field_simp
  -- Sum the terms over `u`: the sum of `W v u` over `u` is the degree `d v` (by `hd`), giving `d v /
  -- S`.
  simp only [h1, <- Finset.sum_div, <- hd]

/-- `P^t = Psi diag(lam^t) Psi^T diag(pi)` for a pi-orthonormal right eigenbasis (the columns of
`Psi`): `P Psi = Psi diag(lam)` and `Psi^T diag(pi) Psi = 1`. No symmetry of `P` is assumed. -/
theorem diffusion_power_eq (P Psi : Matrix n n Real) (lam piw : n -> Real)
    (heig : P * Psi = Psi * Matrix.diagonal lam)
    (horth : Psi.transpose * Matrix.diagonal piw * Psi = 1) (t : Nat) :
    P ^ t = Psi * Matrix.diagonal (fun j => lam j ^ t) * Psi.transpose
      * Matrix.diagonal piw := by
  -- A left inverse of a square matrix is a right inverse, so `Psi^T diag(pi) Psi = 1` gives `Psi (Psi^T
  -- diag(pi)) = 1` (`mul_eq_one_comm`).
  have hright : Psi * (Psi.transpose * Matrix.diagonal piw) = 1 :=
    mul_eq_one_comm.mp horth
  -- Claim: `P^t Psi = Psi diag(lam^t)`, by induction on `t`: at `t = 0` both sides are `Psi`; the step
  -- uses `P Psi = Psi diag(lam)`.
  have hpow : P ^ t * Psi = Psi * Matrix.diagonal (fun j => lam j ^ t) := by
    induction t with
    -- `t = 0`: `P^0 = 1` and `lam^0 = 1`, so both sides are `Psi`.
    | zero => simp
    | succ k ih =>
      -- Step: `P^(k+1) Psi = P^k (P Psi) = P^k (Psi diag(lam)) = (Psi diag(lam^k)) diag(lam)`, and
      -- diagonal matrices multiply entrywise.
      rw [pow_succ, Matrix.mul_assoc, heig, <- Matrix.mul_assoc, ih, Matrix.mul_assoc,
        Matrix.diagonal_mul_diagonal]
      congr 2
  -- Insert `1 = Psi (Psi^T diag(pi))` on the right of `P^t`, then use `P^t Psi = Psi diag(lam^t)` to
  -- reach the claimed product.
  calc P ^ t = P ^ t * (Psi * (Psi.transpose * Matrix.diagonal piw)) := by
        rw [hright, Matrix.mul_one]
    _ = _ := by
        rw [<- Matrix.mul_assoc (P ^ t) Psi, hpow, <- Matrix.mul_assoc]

/-- MULTIMETRIC_DIFFUSION_COORDINATES: for positive weights `pi_u` and a right eigenbasis `Psi` orthonormal
for them, the pi-weighted distance `D_t(i,k)^2 = sum_u (P^t_iu - P^t_ku)^2 / pi_u` equals the squared
Euclidean distance of the diffusion coordinates `Phi_t(i)_j = lam_j^t psi_j(i)` over all N modes. -/
theorem diffusion_distance (P Psi : Matrix n n Real) (lam piw : n -> Real)
    (heig : P * Psi = Psi * Matrix.diagonal lam)
    (horth : Psi.transpose * Matrix.diagonal piw * Psi = 1)
    (hpi : forall u, 0 < piw u) (t : Nat) (i k : n) :
    Finset.sum Finset.univ (fun u => ((P ^ t) i u - (P ^ t) k u) ^ 2 / piw u)
      = Finset.sum Finset.univ
          (fun j => (lam j ^ t * Psi i j - lam j ^ t * Psi k j) ^ 2) := by
  -- Replace `P^t` by `Psi diag(lam^t) Psi^T diag(pi)`.
  rw [diffusion_power_eq P Psi lam piw heig horth t]
  -- `a` is the vector of differences of diffusion coordinates between the points `i` and `k`.
  set a : n -> Real := fun j => lam j ^ t * Psi i j - lam j ^ t * Psi k j with ha
  -- `w = Psi a`; the difference of the two rows of `P^t` will turn out to be `pi * w`.
  set w : n -> Real := Matrix.mulVec Psi a with hw
  -- Entry `(x, u)` of `Psi diag(lam^t) Psi^T diag(pi)` is `(sum_j Psi x j lam_j^t Psi u j) * pi u`.
  have hentry : forall x u,
      (Psi * Matrix.diagonal (fun j => lam j ^ t) * Psi.transpose * Matrix.diagonal piw) x u
        = Finset.sum Finset.univ (fun j => Psi x j * lam j ^ t * Psi u j) * piw u := by
    intro x u
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  -- The difference of rows `i` and `k` is `pi u * w u`: subtract the two sums and factor out `Psi u j`.
  have hdiff : forall u,
      (Psi * Matrix.diagonal (fun j => lam j ^ t) * Psi.transpose * Matrix.diagonal piw) i u
        - (Psi * Matrix.diagonal (fun j => lam j ^ t) * Psi.transpose * Matrix.diagonal piw) k u
        = piw u * w u := by
    intro u
    rw [hentry, hentry, <- sub_mul, <- Finset.sum_sub_distrib, mul_comm _ (piw u)]
    congr 1
    simp only [hw, ha, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  -- Rewrite every row difference.
  simp only [hdiff]
  -- `(pi u * w u)^2 / pi u = w u * (pi u * w u)`, using `pi u /= 0`.
  have hsq : forall u, (piw u * w u) ^ 2 / piw u = w u * (piw u * w u) := by
    intro u
    have := (hpi u).ne'
    field_simp
  simp only [hsq]
  -- `w^T diag(pi) w = a^T Psi^T diag(pi) Psi a = a^T a`, by the orthonormality hypothesis.
  have hq : dotProduct w (Matrix.mulVec (Matrix.diagonal piw) w) = dotProduct a a := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, <- Matrix.vecMul_transpose,
      Matrix.vecMul_vecMul, <- Matrix.mul_assoc, horth, Matrix.vecMul_one]
  -- The left sum is the quadratic form `w^T diag(pi) w`.
  have hl : Finset.sum Finset.univ (fun u => w u * (piw u * w u))
      = dotProduct w (Matrix.mulVec (Matrix.diagonal piw) w) := by
    simp [dotProduct, Matrix.mulVec_diagonal]
  -- Replace it by `a . a`, which is `sum_j a_j^2`: the squared Euclidean distance of the diffusion
  -- coordinates.
  rw [hl, hq]
  simp only [dotProduct, sq, ha]

/-! ## 23. QUANTUM_REAL_MATRIX_EMBEDDING (Hoffreumon-Woods 2025, eqs. 4-5)

[Hoffreumon2025] (Sect. III, eq. (2)) maps a complex Hermitian matrix `H = H^Sy + i H^An` to the real
block matrix `[[H^Sy, -H^An], [H^An, H^Sy]]`, with `J = [[0, -1], [1, 0]]` standing for `i`, and
states it is a real-linear bijection preserving the inner product and positivity (the proof is in
their supplement, not read). Their eqs. (4) and (5) are the rule for combining subsystems, which is
not formalized here. We define the block map for every complex square matrix and prove it is
additive, multiplicative, unital and injective, sends `i` to `J`, commutes with `J`, and turns the
adjoint into the transpose. The passage we read identifies `J` with `i`; it does not establish the
product identity for arbitrary complex matrices. -/

/-- `Gamma(X) = [[Re X, -Im X], [Im X, Re X]]`. -/
def realEmbed (X : Matrix n n Complex) : Matrix (Sum n n) (Sum n n) Real :=
  Matrix.fromBlocks (X.map Complex.re) (-(X.map Complex.im)) (X.map Complex.im)
    (X.map Complex.re)

/-- `J_n = [[0, -I_n], [I_n, 0]]`. -/
def realJ : Matrix (Sum n n) (Sum n n) Real := Matrix.fromBlocks 0 (-1) 1 0

omit [Fintype n] [DecidableEq n] in
/-- The registry form `Gamma(A + i B) = [[A, -B], [B, A]]` for real A, B. -/
theorem realEmbed_re_im (A B : Matrix n n Real) :
    realEmbed (A.map (fun x => (x : Complex))
        + HSMul.hSMul Complex.I (B.map (fun x => (x : Complex))))
      = Matrix.fromBlocks A (-B) B A := by
  -- For real `A`, `B` the real and imaginary parts of `A + i B` are `A` and `B` entrywise.
  unfold realEmbed
  -- Compare the four blocks entry by entry; `Re (a + i b) = a` and `Im (a + i b) = b` for real `a`,
  -- `b`.
  congr 1 <;> ext i j <;> simp

omit [DecidableEq n] in
/-- The real part of a matrix product: `Re (X Y) = Re X Re Y - Im X Im Y`, entrywise from `Re (a b)
= Re a Re b - Im a Im b`. -/
theorem map_re_mul (X Y : Matrix n n Complex) :
    (X * Y).map Complex.re
      = X.map Complex.re * Y.map Complex.re - X.map Complex.im * Y.map Complex.im := by
  ext i j
  -- Entry `(i, j)` of the product is a sum over `k`; take real parts termwise.
  simp [Matrix.mul_apply, Complex.re_sum, Finset.sum_sub_distrib]

omit [DecidableEq n] in
/-- The imaginary part of a matrix product: `Im (X Y) = Re X Im Y + Im X Re Y`, entrywise from `Im
(a b) = Re a Im b + Im a Re b`. -/
theorem map_im_mul (X Y : Matrix n n Complex) :
    (X * Y).map Complex.im
      = X.map Complex.re * Y.map Complex.im + X.map Complex.im * Y.map Complex.re := by
  ext i j
  -- Entry `(i, j)` of the product is a sum over `k`; take imaginary parts termwise.
  simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_add_distrib]

omit [DecidableEq n] in
/-- `Gamma` is multiplicative: the block product `[[A, -B], [B, A]] [[C, -D], [D, C]]` has blocks `A
C - B D` and `A D + B C`, which are `Re` and `Im` of `X Y`. -/
theorem realEmbed_mul (X Y : Matrix n n Complex) :
    realEmbed (X * Y) = realEmbed X * realEmbed Y := by
  -- Multiply the block matrices and replace `Re (X Y)`, `Im (X Y)` by the formulas above.
  simp only [realEmbed, Matrix.fromBlocks_multiply, map_re_mul, map_im_mul]
  -- Each block of the two sides now agrees by rearranging matrix sums and products: `noncomm_ring` or
  -- `abel` closes it.
  congr 1 <;> first | noncomm_ring | abel

omit [Fintype n] [DecidableEq n] in
/-- `Gamma` is additive. -/
theorem realEmbed_add (X Y : Matrix n n Complex) :
    realEmbed (X + Y) = realEmbed X + realEmbed Y := by
  -- Add the block matrices blockwise.
  simp only [realEmbed, Matrix.fromBlocks_add]
  congr 1
  -- Compare entries: real and imaginary parts of a sum are sums; `ring` finishes.
  ext i j
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.map_apply, Complex.add_im]
  ring

omit [Fintype n] in
/-- `Gamma` sends the identity matrix to the identity matrix. -/
theorem realEmbed_one : realEmbed (1 : Matrix n n Complex) = 1 := by
  -- The identity on `n + n` is the block matrix of two identities and two zeros.
  rw [<- Matrix.fromBlocks_one]
  unfold realEmbed
  -- Check entries: the real part of the identity is the identity and its imaginary part is 0.
  congr 1 <;> ext i j <;> by_cases h : i = j <;> simp [Matrix.one_apply, h]

omit [Fintype n] in
/-- The imaginary unit maps to J. -/
theorem realEmbed_I :
    realEmbed (HSMul.hSMul Complex.I (1 : Matrix n n Complex)) = realJ := by
  unfold realEmbed realJ
  -- The real part of `i * I_n` is 0 and its imaginary part is `I_n`; the block definition then gives zero
  -- diagonal blocks, `-I_n` above the diagonal and `I_n` below it, which is `J`.
  congr 1 <;> ext i j <;> by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- `J` squares to minus the identity, like the imaginary unit: `J * J = -1`. -/
theorem realJ_mul_self : (realJ : Matrix (Sum n n) (Sum n n) Real) * realJ = -1 := by
  -- Multiply blockwise: `[[0, -1], [1, 0]]^2 = [[-1, 0], [0, -1]]`.
  rw [realJ, Matrix.fromBlocks_multiply, <- Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
  simp

omit [Fintype n] [DecidableEq n] in
/-- Adjoint maps to transpose. -/
theorem realEmbed_conjTranspose (X : Matrix n n Complex) :
    realEmbed X.conjTranspose = (realEmbed X).transpose := by
  -- The transpose of a block matrix swaps the off-diagonal blocks and transposes each block; the
  -- conjugate transpose of `X` has real part `(Re X)^T` and imaginary part `-(Im X)^T`.
  simp only [realEmbed, Matrix.fromBlocks_transpose]
  congr 1
  ext i j
  simp [Matrix.conjTranspose_apply]

/-- Gamma commutes with J (complex-linearity in real form). -/
theorem realEmbed_mul_realJ (X : Matrix n n Complex) :
    realEmbed X * realJ = realJ * realEmbed X := by
  -- Multiply in both orders blockwise; both products are `[[-Im X, -Re X], [Re X, -Im X]]`.
  simp [realEmbed, realJ, Matrix.fromBlocks_multiply]

omit [Fintype n] [DecidableEq n] in
/-- `Gamma` is injective: `X` is recovered from its real and imaginary blocks. -/
theorem realEmbed_injective : Function.Injective (realEmbed (n := n)) := by
  intro X Y h
  -- Two equal block matrices have equal blocks.
  simp only [realEmbed, Matrix.fromBlocks_inj] at h
  -- Compare entries; complex numbers are equal when their real and imaginary parts are.
  ext i j
  apply Complex.ext
  next =>
    -- Real parts: the top-left blocks agree.
    exact congrFun (congrFun h.1 i) j
  next =>
    -- Imaginary parts: the bottom-left blocks agree.
    exact congrFun (congrFun h.2.2.1 i) j

end Matrices

/-! ## 24. AMPLITUDE_BCFW_CROSSING (Dixon 2013, eq. 5.13)

In [Dixon2013] (Sect. 5.2) eq. (5.13) is the three-point amplitude `A3(1+, 2+, -K-)`, and the text
after it notes that reversing the sign of `K` in the spinor products brings two factors of `i`. In
the passages we checked we did not find a displayed rule `lambda(-P) = i lambda(P)`; the registry's
rule is what is proved below. Multiplying both spinors by `i` multiplies their outer product by -1, and
negating just one spinor also gives `-P`. -/

/-- A momentum bispinor `p_{a adot} = lambda_a tilde_lambda_adot`. -/
def spinorMomentum (lam lamt : Fin 2 -> Complex) : Matrix (Fin 2) (Fin 2) Complex :=
  Matrix.vecMulVec lam lamt

/-- Such a momentum is null: det p = 0. -/
theorem spinorMomentum_det (lam lamt : Fin 2 -> Complex) :
    (spinorMomentum lam lamt).det = 0 := by
  simp [spinorMomentum, Matrix.det_fin_two, Matrix.vecMulVec_apply]
  ring

/-- AMPLITUDE_BCFW_CROSSING: `lambda(-P) = i lambda(P)`,
`tilde_lambda(-P) = i tilde_lambda(P)` is a spinor decomposition of -P. -/
theorem bcfw_crossing (lam lamt : Fin 2 -> Complex) :
    spinorMomentum (HSMul.hSMul Complex.I lam) (HSMul.hSMul Complex.I lamt)
      = -spinorMomentum lam lamt := by
  -- Compare entries.
  ext a b
  -- Entry `(a, b)` of the left side is `(i lam a) * (i lamt b)`.
  simp only [spinorMomentum, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.neg_apply]
  -- `(i x) * (i y) = i^2 x y = -(x y)`; `Complex.I_sq` says `i^2 = -1`, and `linear_combination` checks
  -- the identity with that equation.
  linear_combination (lam a * lamt b) * Complex.I_sq

/-- The rule is a convention: for `s /= 0`, scaling one spinor by `s` and the other by `s^-1` keeps the
outer product; with the crossed pair `(i lambda, i tilde_lambda)` and `s = i` this gives
`(-lambda, tilde_lambda)`, another pair representing `-P`. -/
theorem spinorMomentum_littleGroup (lam lamt : Fin 2 -> Complex) {s : Complex}
    (hs : Ne s 0) :
    spinorMomentum (HSMul.hSMul s lam) (HSMul.hSMul (Inv.inv s) lamt)
      = spinorMomentum lam lamt := by
  ext a b
  -- Entry `(a, b)` is `(s lam a) * (s^-1 lamt b)`.
  simp only [spinorMomentum, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  -- `s * s^-1 = 1` for `s /= 0`, so the entry is `lam a * lamt b`.
  field_simp

/-- The other sign choice: negating `lam` alone also gives `-P`, since `(-lam a) * lamt b = -(lam a
* lamt b)`. -/
theorem bcfw_crossing_alt (lam lamt : Fin 2 -> Complex) :
    spinorMomentum (-lam) lamt = -spinorMomentum lam lamt := by
  ext a b
  simp [spinorMomentum, Matrix.vecMulVec_apply]

end GCC
