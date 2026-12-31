# Grossman–Katz and fifteen related subjects

**Research guide**

> Historical guide from the Lean 4.19 release. Its archive instructions, driver file names (RelativesExamples.lean, ReleaseAudit.lean) and theorem counts are from that release; those drivers are not in this repository. The current Lean 4.28 build, audit and counts are in [README.md](README.md).
>
> Correction to Section 2. When a Grossman-Katz scale induces a quasi-arithmetic mean, its decoder plays the role of the mean generator. A continuous strictly increasing generator on a real interval need only have an interval as its image. The inverse is used there. For the thermal example the image is the positive half-line.
>
> Correction to Section 15. On the shared vertex set, the harmonic extension uniquely minimizes the limiting renormalized energy among finite-energy fields with the three prescribed outer values. For data of finite energy, `FiniteEnergy.edge_bound` bounds the **squared** difference across a depth-$n$ edge by $(3/5)^n$ times the limiting energy. Take the square root to bound the absolute difference.

The extension contributes 738 named public theorems. The combined project contains 1,358. The 30 client proofs are separate from that count.

The project gives each calculus a precise domain and a small set of theorems that can be used directly. It also proves when two approaches give the same answer. Start with `GKRelatives/Connections.lean` for those links and `RelativesExamples.lean` for worked proofs. The archive includes the original Grossman–Katz library and its two research extensions.

## A first use

Extract `GrossmanKatzRelatives.zip`. Open the folder containing `lakefile.toml`. With the Lean toolchain manager installed, run these commands in that folder.

```sh
lake exe cache get
lake --wfail build
lake env lean -DwarningAsError=true RelativesExamples.lean
lake env lean -DwarningAsError=true ReleaseAudit.lean
```

The archive contains source and the dependency manifest. The first setup needs access to the pinned dependencies. Use `import GKRelatives` for the full extension, or `import GKRelatives.Fractional` for a single subject. The umbrella includes the original `GrossmanKatz`. The independent graph module `GKRelatives.Gasket` can also be used directly with Mathlib. The older applications are separate imports, `GKLogMetric` and `GKResearchBridges`.

This short proof starts with the Kolmogorov–Nagumo assumptions on an unknown family of means. It produces a unique real generator after fixing two calibration values.

```lean
import GKRelatives.QuasiArithmetic
open GK.QuasiArithmetic

example (M : Family ℝ) (h : KN M) :
    ∃! g : ℝ → ℝ, Continuous g ∧ StrictMono g ∧
      g 0 = 0 ∧ g 1 = 1 ∧ Generates M g :=
  h.normalized_unique zero_lt_one
```

Use `#check GK.QuasiArithmetic.kolmogorov_nagumo` to inspect the general theorem. The searchable index in `docs/RelativesIndex.md` links to the source locations. `docs/Relatives.tsv` is the same inventory in machine-readable form. The main namespace is `GK` throughout. Short names below omit the leading `GK.`.

## Choose a theorem by the problem

| Problem | Start here | What you get |
|---|---|---|
| Matrix increments depend on their order | `Volterra.matrix_limit` | Convergence of ordered products on independently tagged grids |
| A proposed mean has no known formula | `QuasiArithmetic.kolmogorov_nagumo` | A generator constructed from observable laws and the converse |
| Observations accumulate by ratios | `Bashirov.hasStarDerivAt_iff_gk` | Exact identification of the ratio limit with a geometric derivative |
| A finite sum of exponentials is dominated by large scores | `Maslov.finite_bounds`, `Maslov.path_bounds` | Quantitative bounds for a single sum and an entire dynamic program |
| A deformed addition has a restricted domain | `Tsallis.generated_add`, `Tsallis.admissible_iff` | Valid coordinates and the independent domain condition for a q-product |
| A time domain mixes gaps and intervals | `Hilger.firstFTC`, `Hilger.secondFTC` | Differentiation of a delta integral and integration of a derivative |
| Samples lie on a geometric grid | `Hilger.geometric_delta`, `Jackson.integral_D` | A forward jump formula and an integral on contracting orbits |
| A history kernel changes the initial condition | `Fractional.integral_rlDerivative_trace` | The correction needed in fractional inversion |
| An ODE has nonzero initial data | `Operational.higher_order_iff`, `Operational.resolves_iff` | Rational formulas retaining the initial terms and a first-order realization |
| A finite difference should act like differentiation | `Umbral.forward_toFalling` | An exact change of polynomial basis |
| A proof uses infinitesimal ratios | `Nonstandard.hasD_iff` | A two-way standard-part criterion for generated derivatives |
| An infinitesimal squares to zero | `Synthetic.DiskMap.kockLawvere` | Unique affine expansion of a natural operation |
| A generalized product may lack a distributional limit | `Colombeau.delta_sq_no_shadow` | A concrete obstruction proved against test functions |
| A derivative is computed by a program | `AD.Expr.forward_correct`, `AD.Expr.gradient_correct` | Forward and reverse correctness under local domain checks |
| Changing measurement units should have no effect | `Dimension.buckingham`, `Connections.gradient_pi` | Unique factorization and an automatic differentiation criterion |
| A disconnected domain carries singular mass | `Fractal.firstFTC`, `Fractal.secondFTC_iff` | Differentiation and the exact condition for recovering increments |
| A recursive graph models a gasket | `Gasket.unique_extension` | A variational characterization of harmonic extension |

## Four results that combine the theories

### 1. A maximum is a limit of lawful averages

Given a finite nonempty sample and $h>0$, define

$$
M_h(x)=h\log\left(\frac{1}{N}\sum_{i=1}^N e^{x_i/h}\right).
$$

`Connections.thermal_kn` proves that this is a Kolmogorov–Nagumo mean, with generator $t\mapsto e^{t/h}$. `thermal_limit` proves $M_h(x)\to\max_i x_i$ as $h\downarrow0$. Increasing the first entry of $(0,2)$ to $1$ leaves the maximum at $2$. The limit loses strict increase. `max_not_generated` rules out a continuous strictly increasing generator for the limiting family.

The unnormalized smooth maximum has an error in $[0,h\log N]$. For a dynamic program on $N$ states, after $k$ transitions the proved error bound is $kh\log N$. `Maslov.soft_power` realizes the exponential of the soft score divided by $h$ as an ordinary positive matrix power acting on a vector. `best_power` realizes the best score in the max-plus semiring. The limit theorem fixes $k$ and the state space. A simultaneous infinite-horizon limit needs additional estimates.

### 2. Two half integrations recover an ordered product in the scalar case

For strictly positive $f$ with continuous log on $[a,b]$, let $J^{1/2}$ denote the half integral with ordinary input and geometric output. The module proves

$$
(J^{1/2}J^{1/2}f)(b)
 = \exp\!\left(\int_a^b\log f(t)\,dt\right)
 = \mathcal{P}\exp\!\left(\int_a^b\log f(t)\,dt\right).
$$

Here the last expression uses the scalar Volterra coefficient $\log f$. The Lean statement `Connections.half_volterra` takes the underlying positive real value on the left. `half_operational` identifies the same two-step operation on polynomial signals, on arbitrary generated scales, with multiplication of the signal code by $X$. In a matrix problem preserve the order of factors. The matrix exponential shortcut in `Volterra.matrix_commuting` requires pairwise commutation.

### 3. Reverse differentiation certifies independence of units

Suppose changing base units by log factors $u$ moves the vector of log measurements from $z$ to $z+Du$. Let $e$ be a real expression defined and differentiable by the expression rules at every $z$. Lean proves the following equivalence for the law $x\mapsto e(\log x)$.

$$
\forall z,u,\quad \nabla e(z)\cdot Du=0
\quad\Longleftrightarrow\quad
\exists!\,g,\ \forall x>0,\ e(\log x)=g(\Pi(x)).
$$

`Connections.gradient_pi` uses the actual reverse evaluator. The last two examples in `RelativesExamples.lean` choose two lengths, calculate $\exp(\log x_0-\log x_1)=x_0/x_1$, and prove factorization through the Π groups by simplifying the derivative. The criterion concerns a global identity. Testing a finite collection of gradients numerically cannot establish it. `positive_response_iff` permits a specified nonzero change in log output.

### 4. One derivative can have several independent descriptions

For an expression on generated coordinates, `Connections.forward_hyperreal` turns its forward dual-number evaluation into a theorem about every nonzero hyperreal infinitesimal. `forward_jackson` recovers the same decoded derivative as $q\to1$ away from the zero input coordinate. `forward_multiplicative` recovers the original ratio-limit test for ordinary input and positive output. Separately, `umbral_hilger` turns the ordinary derivative of a polynomial into the time-scale derivative after transfer to falling factorials. Each theorem records the assumptions required for that particular comparison.

## Coverage and boundaries

### 1 · Volterra product integration

`GKRelatives.Volterra` constructs the propagator $Y'=A(t)Y$, $Y(a)=1$, by the Peano–Baker series in a real Banach algebra. For continuous coefficients on a compact interval it proves convergence of arbitrary tagged products of $1+\Delta t\,A(\tau)$, the integral equation, uniqueness, concatenation, inversion, norm bounds and the commuting case. Later factors multiply on the left. In `matrix_noncommute`, two nilpotent planar shears witness the failure of order independence.

For a coefficient bound $K$, Lipschitz constant $L$, interval length $T$ and mesh at most $\delta$, `euler_error_lipschitz` proves an error bound $(L+K^2)\|1\|e^{2KT}T\delta$. The matrix API is for finite square real matrices. The module does not handle singular coefficient measures or stochastic products.

### 2 · Kolmogorov and Nagumo

`GKRelatives.QuasiArithmetic` treats equal-weight families for every finite nonempty sample size simultaneously. Assumptions include continuity, strict increase in product order, preservation of constant samples, invariance under relabeling and replacement of a block by repetitions of its mean. `representation_iff` shows that rectangular decomposition already suffices. `real_interval` includes open and unbounded nondegenerate real intervals. `affine_unique` gives uniqueness up to a positive affine transformation of increasing generators. With the Grossman–Katz convention, the KN generator is the decoder of a scale. Medians and extrema fall outside the strict hypotheses. No unrestricted classification of weighted, discontinuous or fixed-arity means is asserted.

### 3 · Bashirov and co-authors

`GKRelatives.Bashirov` starts with the limit of $(f(x+t)/f(x))^{1/t}$ for positive real values. It proves the logarithmic derivative formula, product and chain rules, convergence of tagged products of powers, both fundamental theorem forms, integration by parts and deterministic growth reconstruction. `trajectory_stability` bounds the accumulated log-ratio error by the interval length times a uniform log-rate error. Complex branches, statistical superiority and experimental model choices are outside the proof.

### 4 · Maslov and Litvinov

`GKRelatives.Maslov` uses the Grossman–Katz chart $x\mapsto e^{x/h}$ onto the positive reals. Ordinary positive multiplication corresponds to addition in the score coordinate. Pulling back positive addition produces log-sum-exp. The former has the GK addition law on the positive realm. The latter tends to max. The limit uses an idempotent semiring with its own additive zero, $-\infty$. `GKRelatives.TropicalPaths` treats finite nonempty state spaces with finite edge and terminal scores. `GKRelatives.MaslovErrors` tracks separate lower and upper error budgets through sums, differences and soft maxima.

### 5 · Tsallis and Borges

`GKRelatives.Tsallis` uses the realm $1+(1-q)x>0$. The q-sum is $x+y+(1-q)xy$. The ordinary q-product of positive numbers is handled separately. For $q\ne1$ it requires $x^{1-q}+y^{1-q}-1>0$. `cutoff` shows the failure for $q=0$ and $x=y=1/4$. The module proves the mutually inverse q-logarithm and q-exponential formulas, the ordinary limit of the q-logarithm, and the generated derivative rule. It proves the q-entropy formula, independent composition and the Shannon limit for finite strictly positive probability vectors. No clipping convention, zero-mass extension or empirical claim about thermodynamics is assumed. `Connections.tsallis_kn` identifies the KN family on the q-sum realm.

### 6 · Jackson and Hilger

`GKRelatives.Jackson` proves the q-number formula, power, product and chain rules, convergence to the ordinary derivative and the Jackson integral of monomials. The two fundamental identities distinguish convergence of ordered partial sums from absolute summability. `Hilger` and `DeltaIntegral` use any nonempty closed subset of the real line, treating dense points, forward jumps and endpoint restrictions. The delta integral extends the integrand constantly over a gap using its left endpoint. Its fundamental theorems here use continuity on the time scale. `Grids` proves difference and sum formulas for arbitrary strictly increasing sequences tending to $+\infty$. The forward geometric grid uses $q>1$. The Jackson integral toward zero uses $0<q<1$.

### 7 · Fractional calculus

`GKRelatives.Fractional` defines left-sided Riemann–Liouville integrals on finite real intervals. The proof of $I^r I^s f=I^{r+s} f$ uses the beta integral and Fubini, with positive orders and absolute integrability at the combined order. It includes continuity, power laws, the order-zero limit, transport between generated scales and the Hadamard logarithmic kernel. The Riemann–Liouville and Caputo derivatives here have $0<r<1$. Their discrepancy for regular data is $f(a)(x-a)^{-r}/\Gamma(1-r)$. The inverse theorem with a trace allows a singular integrable input when $I^{1-r}f$ has the stated regular extension. In particular, the Caputo half derivative of $1$ vanishes while the Riemann–Liouville version is $1/\sqrt{\pi(x-a)}$ for $x>a$.

### 8 · Heaviside and Mikusiński

`GKRelatives.Operational` encodes $p=\sum p_kX^k$ by $t\mapsto\sum p_k t^k/k!$. It proves that convolution is encoded by $Xpq$, that this algebra has no zero divisors, and that every element of its fraction field is a quotient of signal operators. The distinction between the identity operator and the signal $1$ is formalized. Differentiation retains all initial-value terms.

`GKRelatives.Resolvent` goes beyond polynomial solutions. For $y'=ay+f$ and $y(0)=c$, `response_deriv` and `response_unique` give the unique solution for continuous forcing on the real line. For polynomial forcing, `resolvent_fraction` gives the field expression $(\operatorname{op}(f)+c)/(s-a)$, with $c$ embedded as a scalar. `resolves_iff` proves that the corresponding convolution equation is equivalent to the initial-value problem among continuous real functions. The general field of all continuous causal signals and the full Titchmarsh convolution theorem remain outside this implementation.

### 9 · Rota and umbral calculus

`GKRelatives.Umbral` works on real univariate polynomials. A shift-invariant delta operator has a unique normalized basic sequence. Conversely, a polynomial sequence of binomial type with the required degrees determines a unique delta operator. The module proves the first expansion theorem, commutation of shift-invariant operators, transfer, the falling-factorial formula and Newton interpolation. All expansions terminate on each polynomial. Analytic convergence for infinite series would require a separate argument.

### 10 · Robinson and hyperreals

`GKRelatives.Nonstandard` uses Mathlib's hyperreal ultrapower. The two-way limit criterion works with countably based source filters. The derivative criterion checks **every** nonzero infinitesimal in the decoded coordinate and uses `Hyperreal.IsSt` to retain finiteness. Hyperfinite integration, averaging and meta-calculus formulas extend the original partition results to sequences representing infinite indices. This is a concrete model of these operations. A general transfer theorem for arbitrary first-order languages is outside its scope.

### 11 · Synthetic differential geometry

`GKRelatives.Synthetic` works over commutative base rings. Operations on square-zero elements must be natural under change of algebra. Evaluating at the universal dual number proves the unique Kock–Lawvere expansion. There are product and chain rules, tangent linearity and symmetry of mixed derivatives. In this algebraic model the natural maps on the line correspond to polynomials. `unrestricted_KL_false` exhibits the obstruction to imposing the same property on all classical set functions. A smooth topos containing arbitrary smooth maps would be a stronger construction.

### 12 · Colombeau generalized functions

`GKRelatives.Colombeau` constructs the one-dimensional special algebra of moderate nets modulo negligible nets with estimates on every compact set at every derivative order. It proves the differential algebra rules and injectivity of the smooth-function embedding. Weak limits are tested against smooth functions of compact support. A fixed unit-mass regularization yields $\delta_a$ with shadow $\psi\mapsto\psi(a)$ and derivative with shadow $\psi\mapsto-\psi'(a)$. Its square exists in the quotient and has no finite test-function shadow. `association_not_multiplicative` gives a counterexample to replacing associated factors inside products. The implementation does not construct a canonical embedding of every distribution.

### 13 · Dual numbers and automatic differentiation

`GKRelatives.AD` proves evaluation at $x+\varepsilon v$ gives $p(x)+\varepsilon p'(x)v$ for polynomials over a commutative ring. The real expression language has variables, constants, sums, products and extensible unary primitives. Its local validity predicate follows intermediate values, including the positive domain of log and the nonzero input of reciprocal. The forward evaluator computes a Jacobian-vector product. The reverse evaluator satisfies an adjoint identity and computes the gradient under the validity conditions. The proofs concern exact reals. They make no floating-point error or performance claim.

### 14 · Buckingham's Π theorem

`GKRelatives.Dimension` uses $n$ strictly positive quantities with $m$ log-unit parameters. The map $D:\mathbb R^m\to\mathbb R^n$ has one column per base unit. The quotient by its image has dimension $n-\operatorname{rank}(D)$. A choice of basis gives independent real monomial exponents. The resulting dimensionless groups are surjective and distinguish exactly the orbits under changes of units. Factorization is unique **for that fixed choice of groups**. It works for arbitrary output types, including propositions, without continuity or full rank. A separate theorem handles real outputs after normalization by a supplied weight. Zero or signed inputs and an automatic integer-exponent basis require additional machinery.

### 15 · Calculus on fractal sets

The added subject connects Mandelbrot's scale-dependent geometry to two later approaches to calculus. The Cantor construction uses cumulative Hausdorff mass. The Sierpiński construction uses graph energy. Neither needs a globally invertible coordinate on the fractal.

#### The middle-thirds Cantor set

Let $C$ be Mathlib's `cantorSet`, $d=\log 2/\log 3$, and $S$ the Cantor staircase. `Cantor` constructs $S$ by uniform approximation using the recursion $S(x)=(S(3x)+S(3x-2))/2$. `CantorDimension` and `CantorMeasure` identify the geometry using Mathlib's Hausdorff measure with its diameter convention.

$$
\dim_H C=d,\qquad \mathcal H^d(C)=1,\qquad
S(x)=\mathcal H^d(C\cap(-\infty,x]),\qquad \lambda(C)=0.
$$

`Fractal.cantor_dimension`, `cantor_critical_mass`, `cumulative` and `cantor_null` prove these claims. `sharp_holder` gives $|S(x)-S(y)|\le |x-y|^d$ on $C$. The code derives a critical upper bound by finite covers and the matching lower bound from the surjective Hölder map onto $[0,1]$.

`Staircase` defines differentiation in any continuous nondecreasing coordinate and integration against its Stieltjes measure. It proves the chain, product and quotient rules, a change-of-variable formula and compatibility with invertible Grossman–Katz input scales meeting the stated continuity and order hypotheses. `CantorCalculus` proves that the measure here is exactly critical Hausdorff measure restricted to $C$. For $x\in C$ the derivative is the relative limit

$$
D_S f(x)=\lim_{\substack{y\to x,\;y\in C\\y\ne x}}
\frac{f(y)-f(x)}{S(y)-S(x)}.
$$

The denominator eventually differs from zero, including at gap endpoints. `Fractal.mass_filter` proves this locally even though $S(1/3)=S(2/3)$. `Fractal.firstFTC` requires continuity of the integrand only on $C$. In particular $\int_0^1 S\,d\mathcal H^d|_C=1/2$. The implementation uses the stated Hausdorff normalization. It does not identify every partition-based definition of fractal mass with this measure.

**The exact recovery criterion.** Suppose $D_S f=g$ at every Cantor point and $g$ is continuous on $C$. Then

$$
\forall a,b\in C,\quad \int_a^b g\,dS=f(b)-f(a)
\quad\Longleftrightarrow\quad
f\text{ has equal values at the two endpoints of every gap.}
$$

`Fractal.secondFTC_iff` and `compatible_iff_jumps` prove the equivalence. The function that takes zero on the left third and one on the right third has mass derivative zero everywhere on $C$ and different endpoint values. `step_counterexample` proves why the compatibility condition is needed.

**Three slopes of the same staircase.** Its ordinary derivative vanishes Lebesgue-almost everywhere. Its derivative with respect to its own mass is one at every Cantor point. At $1/3$, the Hilger forward jump lands at $2/3$, with no change in $S$, so its Hilger derivative is zero. See `flat_ae`, `mass_stair` and `two_derivatives`.

#### Sierpiński gasket graphs

`GKRelatives.Gasket` constructs the shared vertices of all finite levels recursively. `Gasket.harmonic_energy` proves that the harmonic refinement of a triangle multiplies its raw energy by $3/5$. Rescaling the level-$n$ energy by $(5/3)^n$ gives a nondecreasing sequence. `Gasket.graphEnergy_next` expresses the increase by a nonnegative defect, and `FiniteEnergy.tendsto` proves convergence under the bounded-energy hypothesis.

`first_variation`, `green` and `laplacian_zero` connect the graph Laplacian and minimization. `unique_extension` proves uniqueness of the global energy minimizer with fixed boundary values. `FiniteEnergy.edge_bound` controls oscillation by the energy times a geometric factor. The construction stops at the countable shared vertex set. It does not build the completed gasket, a continuum Laplacian, or a general calculus on all fractal metric spaces.

## Verification and reuse

The 26 new modules are collected by `GKRelatives.lean`. The combined index in `docs/Toolkit.tsv` covers 1,754 public declarations. The source index counts explicitly named public theorems, including supporting lemmas. It omits private helpers, generated declarations, inferred instances and client examples. The combined audit and three component audits traverse transitive axiom dependencies and check for new axioms. The only allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. See `docs/RelativesVerification.md` for the checked counts and reproduction commands.

Three habits prevent most misuse.

- Prefer a predicate such as `HasD`, `HasDelta`, `HasIntegral` or `Admissible` when existence matters. Lean's total functions can have default values where an analytic operation is undefined.
- Preserve order, orientation and the realm. In particular, do not commute matrix factors or identify Tsallis's deformation parameter with Jackson's grid ratio.
- Use the two-way equivalences to convert a problem into ordinary coordinates. Keep the additional assumption when the theorem has one, such as global validity of a differentiable expression or continuity on a time scale.

## Mathematical references

These readings identify the underlying constructions and conventions. The Lean statements above specify what the package actually verifies. The original six Grossman–Katz sources have a separate map in `docs/SourceMap.md`.

1. [Antonín Slavík, *Product Integration, Its History and Applications*](https://www.karlin.mff.cuni.cz/~slavik/product/product_integration.pdf#page=37) discusses the matrix calculus and factor order.
2. [Jean-Luc Marichal, *Quasi-arithmetic means*](https://orbilu.uni.lu/bitstream/10993/9251/2/TransparenciesBYU2001.pdf#page=6) states the classical all-arity theorem. See also [his axiomatization paper](https://orbilu.uni.lu/handle/10993/1766).
3. [Bashirov, Kurpınar and Özyapıcı, *Multiplicative calculus and its applications*](https://www.sciencedirect.com/science/article/pii/S0022247X07003824).
4. [Grigory Litvinov on Maslov dequantization and tropical mathematics](https://doi.org/10.1007/s10958-007-0450-5).
5. [Ernesto Borges on deformed algebra and calculus](https://arxiv.org/abs/cond-mat/0304545).
6. [Kac and Cheung, *Quantum Calculus*](https://lib.ysu.am/open_books/418595.pdf#page=76) and [Bohner and Peterson on time scales](https://www.math.unl.edu/~apeterson1/pub/bpexp.pdf#page=2).
7. [Garrappa, Kaslik and Popolizio on fractional operators and elementary functions](https://ideas.repec.org/a/gam/jmathe/v7y2019i5p407-d228974.html) and [composition of fractional operators](https://onlinelibrary.wiley.com/doi/full/10.1002/mma.70794).
8. [MacTutor on Jan Mikusiński](https://mathshistory.st-andrews.ac.uk/Biographies/Mikusinski/) and [the continuous-function operator field](https://link.springer.com/article/10.1007/s00010-026-01276-8).
9. [Rota, Kahaner and Odlyzko, *Finite operator calculus*](https://experts.umn.edu/en/publications/on-the-foundations-of-combinatorial-theory-viii-finite-operator-c/).
10. [H. Jerome Keisler, *Elementary Calculus, An Infinitesimal Approach*](https://people.math.wisc.edu/~hkeisler/calc.html).
11. [Anders Kock, *Synthetic Differential Geometry*](https://www.cambridge.org/core/books/synthetic-differential-geometry/4933FF5EDF69BD13E8D8FCA346BB1C06).
12. [Grosser and Nigsch, *Full and Special Colombeau Algebras*](https://www.cambridge.org/core/journals/proceedings-of-the-edinburgh-mathematical-society/article/abs/full-and-special-colombeau-algebras/8EFCD326E8D2865140E9FF4EAAC0DBEB).
13. [Baydin and co-authors on automatic differentiation](https://gbaydin.github.io/assets/pdf/baydin-2018-ad-machinelearning.pdf#page=11).
14. [*Dimensional and Scaling Analysis*](https://doi.org/10.1137/16M1107127) gives a positive-orthant formulation of the Π theorem.
15. [Benoît Mandelbrot on scale and fractional dimension](https://pubmed.ncbi.nlm.nih.gov/17837158/), [Parvate and Gangal on calculus on fractal subsets of the real line](https://arxiv.org/abs/math-ph/0310047), [Strichartz on Laplacians on fractals](https://www.sciencedirect.com/science/article/pii/S0022123699934006) and [a treatment of Sierpiński energy renormalization](https://pmc.ncbi.nlm.nih.gov/articles/PMC7513240/).
