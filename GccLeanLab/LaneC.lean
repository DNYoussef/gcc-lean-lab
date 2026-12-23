/-
# Lane C3: registry entries proved or refuted

The short labels follow the companion meta-calculus-portfolio registry,
docs/FORMULA_CLAIMS.json. That registry and docs/HONEST-STATUS.md are
external project records. We state the mathematical claims here.

* F008: the proposed spectral-gap bound `gap(P_mix) >= min(gap_i)` is FALSE.
  Stated for two symmetric 2x2 factors with a symmetric product (inside the
  guarded normal scope) and refuted by one explicit diagonal pair.
* META_FTC_I and META_FTC_II: the registry's weighted-integral versions of the fundamental theorems of
  meta-calculus, formalized over `intervalIntegral`, with the meta-integral `int u f` and
  the meta-change `int v f'` (registry META_CHANGE_ARGUMENT).
* LANE_EMDEN_N5_REGULAR: `theta(xi) = 1/sqrt(1 + xi^2/3)` solves the n = 5
  Lane-Emden equation for xi /= 0 with theta(0) = 1, theta'(0) = 0.
* F005: the reciprocal generator `1/x` as a chart on the nonzero reals (an
  involution), its derivative `-(1/x)^2`, and its log-chart reading.
* Kramers-Wannier: `sinh(2K) sinh(2K*) = 1` defines K* for K > 0; the map is
  an involution and its unique fixed point is `K = log(1 + sqrt 2)/2`.

Scope differences from the registry wording are stated in each docstring and
in docs/THEOREM_MAP.md.

What the file proves, in plain words.
1. A two-factor, 2x2 version of the F008 bound is false: two symmetric matrices with eigenvalue gap 1
   whose symmetric product has gap 0. Only the 2x2 two-factor statement is formalized.
2. At an interior point x, if u is continuous and positive and f is continuous on [r, s], the ordinary
   derivative of the weighted integral `int_r^t u f` at t = x is `u(x) f(x)`; the meta-derivative
   multiplies this by `v(x)/u(x)`, giving `v(x) f(x)`. For positive u, integrating the meta-derivative
   of h against u gives `int_r^s v h'` by cancellation. With v = 1, differentiability of h on the closed
   interval between r and s and integrability of `h'` give `h(s) - h(r)`.
3. The explicit function `(1 + xi^2/3)^(-1/2)` solves `theta'' + 2 theta'/xi + theta^5 = 0` for xi /= 0.
4. `x |-> 1/x` is a self-inverse chart on the nonzero reals, with derivative `-(1/x)^2`.
5. Each positive K has a unique positive Kramers-Wannier dual coupling K*. Taking the dual twice
   returns K, and `log(1 + sqrt 2)/2` is the only positive coupling equal to its dual.

Idea of each argument.
* F008: the eigenvalues of a symmetric 2x2 matrix [[a, b], [b, d]] are `(a + d +- D)/2` with
  `D = sqrt((a - d)^2 + 4 b^2)`, so the gap is an explicit formula in the entries. For P1 = diag(1, 2) and
  P2 = diag(2, 1) each gap is 1, while the product is 2*I, whose two eigenvalues are equal (gap 0).
  Two diagonal matrices commute, so the product is symmetric, as the claim requires.
* META_FTC_I: continuity of `u f` on [r, s] supplies the hypotheses of the classical fundamental theorem
  of calculus at an interior x, so the ordinary derivative is `u(x) f(x)`; multiplying by the
  meta-derivative factor `v(x)/u(x)` gives `v(x) f(x)`.
* META_FTC_II: pointwise algebra, `u * ((v/u) * h') = v * h'`, which needs only `u /= 0`.
* Lane-Emden: the chain rule gives `theta' = -(xi/3) theta^3`; the product rule differentiates that
  once more; the sum collapses to `theta^3 (theta^2 (1 + xi^2/3) - 1)`, which is 0 by the defining
  relation `theta^2 (1 + xi^2/3) = 1`.
* Kramers-Wannier: `sinh(t) = (exp(t) - exp(-t))/2` is strictly increasing and takes every real value
  (inverse `arsinh`). For K > 0, `sinh(2L) = 1/sinh(2K)` therefore has exactly one solution L. Swapping
  K and L preserves the relation, so taking the dual twice returns K; a fixed point satisfies
  `sinh(2K)^2 = 1`.

Known results and how the routes compare.
* The closed form for n = 5 is classical [Mach2012], who attributes it to Schuster and Emden, and it is
  also derived on [WikiLE2026]. [Mach2012] discusses it in Sect. 2 (item 4, the case C = 0) and refers
  to Chandrasekhar (1939) for the derivation. Our proof checks the formula by substitution.
  We compare statements only.
* The duality relation `sinh(2K) sinh(2K*) = 1` and the self-dual coupling
  `K_c = log(1 + sqrt 2)/2` are in the standard Ising treatment [MITOCW2014, Sect. VI.D] and [WikiKW2026].
  Route: variant. [MITOCW2014] defines `K* = -(1/2) log tanh K`, gets the sinh relation by a
  hyperbolic identity, and finds the self-dual point by solving a quadratic in `exp(-2 K_c)`.
  Here K* is defined from the sinh relation through `arsinh`, uniqueness comes from injectivity of
  `sinh`, and the fixed point from `sinh(2K) = 1` through `arsinh 1`. The `tanh` form does not appear;
  the formula for `arsinh` packages the same quadratic that [MITOCW2014] solves for `exp(-2 K_c)`.
  [MITOCW2014] also uses free-energy duality to argue that the dual of a singular coupling is singular;
  if there is exactly one singular coupling it must therefore be self-dual. That physical step is not
  proved here (see section 5). The comparison uses [MITOCW2014]; the 1941 work of Kramers and Wannier
  was not consulted.
* Meta-calculus is the subject of J. Grossman's 1981 book [Gro1981]; the authors' site also lists a
  separate 1980 book on weighted calculus, which we did not read. [GK1972] gives the
  general two-generator calculus and, according to a 1973 review quoted on the authors' site, omits
  proofs. We did not open [Gro1981] (catalogue entry only), so we
  cannot say where its fundamental theorems are stated or how they are proved.
  We did not find the F008 counterexample stated in the sources consulted; it is a one-line
  computation with diagonal matrices.

References
[LevinPeres2017] D. Levin and Y. Peres, with contributions by E. Wilmer, Markov Chains and
  Mixing Times, second edition, Section 12.2, p. 163, (12.6)-(12.7).
[Mach2012] P. Mach, "All solutions of the n = 5 Lane-Emden equation", arXiv:1205.3480, 2012,
  Eq. (3) and Sect. 2 (read in the arXiv HTML rendering).
[WikiLE2026] Wikipedia contributors, "Lane-Emden equation", Wikipedia, 2026, section Exact solutions,
  subsection For n = 5.
[MITOCW2014] MIT OpenCourseWare, course 8.334 Statistical Mechanics II, lecture 16, Sect. VI.D
  "Self-Duality in the Two Dimensional Ising Model", pp. 94-95.
[WikiKW2026] Wikipedia contributors, "Kramers-Wannier duality", Wikipedia, 2026, section Derivation.
[GK1972] M. Grossman, R. Katz, "Non-Newtonian Calculus", isbn:0912938013 (consulted through the
  authors' site and the 1973 review quoted there).
[Gro1981] J. Grossman, "Meta-Calculus: Differential and Integral", 1981, isbn:0977117022
  (catalogue entry only, from the book list on the Grossman-Katz non-Newtonian calculus site).
-/

import GccLeanLab.MetaCalculus

noncomputable section

open MeasureTheory Set

namespace GCC

/-! ## 1. F008: the composed spectral-gap bound is refuted

`spectral_gap` in simulations/spectral_gap_verification.py sorts the absolute
eigenvalues of a self-adjoint matrix ascending and returns second minus
first. For a symmetric 2x2 matrix the eigenvalues have the closed form
`(a + d +- sqrt((a - d)^2 + 4 b^2)) / 2`; `det_sub_eigHi` and
`det_sub_eigLo` check that both are roots of the characteristic polynomial,
so `gap2` is that function on 2x2 inputs. A symmetric product of two symmetric matrices means the two
matrices commute, since `(P2 P1)^T = P1 P2`. The formulas need symmetry. `gap2` is the spacing of the
two eigenvalue magnitudes. For an irreducible symmetric two-state stochastic matrix this
equals the absolute spectral gap, one minus the magnitude of the second eigenvalue
[LevinPeres2017]. The factors below have row sums 1 and 2 in some order. They do
not test a claim restricted to Markov operators. -/

/-- Symmetric 2x2 real matrix. -/
def Sym2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop := A 0 1 = A 1 0

/-- Discriminant root of a symmetric 2x2 matrix. -/
def eigDisc (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt ((A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 ^ 2)

/-- Larger eigenvalue when A is symmetric (closed form). -/
def eigHi (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (A 0 0 + A 1 1 + eigDisc A) / 2

/-- Smaller eigenvalue when A is symmetric (closed form). -/
def eigLo (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (A 0 0 + A 1 1 - eigDisc A) / 2

/-- The square of the discriminant root is the discriminant `(a - d)^2 + 4 b^2` itself, because the
radicand is nonnegative (a sum of squares). Used to verify both eigenvalue formulas. -/
theorem eigDisc_sq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    eigDisc A ^ 2 = (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- `eigHi A` is a root of the characteristic polynomial: `det (A - t I) = 0` for `t = eigHi A`, when A is
symmetric, so it is an eigenvalue. It exceeds `eigLo A` by the nonnegative discriminant root, so it is
the greater of the two roots (equal when the discriminant is 0). -/
theorem det_sub_eigHi (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : Sym2 A) :
    (A - eigHi A • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  -- the determinant of [[a - t, b], [c, d - t]] is (a - t)(d - t) - b c, here with t = eigHi A
  rw [Matrix.det_fin_two]
  have hA' : A 0 1 = A 1 0 := hA
  -- substituting t = (a + d + D)/2 turns the determinant into (D^2 - (a - d)^2)/4 - b c
  simp [eigHi]
  -- this equals (D^2 - (a - d)^2 - 4 b^2)/4 + b (b - c); the first term vanishes by `eigDisc_sq`
  -- and the second by symmetry (c = b); `linear_combination` checks this decomposition by ring
  linear_combination (1 / 4 : ℝ) * eigDisc_sq A + A 0 1 * hA'

/-- `eigLo A` is likewise a root of the characteristic polynomial of a symmetric A. -/
theorem det_sub_eigLo (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : Sym2 A) :
    (A - eigLo A • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  -- same computation as for `eigHi`, with t = eigLo A = (a + d - D)/2
  rw [Matrix.det_fin_two]
  have hA' : A 0 1 = A 1 0 := hA
  -- now (a - t)(d - t) = ((a - d + D)/2) ((d - a + D)/2) = (D^2 - (a - d)^2)/4 again
  simp [eigLo]
  linear_combination (1 / 4 : ℝ) * eigDisc_sq A + A 0 1 * hA'

/-- `spectral_gap` on a symmetric 2x2 matrix: the spacing of the absolute
eigenvalues: take the absolute value of each eigenvalue, then of their difference. The outer absolute
value makes the order irrelevant, so this is the larger magnitude minus the smaller, which is the second
minus the first of the absolute eigenvalues sorted ascending, as in the Python. -/
def gap2 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := |(|eigHi A| - |eigLo A|)|

/-- The registry's proposed F008 bound, two-factor instance, restricted to the
guarded normal scope: both factors and the product are symmetric. As a statement it says: for all
such 2x2 pairs, the smaller of the two gaps is at most the gap of the product. -/
def F008Claim : Prop :=
  ∀ P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ, Sym2 P₁ → Sym2 P₂ → Sym2 (P₂ * P₁) →
    min (gap2 P₁) (gap2 P₂) ≤ gap2 (P₂ * P₁)

/-- A stronger F008 variant asks that the mixed gap exceed the largest component. This strengthens
`F008Claim` (strict, and with `max` in place of `min`), same scope. -/
def F008HistoricalClaim : Prop :=
  ∀ P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ, Sym2 P₁ → Sym2 P₂ → Sym2 (P₂ * P₁) →
    max (gap2 P₁) (gap2 P₂) < gap2 (P₂ * P₁)

/-- First counterexample factor, diag(1, 2): eigenvalues 1 and 2, gap 1. -/
def f008P1 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
/-- Second counterexample factor, diag(2, 1): eigenvalues 2 and 1, gap 1. -/
def f008P2 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]

/-- The product of the two diagonal factors is 2*I: the diagonal entries multiply to 2 * 1 and 1 * 2. -/
theorem f008_mix : f008P2 * f008P1 = !![2, 0; 0, 2] := by
  simp [f008P1, f008P2]

/-- The gap of diag(1, 2) is 1: the discriminant root is sqrt(1) = 1, so the eigenvalues are 2 and 1. -/
theorem gap2_f008P1 : gap2 f008P1 = 1 := by
  simp [gap2, eigHi, eigLo, eigDisc, f008P1]
  norm_num

/-- The gap of diag(2, 1) is 1, by the same computation with the diagonal swapped. -/
theorem gap2_f008P2 : gap2 f008P2 = 1 := by
  simp [gap2, eigHi, eigLo, eigDisc, f008P2]
  norm_num

/-- The product 2*I has a repeated eigenvalue 2: the discriminant root is 0, so the gap is 0. -/
theorem gap2_f008_mix : gap2 (f008P2 * f008P1) = 0 := by
  rw [f008_mix]
  simp [gap2, eigHi, eigLo, eigDisc]

/-- Both factors and their product are symmetric, since all three are diagonal (off-diagonal entries 0).
This puts the counterexample inside the guarded scope of `F008Claim`. -/
theorem f008_sym : Sym2 f008P1 ∧ Sym2 f008P2 ∧ Sym2 (f008P2 * f008P1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Sym2, f008P1]
  · simp [Sym2, f008P2]
  · rw [f008_mix]; simp [Sym2]

/-- F008 is false: component gaps 1 and 1, composed gap 0. This theorem formalizes the refutation for two
2x2 factors (`F008Claim`); the n-factor and n x n versions are not stated here, and any universal version
that includes this case fails on the same pair. -/
theorem f008_refuted : ¬ F008Claim := by
  -- assume the claim and apply it to the explicit pair, whose hypotheses `f008_sym` supplies
  intro h
  have := h f008P1 f008P2 f008_sym.1 f008_sym.2.1 f008_sym.2.2
  rw [gap2_f008P1, gap2_f008P2, gap2_f008_mix] at this
  -- min 1 1 = 1, and 1 <= 0 is false, which closes the goal
  norm_num at this

/-- The same pair refutes the stronger variant since max 1 1 < 0 is false. -/
theorem f008_historical_refuted : ¬ F008HistoricalClaim := by
  intro h
  have := h f008P1 f008P2 f008_sym.1 f008_sym.2.1 f008_sym.2.2
  rw [gap2_f008P1, gap2_f008P2, gap2_f008_mix] at this
  norm_num at this

/-! ## 2. META_FTC_I and META_FTC_II (registry citation: Grossman 1981, section 2.13)

The registry describes the meta-integral through sums `f(a_i) * meta_measure_u`; Lean defines it as
the oriented Lebesgue integral `int_r^s u f` of `u * f`, and the meta-change (META_CHANGE_ARGUMENT) as
the oriented Lebesgue integral `int_r^s v f'` of `v * deriv f`. Reversing the endpoints reverses the sign.
For continuous u and f, the integral should agree with the limit of tagged sums in which each value of
f is multiplied by the integral of u over its subinterval; that agreement is not proved here, and the
definitions below allow arbitrary real-valued functions, where the two can differ.

The section number is the registry's citation; we did not open [Gro1981] and have not checked it. -/

/-- The registry's meta-integral of f over [r, s] with input weight u: the oriented Lebesgue integral of
`u * f`. Mathlib returns 0 when `u * f` is not interval-integrable. -/
def metaIntegral (u f : ℝ → ℝ) (r s : ℝ) : ℝ := ∫ x in r..s, u x * f x

/-- The registry's meta-change of f over [r, s] with output weight v: the oriented Lebesgue integral of
`v * deriv f`. `deriv f` is 0 where f is not differentiable, and the integral is 0 when the integrand is
not interval-integrable. -/
def metaChange (v f : ℝ → ℝ) (r s : ℝ) : ℝ := ∫ x in r..s, v x * deriv f x

/-- META_FTC_I: meta-differentiating the meta-integral returns `v * f`, not f,
at every interior point. Hypotheses: u continuous and positive (the weight
domain; v needs nothing), f continuous on [r, s]. Why: `g = u * f` is continuous on [r, s], so it is
integrable from r to x and continuous and strongly measurable near the interior point x. The classical
FTC then gives the ordinary derivative `u(x) f(x)` of the integral, and the factor `v(x)/u(x)` of the
meta-derivative cancels `u(x)`, leaving `v(x) f(x)`. -/
theorem meta_ftc_I {u v f : ℝ → ℝ} {r s x : ℝ} (hu : Continuous u)
    (hupos : ∀ y, 0 < u y) (hf : ContinuousOn f (Icc r s)) (hx : x ∈ Ioo r s) :
    metaDeriv u v (fun t => metaIntegral u f r t) x = v x * f x := by
  -- u f is continuous on [r, s], as a product of continuous functions
  have hc : ContinuousOn (fun t => u t * f t) (Icc r s) := hu.continuousOn.mul hf
  -- so u f is integrable on [r, x]: continuous on a compact interval inside [r, s]
  have hint : IntervalIntegrable (fun t => u t * f t) volume r x := by
    apply ContinuousOn.intervalIntegrable
    apply hc.mono
    rw [uIcc_of_le hx.1.le]
    exact Icc_subset_Icc_right hx.2.le
  -- x is interior to [r, s], so [r, s] is a neighbourhood of x and u f is continuous AT x
  have hcat : ContinuousAt (fun t => u t * f t) x :=
    hc.continuousAt (Icc_mem_nhds hx.1 hx.2)
  -- the FTC lemma needs strong measurability near x; continuity on (r, s), which contains x, supplies it
  have hmeas : StronglyMeasurableAtFilter (fun t => u t * f t) (nhds x) volume :=
    (hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
  -- classical FTC: the integral of u f from r up to t has derivative u(x) f(x) at t = x
  have hd := intervalIntegral.integral_hasDerivAt_right hint hmeas hcat
  -- u x /= 0, needed to cancel u in the quotient v/u
  have hu0 : u x ≠ 0 := (hupos x).ne'
  -- the meta-derivative is (v x / u x) times the ordinary derivative of the meta-integral,
  -- which is u x * f x by the FTC step; then (v x / u x) * (u x * f x) = v x * f x
  unfold metaDeriv metaIntegral
  rw [hd.deriv]
  field_simp

/-- META_FTC_II: the meta-integral of the meta-derivative is the meta-change.
With the registry's integral form of the meta-change this is a pointwise
identity; it needs only u /= 0 (no smoothness: both sides use the same
`deriv h`). The hypothesis is stated as positivity of u but only `u x /= 0` is used. The identity
`u x * ((v x / u x) * deriv h x) = v x * deriv h x` needs no differentiability or integrability of h (it
holds for Mathlib's totalized `deriv` and integral). See `metaChange_one` for the endpoint formula with
unit output weight. -/
theorem meta_ftc_II {u v h : ℝ → ℝ} (r s : ℝ) (hupos : ∀ y, 0 < u y) :
    metaIntegral u (metaDeriv u v h) r s = metaChange v h r s := by
  -- expand the definitions; both sides are oriented integrals from r to s, so it suffices that
  -- the integrands agree
  unfold metaIntegral metaChange metaDeriv
  congr 1
  funext x
  -- u x /= 0, so u x * ((v x / u x) * deriv h x) simplifies to v x * deriv h x
  have hu0 : u x ≠ 0 := (hupos x).ne'
  field_simp

/-- With unit output weight the classical FTC gives `metaChange = h s - h r`. It assumes h is
differentiable at every point of the closed interval between r and s (either order), endpoints included,
and that `deriv h` is interval-integrable. This is where the analytic content of META_FTC_II sits: the
second fundamental theorem of calculus, `int h' = h(s) - h(r)`. -/
theorem metaChange_one {h : ℝ → ℝ} {r s : ℝ}
    (hd : ∀ x ∈ uIcc r s, DifferentiableAt ℝ h x)
    (hint : IntervalIntegrable (deriv h) volume r s) :
    metaChange (fun _ => 1) h r s = h s - h r := by
  unfold metaChange
  simp only [one_mul]
  exact intervalIntegral.integral_deriv_eq_sub hd hint

/-! ## 3. LANE_EMDEN_N5_REGULAR

`theta'' + 2 theta' / xi + theta^5 = 0` with `theta(xi) = (1 + xi^2/3)^(-1/2)`.
Key step: `theta' = -(xi/3) theta^3`, and `theta^2 (1 + xi^2/3) = 1`.

This is the Lane-Emden equation with index n = 5. The explicit solution below, with `theta(0) = 1` and
`theta'(0) = 0`, is classical [Mach2012, Eq. (3)], [WikiLE2026]. Here it is checked by direct
substitution: differentiate twice, insert, and use the constraint. The equation has the factor `1/xi`, so
it is stated for xi /= 0. Away from 0, `theta'(xi)/xi = -(1/3) theta(xi)^3`, which tends to `-1/3` as xi
tends to 0, so the singular term is removable; Lean proves the derivative formula and leaves that limit
unstated. -/

/-- The regular n = 5 solution `1/sqrt(1 + xi^2/3)`, written with `⁻¹`. -/
def laneEmdenN5 (ξ : ℝ) : ℝ := (Real.sqrt (1 + ξ ^ 2 / 3))⁻¹

/-- The solution is positive everywhere: the square root of `1 + xi^2/3 > 0` is positive, as is its
inverse. -/
theorem laneEmdenN5_pos (ξ : ℝ) : 0 < laneEmdenN5 ξ :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

/-- First derivative, at every xi: `theta' = -(xi/3) theta^3`. By the chain rule on
`xi |-> (sqrt (1 + xi^2/3))^(-1)`: the inner function has derivative `2 xi/3`, the square root divides
that by `2 sqrt(...)`, and the inverse contributes `-1/(sqrt(...))^2`; the result simplifies to the
stated form. -/
theorem laneEmdenN5_hasDerivAt (ξ : ℝ) :
    HasDerivAt laneEmdenN5 (-(ξ / 3) * laneEmdenN5 ξ ^ 3) ξ := by
  -- the radicand 1 + xi^2/3 is positive (a square plus 1), so the square root is positive
  have hw : (0 : ℝ) < 1 + ξ ^ 2 / 3 := by positivity
  have hs : 0 < Real.sqrt (1 + ξ ^ 2 / 3) := Real.sqrt_pos.mpr hw
  -- the derivative of the radicand 1 + t^2/3 at t = xi is 2 xi / 3
  have hinner : HasDerivAt (fun t : ℝ => 1 + t ^ 2 / 3) (2 * ξ / 3) ξ := by
    have := ((hasDerivAt_pow 2 ξ).div_const 3).const_add 1
    convert this using 1
    norm_num
  -- chain rule through the square root (using w /= 0), then through the reciprocal (using sqrt w /= 0);
  -- positivity gives both conditions here
  have hinv := (hinner.sqrt hw.ne').inv hs.ne'
  convert hinv using 1
  simp only [laneEmdenN5]
  -- both sides are the same rational expression in s = sqrt(1 + xi^2/3), s /= 0:
  -- -(2 xi/3) / (2 s) / s^2 = -(xi/3) * (s^-1)^3
  field_simp

/-- Pointwise form of `laneEmdenN5_hasDerivAt`: `deriv theta xi = -(xi/3) theta(xi)^3`. -/
theorem laneEmdenN5_deriv_apply (ξ : ℝ) :
    deriv laneEmdenN5 ξ = -(ξ / 3) * laneEmdenN5 ξ ^ 3 :=
  (laneEmdenN5_hasDerivAt ξ).deriv

/-- Function form: `deriv theta` is the function `xi |-> -(xi/3) theta(xi)^3`. Used to differentiate it
again. -/
theorem laneEmdenN5_deriv :
    deriv laneEmdenN5 = fun ξ => -(ξ / 3) * laneEmdenN5 ξ ^ 3 :=
  funext laneEmdenN5_deriv_apply

/-- The constraint behind the n = 5 identity: `theta^2 (1 + xi^2/3) = 1`. -/
theorem laneEmdenN5_sq_mul (ξ : ℝ) : laneEmdenN5 ξ ^ 2 * (1 + ξ ^ 2 / 3) = 1 := by
  -- the radicand is positive, so sqrt(w)^2 = w
  have hw : (0 : ℝ) < 1 + ξ ^ 2 / 3 := by positivity
  -- move the square inside the reciprocal: (1/sqrt w)^2 = 1/(sqrt w ^ 2), and sqrt w ^ 2 = w as w >= 0
  simp only [laneEmdenN5, inv_pow, Real.sq_sqrt hw.le]
  -- w^-1 * w = 1 because w /= 0
  exact inv_mul_cancel₀ hw.ne'

/-- LANE_EMDEN_N5_REGULAR, the ODE: for every xi /= 0,
`theta'' + 2 theta'/xi + theta^5 = 0`. Why: with `theta' = -(xi/3) theta^3`, the second derivative is
`-(1/3) theta^3 + (xi^2/3) theta^5`, the middle term is `-(2/3) theta^3`, and the sum is
`theta^3 (theta^2 (1 + xi^2/3) - 1) = 0`. -/
theorem laneEmdenN5_ode {ξ : ℝ} (hξ : ξ ≠ 0) :
    deriv (deriv laneEmdenN5) ξ + 2 * deriv laneEmdenN5 ξ / ξ
      + laneEmdenN5 ξ ^ 5 = 0 := by
  -- second derivative by the product rule on (-(xi/3)) * theta^3, using theta' from the first step:
  -- (-1/3) theta^3 + (-(xi/3)) * (3 theta^2 * theta')
  have hd2 : HasDerivAt (deriv laneEmdenN5)
      (-(1 / 3) * laneEmdenN5 ξ ^ 3
        + -(ξ / 3) * (3 * laneEmdenN5 ξ ^ 2 * (-(ξ / 3) * laneEmdenN5 ξ ^ 3))) ξ := by
    rw [laneEmdenN5_deriv]
    have h1 : HasDerivAt (fun t : ℝ => -(t / 3)) (-(1 / 3)) ξ := by
      simpa using ((hasDerivAt_id ξ).div_const 3).neg
    convert h1.mul ((laneEmdenN5_hasDerivAt ξ).pow 3) using 1
  rw [hd2.deriv, laneEmdenN5_deriv_apply]
  -- the middle term: 2 * (-(xi/3) theta^3) / xi = -(2/3) theta^3, cancelling xi (xi /= 0)
  have hdiv : 2 * (-(ξ / 3) * laneEmdenN5 ξ ^ 3) / ξ = -(2 / 3) * laneEmdenN5 ξ ^ 3 := by
    field_simp
  rw [hdiv]
  -- what is left equals theta^3 * (theta^2 (1 + xi^2/3) - 1); `linear_combination` checks that this
  -- is the constraint `laneEmdenN5_sq_mul` times theta^3 (a ring identity)
  linear_combination laneEmdenN5 ξ ^ 3 * laneEmdenN5_sq_mul ξ

/-- Regular initial conditions: theta(0) = 1 and theta'(0) = 0. The first is `1/sqrt 1 = 1`; the second is
the derivative formula at xi = 0, where the factor `xi/3` vanishes. -/
theorem laneEmdenN5_initial : laneEmdenN5 0 = 1 ∧ deriv laneEmdenN5 0 = 0 := by
  refine ⟨by simp [laneEmdenN5], ?_⟩
  rw [laneEmdenN5_deriv_apply]
  simp

/-! ## 4. F005: the reciprocal generator alpha(x) = 1/x

The Lean chart has domain `NonzeroReal`. On this domain the reciprocal is a
bijection and its own inverse. Its derivative is `-(1/x)^2`. For
positive x the log coordinate turns it into negation. The facts are elementary (`1/(1/x) = x` for
x /= 0, the derivative of `1/t`, and `log (1/x) = - log x` for x > 0); no outside source is needed. -/

/-- Nonzero reals. -/
abbrev NonzeroReal : Type := {x : ℝ // x ≠ 0}

/-- F005: `x ↦ 1/x` as a chart on the nonzero reals; it is its own inverse. -/
def recipChart : Chart NonzeroReal NonzeroReal where
  toFun x := ⟨x.1⁻¹, inv_ne_zero x.2⟩
  invFun x := ⟨x.1⁻¹, inv_ne_zero x.2⟩
  left_inv x := Subtype.ext (inv_inv x.1)
  right_inv x := Subtype.ext (inv_inv x.1)

/-- The chart sends x to `1 / x` (as a real number). -/
theorem recipChart_apply (x : NonzeroReal) : (recipChart x).1 = 1 / x.1 := by
  simp [recipChart]

/-- The inverse chart is the chart itself: forward and inverse maps are the same function `x |-> x^-1`. -/
theorem recipChart_symm : recipChart.symm = recipChart := rfl

/-- Applying the chart twice returns x, since `(x^-1)^-1 = x`. -/
theorem recipChart_involutive (x : NonzeroReal) : recipChart (recipChart x) = x :=
  recipChart.symm_apply_apply x

/-- Injective on the generator's domain (the nonzero reals): `1/a = 1/b` forces `a = b`. -/
theorem recip_injOn : InjOn (fun x : ℝ => 1 / x) {x | x ≠ 0} := by
  intro a _ b _ h
  simpa using h

/-- On nonzero input the formula is `-(1/x) * (1/x)`. Mathlib's derivative of `x^-1` is
`-(x^2)^-1`; the two agree by field arithmetic when x /= 0. -/
theorem recip_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x) * (1 / x)) x := by
  have h := hasDerivAt_inv hx
  simp only [one_div]
  convert h using 1
  field_simp

/-- On positive reals the reciprocal is negation in the log chart: `log (1/x) = - log x`. -/
theorem logChart_recip (x : PosReal) :
    logChart ⟨x.1⁻¹, inv_pos.mpr x.2⟩ = -logChart x := by
  change Real.log x.1⁻¹ = -Real.log x.1
  exact Real.log_inv x.1

/-! ## 5. Kramers-Wannier dual coupling

`sinh(2K) sinh(2K*) = 1`. For K > 0, K* is the unique positive solution; on the positive reals the dual
map is an involution whose only fixed point is `K_c = log(1 + sqrt 2)/2`. (Lean's `kwDual` is defined
on all reals and is odd, so it also fixes 0 and `-K_c`; the theorems characterizing self-duality for a
variable K are stated for K > 0.) The proof concerns the duality map.
The separate numerical check in section 8 of the companion project's
HONEST-STATUS concerns a free-energy relation.

The relation and the self-dual point are the standard Kramers-Wannier results for the square-lattice
Ising model [MITOCW2014, Sect. VI.D], [WikiKW2026]. This section proves only the algebra of the relation.
It does not prove that the relation relates the free energies at K and K*, nor the physical step that
the phase transition sits at the self-dual point. [MITOCW2014] use free-energy duality to argue that the
dual of a singular coupling is singular, so a single singular coupling must be self-dual; Lean verifies
only the coupling relation and its positive fixed point. -/

/-- The dual coupling `K* = arsinh(1/sinh(2K))/2`, where `arsinh` is the inverse of `sinh`. For K > 0 this
is the positive dual coupling. At K = 0 the Lean definition gives 0 (as `1/0 = 0`), and the product in
the duality relation is then 0. -/
def kwDual (K : ℝ) : ℝ := Real.arsinh (1 / Real.sinh (2 * K)) / 2

/-- The duality relation holds for every K > 0: `sinh(2K) sinh(2K*) = 1`. Since `sinh (arsinh y) = y`,
the second factor is `1 / sinh(2K)`, and `sinh(2K) > 0` lets it cancel. -/
theorem kwDual_spec {K : ℝ} (hK : 0 < K) :
    Real.sinh (2 * K) * Real.sinh (2 * kwDual K) = 1 := by
  -- sinh(2K) > 0 for K > 0, so it is nonzero and 1/sinh(2K) is a genuine reciprocal
  have hs : 0 < Real.sinh (2 * K) := Real.sinh_pos_iff.mpr (by linarith)
  -- 2 K* is exactly arsinh (1/sinh(2K)), the factor 2 cancelling the /2 in the definition
  have h2 : 2 * kwDual K = Real.arsinh (1 / Real.sinh (2 * K)) := by
    unfold kwDual; ring
  -- sinh (arsinh y) = y, so the product is sinh(2K) * (1/sinh(2K)) = 1
  rw [h2, Real.sinh_arsinh]
  field_simp

/-- K* is positive when K is: `1/sinh(2K) > 0` and `arsinh` is positive on positive inputs. -/
theorem kwDual_pos {K : ℝ} (hK : 0 < K) : 0 < kwDual K := by
  have hs : 0 < Real.sinh (2 * K) := Real.sinh_pos_iff.mpr (by linarith)
  unfold kwDual
  have : 0 < Real.arsinh (1 / Real.sinh (2 * K)) :=
    Real.arsinh_pos_iff.mpr (by positivity)
  linarith

/-- K* is the only coupling satisfying the duality relation: if `sinh(2K) sinh(2L) = 1` with K > 0, then
`L = K*`. Both `sinh(2L)` and `sinh(2K*)` equal `1/sinh(2K)`, and `sinh` is injective (strictly
increasing). -/
theorem kwDual_unique {K L : ℝ} (hK : 0 < K)
    (h : Real.sinh (2 * K) * Real.sinh (2 * L) = 1) : L = kwDual K := by
  -- sinh(2K) /= 0, so it can be cancelled from a product
  have hs : Real.sinh (2 * K) ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
  have hspec := kwDual_spec hK
  -- two products sinh(2K) * x equal to 1 force the two x to be equal
  have heq : Real.sinh (2 * L) = Real.sinh (2 * kwDual K) := by
    apply mul_left_cancel₀ hs
    rw [h, hspec]
  -- sinh is injective, so 2L = 2K*, hence L = K*
  have := Real.sinh_injective heq
  linarith

/-- The dual map is an involution on K > 0: `K**  = K`. K* is positive and the relation is symmetric in
its two arguments, so K is a solution of the relation with K*, hence equals the dual of K* by uniqueness. -/
theorem kwDual_kwDual {K : ℝ} (hK : 0 < K) : kwDual (kwDual K) = K :=
  (kwDual_unique (kwDual_pos hK) (by rw [mul_comm]; exact kwDual_spec hK)).symm

/-- Self-duality is exactly `sinh(2K) = 1`, for K > 0. If K* = K the relation reads `sinh(2K)^2 = 1`, and
`sinh(2K) > 0` gives `sinh(2K) = 1`; conversely `sinh(2K) = 1` makes K a solution of its own relation, so
K = K* by uniqueness. -/
theorem kwDual_eq_self_iff {K : ℝ} (hK : 0 < K) :
    kwDual K = K ↔ Real.sinh (2 * K) = 1 := by
  -- sinh(2K) > 0 for K > 0
  have hs : 0 < Real.sinh (2 * K) := Real.sinh_pos_iff.mpr (by linarith)
  constructor
  · intro hd
    -- if K* = K the duality relation becomes sinh(2K) * sinh(2K) = 1
    have h := kwDual_spec hK
    rw [hd] at h
    -- s * s = 1 with s > 0 forces s = 1: (s - 1)(s + 1) = 0 and s + 1 > 0
    nlinarith
  · intro h1
    -- sinh(2K) = 1 makes K its own partner, so uniqueness gives K = K*
    exact (kwDual_unique hK (by rw [h1]; norm_num)).symm

/-- Self-dual coupling `log(1 + sqrt 2)/2`. For the square-lattice Ising model
with uniform isotropic nearest-neighbor ferromagnetic interactions and zero field,
the critical coupling in the thermodynamic limit has this value [MITOCW2014,
Sect. VI.D]. The result `kwDual_eq_self_iff_critical` proves uniqueness of the
positive fixed point of the scalar duality map. -/
def kwCritical : ℝ := Real.log (1 + Real.sqrt 2) / 2

/-- The self-dual coupling is positive. -/
theorem kwCritical_pos : 0 < kwCritical := by
  unfold kwCritical
  -- 1 + sqrt 2 > 1 because sqrt 2 > 0, so its log is positive
  have : 0 < Real.log (1 + Real.sqrt 2) :=
    Real.log_pos (by have := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num); linarith)
  linarith

/-- `sinh(2 K_c) = 1`: `2 K_c = log(1 + sqrt 2) = arsinh 1`, since `arsinh 1 = log(1 + sqrt(1 + 1^2))`,
and `sinh (arsinh 1) = 1`. -/
theorem sinh_two_kwCritical : Real.sinh (2 * kwCritical) = 1 := by
  have h : 2 * kwCritical = Real.arsinh 1 := by
    unfold kwCritical
    rw [Real.arsinh]
    norm_num
    ring
  rw [h, Real.sinh_arsinh]

/-- `K_c` is a fixed point of the dual map: it is positive and `sinh(2 K_c) = 1`. -/
theorem kwDual_kwCritical : kwDual kwCritical = kwCritical :=
  (kwDual_eq_self_iff kwCritical_pos).mpr sinh_two_kwCritical

/-- K_c is the only positive self-dual coupling. By `kwDual_eq_self_iff`, self-duality means
`sinh(2K) = 1 = sinh(2 K_c)`, and `sinh` is injective, so `K = K_c`. -/
theorem kwDual_eq_self_iff_critical {K : ℝ} (hK : 0 < K) :
    kwDual K = K ↔ K = kwCritical := by
  rw [kwDual_eq_self_iff hK]
  constructor
  · intro h
    -- sinh(2K) = 1 = sinh(2 K_c), so 2K = 2 K_c by injectivity of sinh
    have := Real.sinh_injective (h.trans sinh_two_kwCritical.symm)
    linarith
  · rintro rfl
    exact sinh_two_kwCritical

end GCC
