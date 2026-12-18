/-
# Lane C5: the eight owner-resolved registry entries (2026-11-22)

Lean counterparts of the eight entries of meta-calculus-portfolio
docs/FORMULA_CLAIMS.json that the owner resolution of the Lane C triage
(private audit notes, not published,
section "Resolution") moved to PROVABLE_NOW under the rule "classify by the
narrowest precise statement the entry makes". Only those narrow statements
are proved here; the broader claim of each entry is recorded as not covered
in the docstrings and in docs/THEOREM_MAP.md section 7. ASCII only
(repository rule).

What the file proves, in plain words. Eight short results, each a narrow statement
of a registry entry:
(1) the horizon-area form of the Bekenstein-Hawking entropy is the same expression
as the r_s form of LaneC4, and equals A/4 in Planck units (pure algebra);
(2) the scale-dependent generator F006 is an odd, C1, strictly increasing bijection
of R, hence a chart in the sense of `Chart`;
(3) along a flow line, the 1+log lapse equation plus the ADM volume equation give
`alpha - log gamma` constant;
(4) algebra of the flat Friedmann equations, ending in the deceleration parameter
`q = (rho_m/2 + rho_r - rho_vac)/(rho_m + rho_r + rho_vac)`;
(5) finite-matrix facts about row-stochastic matrices: closure under products,
eigenvalues of modulus at most 1, and the power-law form of eigenmode decay;
(6) the affine change of variables behind the triangle normalization 18/(L1 L2 L3);
(7) the Lane-Emden equation from radial hydrostatic equilibrium of a polytrope;
(8) the Czachor oscillator levels `f^-1(f(alpha) f(beta) (2n+1))` in a transported
arithmetic, with equal spacing in chart coordinates.

The idea of each argument. The entropy and Friedmann parts (1), (4) rearrange scalar
expressions. The triangle part (6) evaluates an affine map and its determinants. The oscillator
part (8) uses the chart's inverse identities, then real-power laws for the positive-base
example. (2) uses calculus on R: the derivative of the
branch for x >= 0 is computed by the product and chain rules, the odd extension is
differentiable at 0 because both one-sided derivatives agree, a positive derivative
gives strict monotonicity (mean value theorem), and growth at both ends plus
continuity gives surjectivity (intermediate value theorem). (3) differentiates the
combination `alpha - log gamma` and shows the derivative is 0, so it is constant.
(5) is the maximum-modulus argument: choose a largest-modulus coordinate of the eigenvector
and use the corresponding matrix row. (7) eliminates the enclosed mass m between the
two equilibrium equations and then rescales the radius.

How the routes compare with published ones. The references below support specific formulas
and arguments used in this file. For (7) both [Poly2011] and the Lean proof solve hydrostatic
balance for the enclosed mass and differentiate; [Poly2011] substitutes the polytropic law after
combining the two equations into one Poisson-type equation, while Lean substitutes it while
solving for the mass. A variant of order.
For (3), for the `N = 2` case [Alc2003] integrates to `alpha = h + log gamma`, with `h`
constant in time and allowed to vary in space; Lean follows one flow line and proves
`alpha(t) - log gamma(t) = alpha(0) - log gamma(0)` for every `t`. For (5) the bound is
Lemma 12.1(i) of [LPW2017], whose proof the book
leaves as Exercise 12.1; the hint there (a max-norm bound on `P f`, applied to an
eigenfunction) is the same argument as ours. For (8) the level formula
is [Cz2016] Eq. (13). F006 is defined by the project registry; no published proof of its
strict increase or surjectivity is cited here. Scope statements above (what is not
formalized) stand.

References.
[Alc2003] M. Alcubierre, "Hyperbolic slicings of spacetime: singularity avoidance and
gauge shocks", Class. Quantum Grav. 20, 607-624, 2003, arXiv:gr-qc/0210050.
[Poly2011] Lecture notes "Polytropes" (Princeton University astrophysics course A403,
unsigned), file stamped 2011, www.astro.princeton.edu, course page A403.
[LPW2017] D. A. Levin, Y. Peres, with E. L. Wilmer, "Markov Chains and Mixing Times",
2nd edition, American Mathematical Society (year not printed in the text we read), Chapter 12.
[Cz2016] M. Czachor, "Relativity of arithmetic as a fundamental symmetry of physics",
Quantum Studies: Mathematics and Foundations 3, 123-133, 2016, arXiv:1412.8583.
[WikiBH2026] Wikipedia, "Black hole thermodynamics" (History section).
[WikiDecel2026] Wikipedia, "Deceleration parameter".
[WikiFried2026] Wikipedia, "Friedmann equations", Sect. Equations.
[WikiBary2026] Wikipedia, "Barycentric coordinate system".
-/

import GccLeanLab.LaneC4

noncomputable section

open MeasureTheory Set Filter Topology

namespace GCC

/-! ## 1. BEKENSTEIN_HAWKING_ENTROPY: the area algebra

Registry: `S_BH = k_B c^3 A / (4 G hbar) = k_B c^3 pi r_s^2 / (G hbar)`.
Narrow statement: with `A = 4 pi r_s^2` the two forms agree, and in Planck
units the entropy is `A / 4`. The entropy-area law itself is not formalized.
The formula `S = k_B A / (4 l_P^2)` is the one printed in [WikiBH2026] (History
section, attributed there to Bekenstein 1972-73 for the area proportionality and Hawking
1974 for the factor 1/4); the same page writes `S = A / 4` in geometrized units, in its
section "Interpretation of the laws". The numeric formula `S = A / 4` uses `k_B = c = G = hbar = 1`,
exactly the substitution in `bhEntropyArea_natural` below. Each result is a rewriting of one
fixed expression. -/

/-- Horizon area `A = 4 pi r_s^2`. -/
def horizonArea (G M c : Real) : Real := 4 * Real.pi * schwarzschildRadius G M c ^ 2

/-- Area form `S = k_B c^3 A / (4 G hbar)`. -/
def bhEntropyArea (kB c G hbar A : Real) : Real := kB * c ^ 3 * A / (4 * G * hbar)

/-- Planck area `l_P^2 = G hbar / c^3`. -/
def planckArea (G hbar c : Real) : Real := G * hbar / c ^ 3

/-- The area form at `A = 4 pi r_s^2` is the r_s form `bhEntropy` of LaneC4. -/
theorem bhEntropyArea_horizon (kB c G hbar M : Real) :
    bhEntropyArea kB c G hbar (horizonArea G M c) = bhEntropy kB c G hbar M := by
  unfold bhEntropyArea horizonArea bhEntropy
  -- keep r_s in both expressions: the factor 4 in A = 4 pi r_s^2 cancels the 4 in the
  -- denominator, leaving k_B c^3 pi r_s^2 / (G hbar), which `ring` checks
  ring

/-- `S = k_B A / (4 l_P^2)`. -/
theorem bhEntropyArea_planck (kB c G hbar A : Real) :
    bhEntropyArea kB c G hbar A = kB * (A / (4 * planckArea G hbar c)) := by
  unfold bhEntropyArea planckArea
  -- write division as multiplication by inverses; Lean's identity (a / b)^-1 = b / a also holds
  -- at zero because 0^-1 = 0, and then both sides are the same product, which `ring` closes
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- In units `k_B = c = G = hbar = 1`, `S = A / 4`. -/
theorem bhEntropyArea_natural (A : Real) : bhEntropyArea 1 1 1 1 A = A / 4 := by
  unfold bhEntropyArea
  ring

/-! ## 2. F006: the scale-dependent chart (monotone, C1, odd)

meta_calculus/core/generators.py `ScaleDependent`, scale l > 0:
`alpha(x; l) = x exp(-x^2/l^2) + sign(x) l exp(|x|/l) (1 - exp(-x^2/l^2))`.
Narrow statement: this is an odd, continuously differentiable, strictly
increasing bijection of R (a chart). Its physical reading as a
quantum-classical interpolation is not formalized.
Proof plan: write the generator as `p(|x|)` with sign, where `p` (`f006Pos`) is the
smooth formula for x >= 0 and the x < 0 branch is `-p(-x)`; compute `p'` and show it is
positive for nonnegative arguments. The branches `p(x)` and `-p(-x)` agree at zero and have the
same slope there, so the full generator has slope `p'(|x|) > 0` everywhere. Strict increase
gives injectivity; continuity
with limits -infinity at the left end and +infinity at the right end gives surjectivity by
the intermediate value theorem. F006 is defined by the project registry; no published proof of
its strict increase or surjectivity is cited here. -/

/-- The registry formula, with Mathlib's `Real.sign` (`sign 0 = 0`). -/
def f006 (l x : Real) : Real :=
  x * Real.exp (-x ^ 2 / l ^ 2)
    + Real.sign x * l * Real.exp (|x| / l) * (1 - Real.exp (-x ^ 2 / l ^ 2))

/-- The branch for x >= 0 (smooth on all of R). -/
def f006Pos (l x : Real) : Real :=
  x * Real.exp (-x ^ 2 / l ^ 2) + l * Real.exp (x / l) * (1 - Real.exp (-x ^ 2 / l ^ 2))

/-- Slope of the positive branch: for the registry generator on `x >= 0` the slope is `p'(x)`
with `p = f006Pos l`; for the full odd extension it is `p'(|x|)`. In terms of `t = x/l`,
`g = exp(-t^2)`, `E = exp(t)`: `g (1 - 2 t^2) + E (1 - g) + 2 t E g`. -/
def f006Slope (l x : Real) : Real :=
  Real.exp (-x ^ 2 / l ^ 2) * (1 - 2 * (x / l) ^ 2)
    + Real.exp (x / l) * (1 - Real.exp (-x ^ 2 / l ^ 2))
    + 2 * (x / l) * Real.exp (x / l) * Real.exp (-x ^ 2 / l ^ 2)

/-- `f006Slope l x` is the derivative of `f006Pos l` at `x` (for `l` nonzero), by the product
rule and the chain rule for `exp`. -/
theorem f006Pos_hasDerivAt {l : Real} (hl : Ne l 0) (x : Real) :
    HasDerivAt (f006Pos l) (f006Slope l x) x := by
  -- derivative of the exponent -x^2/l^2 is -2x/l^2 (power rule, then divide by the constant l^2)
  have h1 : HasDerivAt (fun x : Real => -x ^ 2 / l ^ 2) (-(2 * x) / l ^ 2) x := by
    have := ((hasDerivAt_pow 2 x).neg).div_const (l ^ 2)
    convert this using 1
    push_cast
    ring
  -- chain rule: d/dx exp(u) = exp(u) u', for u the exponent above; and for exp(x/l), the factor 1/l
  have hg := h1.exp
  have he : HasDerivAt (fun x => Real.exp (x / l)) (Real.exp (x / l) * (1 / l)) x :=
    ((hasDerivAt_id' x).div_const l).exp
  -- product rule on `x * g` and on `l * E * (1 - g)`, then the sum rule; this is the derivative
  -- of f006Pos as a raw expression. The two `generalize` lines name g and E so that
  -- `field_simp; ring` only has to check that this raw expression equals `f006Slope`
  -- (an identity in g, E, x, l, with l nonzero for the divisions)
  have h := ((hasDerivAt_id' x).mul hg).add
    ((he.const_mul l).mul ((hasDerivAt_const x (1 : Real)).sub hg))
  convert h using 1
  unfold f006Slope
  simp only [Pi.sub_apply]
  generalize Real.exp (-x ^ 2 / l ^ 2) = g
  generalize Real.exp (x / l) = E
  field_simp
  ring

/-- For `x >= 0` the registry formula equals the smooth branch: for `x > 0` `sign x = 1` and
`|x| = x`, and at `x = 0` both sides are 0. -/
theorem f006_of_nonneg (l : Real) {x : Real} (hx : 0 <= x) : f006 l x = f006Pos l x := by
  rcases hx.lt_or_eq with h | h
  next =>
    unfold f006 f006Pos
    rw [Real.sign_of_pos h, abs_of_pos h]
    ring
  next =>
    subst h
    simp [f006, f006Pos]

/-- For `x <= 0` the registry formula is minus the smooth branch evaluated at `-x` (oddness):
for `x < 0`, `sign x = -1`, `|x| = -x` and `(-x)^2 = x^2`; at `x = 0` both sides are 0. -/
theorem f006_of_nonpos (l : Real) {x : Real} (hx : x <= 0) :
    f006 l x = -f006Pos l (-x) := by
  rcases hx.lt_or_eq with h | h
  next =>
    unfold f006 f006Pos
    rw [Real.sign_of_neg h, abs_of_neg h, neg_sq]
    ring
  next =>
    subst h
    simp [f006, f006Pos]

/-- Oddness. -/
theorem f006_neg (l x : Real) : f006 l (-x) = -f006 l x := by
  unfold f006
  rw [Real.sign_neg, abs_neg, neg_sq]
  ring

/-- The chart sends 0 to 0 (`sign 0 = 0` and `x = 0`). -/
theorem f006_zero (l : Real) : f006 l 0 = 0 := by simp [f006]

/-- For `x >= 0` and `l > 0` the slope is positive, by the bound `exp(t) >= 1 + t`. With
`t = x/l >= 0`, `g = exp(-t^2)` in (0, 1] and `E = exp(t)`: `E >= 1 + t` gives
`2 t g (E - 1 - t) >= 0`, i.e. `2 t g E >= 2 t g + 2 t^2 g`, so
slope `>= g + E (1 - g) + 2 t g > 0`, since `g > 0` and the other two terms are `>= 0`. -/
theorem f006Slope_pos {l x : Real} (hl : 0 < l) (hx : 0 <= x) : 0 < f006Slope l x := by
  have ht : 0 <= x / l := div_nonneg hx hl.le
  have hg : 0 < Real.exp (-x ^ 2 / l ^ 2) := Real.exp_pos _
  have hg1 : Real.exp (-x ^ 2 / l ^ 2) <= 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 <= x ^ 2 / l ^ 2 := by positivity
    linarith [neg_div (l ^ 2) (x ^ 2)]
  have hE : x / l + 1 <= Real.exp (x / l) := Real.add_one_le_exp _
  have hE0 : 0 < Real.exp (x / l) := Real.exp_pos _
  have h1 : 0 <= 2 * (x / l) * Real.exp (-x ^ 2 / l ^ 2) * (Real.exp (x / l) - (x / l + 1)) :=
    mul_nonneg (mul_nonneg (by linarith) hg.le) (by linarith)
  have h2 : 0 <= Real.exp (x / l) * (1 - Real.exp (-x ^ 2 / l ^ 2)) :=
    mul_nonneg hE0.le (by linarith)
  have h3 : 0 <= 2 * (x / l) * Real.exp (-x ^ 2 / l ^ 2) := mul_nonneg (by linarith) hg.le
  -- the three facts h1, h2, h3 are the nonnegativity of 2 t g (E - 1 - t), of E (1 - g) and of
  -- 2 t g; added to g > 0 they bound the slope below by g, so the goal is a linear
  -- consequence once the products are expanded (`nlinarith` finds this combination)
  unfold f006Slope
  nlinarith

/-- The slope is continuous in `x` (a sum of products of continuous functions of `x`). -/
theorem f006Slope_continuous (l : Real) : Continuous (f006Slope l) := by
  unfold f006Slope
  fun_prop

/-- The negative branch `x -> -p(-x)` has slope `p'(-x)`. -/
theorem f006Neg_hasDerivAt {l : Real} (hl : Ne l 0) (x : Real) :
    HasDerivAt (fun y => -f006Pos l (-y)) (f006Slope l (-x)) x := by
  -- chain rule for x -> p(-x) (inner derivative -1), then the minus sign: the derivative of
  -- -p(-x) is p'(-x)
  have h := ((f006Pos_hasDerivAt hl (-x)).comp x (hasDerivAt_neg x)).neg
  convert h using 1
  ring

/-- `alpha'(x) = p'(|x|)` at every x, including the junction x = 0. -/
theorem f006_hasDerivAt {l : Real} (hl : Ne l 0) (x : Real) :
    HasDerivAt (f006 l) (f006Slope l |x|) x := by
  -- three cases. For x < 0 and x > 0 the function agrees near x with one smooth branch, so
  -- its derivative is the branch derivative (`|x|` is the argument of the slope in both).
  -- At x = 0 we show the left and right derivatives are both `f006Slope l 0` and glue them
  rcases lt_trichotomy x 0 with h | h | h
  next =>
    rw [abs_of_neg h]
    refine (f006Neg_hasDerivAt hl x).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (Iio_mem_nhds h) (fun y hy => f006_of_nonpos l (le_of_lt hy))
  next =>
    subst h
    rw [abs_zero]
    have hR : HasDerivWithinAt (f006 l) (f006Slope l 0) (Ici 0) 0 :=
      (f006Pos_hasDerivAt hl 0).hasDerivWithinAt.congr_of_mem
        (fun y hy => f006_of_nonneg l hy) self_mem_Ici
    -- derivative from the left (x <= 0), using the odd branch -p(-x), whose slope at 0 is p'(0)
    have hL : HasDerivWithinAt (f006 l) (f006Slope l 0) (Iic 0) 0 := by
      have h0 := (f006Neg_hasDerivAt hl 0).hasDerivWithinAt (s := Iic 0)
      rw [neg_zero] at h0
      exact h0.congr_of_mem (fun y hy => f006_of_nonpos l hy) self_mem_Iic
    -- the one-sided derivatives agree, and (-inf, 0] union [0, inf) is all of R, so the
    -- two-sided derivative exists
    have hU := hL.union hR
    rw [Iic_union_Ici] at hU
    exact hasDerivWithinAt_univ.mp hU
  next =>
    rw [abs_of_pos h]
    refine (f006Pos_hasDerivAt hl x).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (Ioi_mem_nhds h) (fun y hy => f006_of_nonneg l (le_of_lt hy))

/-- The derivative function of `f006 l` is `x -> p'(|x|)`. -/
theorem f006_deriv {l : Real} (hl : Ne l 0) : deriv (f006 l) = fun x => f006Slope l |x| :=
  funext (fun x => (f006_hasDerivAt hl x).deriv)

/-- alpha(.; l) is C1 (its slope `p'(|x|)` is continuous, as a composition of the continuous
slope with the continuous absolute value). -/
theorem f006_contDiff_one {l : Real} (hl : Ne l 0) : ContDiff Real 1 (f006 l) := by
  rw [contDiff_one_iff_deriv, f006_deriv hl]
  exact And.intro (fun x => (f006_hasDerivAt hl x).differentiableAt)
    ((f006Slope_continuous l).comp continuous_abs)

/-- `alpha(.; l)` is strictly increasing for `l > 0`: its derivative `p'(|x|)` is positive
everywhere (mean value theorem, packaged as `strictMono_of_hasDerivAt_pos`). -/
theorem f006_strictMono {l : Real} (hl : 0 < l) : StrictMono (f006 l) :=
  strictMono_of_hasDerivAt_pos (fun x => f006_hasDerivAt hl.ne' x)
    (fun x => f006Slope_pos hl (abs_nonneg x))

/-- For `l > 0` and `x >= 0`, `alpha(x) >= x`. Write `g = exp(-x^2/l^2)` and `E = exp(x/l)`. Then
`alpha(x) - x = (1 - g)(l E - x)`. Both factors are nonnegative because `g <= 1` and
`E >= 1 + x/l` gives `l E >= x + l`. For a target `y >= 0` this gives the inverse bracket
`[0, y]`, since `alpha(0) = 0 <= y <= alpha(y)`. -/
theorem f006_ge_self {l x : Real} (hl : 0 < l) (hx : 0 <= x) : x <= f006 l x := by
  rw [f006_of_nonneg l hx]
  have hg1 : Real.exp (-x ^ 2 / l ^ 2) <= 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 <= x ^ 2 / l ^ 2 := by positivity
    linarith [neg_div (l ^ 2) (x ^ 2)]
  -- exp(t) >= 1 + t (convexity of exp), then multiply by l > 0 to get l E >= x + l
  have hE : x / l + 1 <= Real.exp (x / l) := Real.add_one_le_exp _
  have hlE : x + l <= l * Real.exp (x / l) := by
    have h := mul_le_mul_of_nonneg_left hE hl.le
    have hid : l * (x / l + 1) = x + l := by field_simp
    rwa [hid] at h
  have h1 : 0 <= (l * Real.exp (x / l) - (x + l)) * (1 - Real.exp (-x ^ 2 / l ^ 2)) :=
    mul_nonneg (by linarith) (by linarith)
  -- alpha(x) - x = (l E - (x + l)) (1 - g) + l (1 - g) >= 0: the first product is h1, the second
  -- term is nonnegative since l > 0 and g <= 1; `nlinarith` multiplies those two hypotheses
  unfold f006Pos
  nlinarith

/-- `alpha(.; l)` is onto R for `l > 0`: it is continuous, tends to +infinity at +infinity
(since `alpha(x) >= x` there) and to -infinity at -infinity (by oddness), so the intermediate
value theorem gives every real value. -/
theorem f006_surjective {l : Real} (hl : 0 < l) : Function.Surjective (f006 l) := by
  have hc : Continuous (f006 l) := (f006_contDiff_one hl.ne').continuous
  refine hc.surjective ?_ ?_
  next =>
    exact Filter.tendsto_atTop_mono' atTop
      ((eventually_ge_atTop 0).mono (fun x hx => f006_ge_self hl hx)) tendsto_id
  next =>
    refine Filter.tendsto_atBot_mono' atBot
      ((eventually_le_atBot 0).mono (fun x hx => ?_)) tendsto_id
    -- for x <= 0: apply `alpha(-x) >= -x` and oddness to get `alpha(x) <= x`, which tends to -infinity
    have h := f006_ge_self hl (neg_nonneg.mpr hx)
    rw [f006_neg] at h
    show f006 l x <= x
    linarith

/-- F006 as a chart R ~ R: the strictly increasing (so injective) and onto map `f006 l`, made
into an equivalence with `Equiv.ofBijective`. -/
def f006Chart (l : Real) (hl : 0 < l) : Chart Real Real :=
  Equiv.ofBijective (f006 l) (And.intro (f006_strictMono hl).injective (f006_surjective hl))

/-- Applying the chart is applying `f006 l`. -/
theorem f006Chart_apply (l : Real) (hl : 0 < l) (x : Real) : f006Chart l hl x = f006 l x := rfl

/-! ## 3. NR_1PLUSLOG_SLICING: the scalar gauge and its log-volume relation

Registry: `(d_t - L_beta) alpha = -2 K alpha`. Narrow statement: along one
flow line of `d_t - L_beta`, parametrized by t, the lapse obeys
`alpha' = -2 K alpha`; with the ADM volume evolution
`(log sqrt gamma)' = -alpha K` taken as a hypothesis, `alpha - log gamma`
is constant, so `alpha = 1 + log gamma` for `alpha = gamma = 1` at t = 0
(the name "1+log"). The Lie derivative, the 3+1 split and the derivation of
the volume equation are not formalized.
Source: in [Alc2003], Sect. II.1, Eq. (10) gives the volume evolution
`d/dt sqrt(gamma) = -alpha K sqrt(gamma)`, and Eqs. (14)-(16) give the integrated 1+log family:
for `f = N/alpha` it has `alpha = h + (N/2) log gamma` with `h` constant in time, and the Lean
hypotheses use `N = 2`. The source describes the Bona-Masso family
`(d_t - L_beta) alpha = -alpha^2 f(alpha) K`; there the relation holds for zero shift or for
the volume seen by normal observers. Here we assume `(log sqrt gamma)' = -alpha K` directly along
one flow line, and the initial values `alpha(0) = gamma(0) = 1` fix the constant: `h = 1`. -/

/-- Right-hand side of the 1+log condition. -/
def onePlusLogRHS (alpha K : Real) : Real := -2 * K * alpha

/-- Along a flow line, `alpha - log gamma` does not depend on `t`. Hypotheses: `gamma > 0`
for all `t`; `alpha' = -2 K alpha`; and `(log sqrt gamma)' = -alpha K`. Then `log gamma`
has derivative `-2 K alpha`, the same as `alpha`, so the difference has derivative 0. -/
theorem onePlusLog_invariant {alpha K gam : Real -> Real}
    (hgam : forall t, 0 < gam t)
    (halpha : forall t, HasDerivAt alpha (onePlusLogRHS (alpha t) (K t)) t)
    (hvol : forall t, HasDerivAt (fun s => Real.log (Real.sqrt (gam s))) (-(alpha t * K t)) t)
    (t : Real) :
    alpha t - Real.log (gam t) = alpha 0 - Real.log (gam 0) := by
  have hlog : forall t, HasDerivAt (fun s => Real.log (gam s)) (-2 * K t * alpha t) t := by
    intro t
    -- double the volume equation: since log gamma = 2 log sqrt gamma for gamma > 0, the derivative
    -- of log gamma is 2 * (-alpha K) = -2 K alpha
    have h := (hvol t).const_mul 2
    have hfun : (fun s => 2 * Real.log (Real.sqrt (gam s))) = fun s => Real.log (gam s) := by
      funext s
      rw [Real.log_sqrt (hgam s).le]
      ring
    rw [hfun] at h
    convert h using 1
    ring
  have hd : forall t, HasDerivAt (fun s => alpha s - Real.log (gam s)) 0 t := by
    intro t
    -- subtract the two derivatives: alpha' - (log gamma)' = -2 K alpha - (-2 K alpha) = 0
    have h := (halpha t).sub (hlog t)
    unfold onePlusLogRHS at h
    convert h using 1
    ring
  -- a differentiable function of one real variable with zero derivative is constant (mean value
  -- theorem), so the value at t equals the value at 0
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) t 0

/-- 1+log: `alpha = 1 + log gamma` from `alpha(0) = gamma(0) = 1`, under the hypotheses of
`onePlusLog_invariant`: the constant `alpha(0) - log gamma(0)` equals `1 - log 1 = 1`. -/
theorem onePlusLog_alpha {alpha K gam : Real -> Real}
    (hgam : forall t, 0 < gam t)
    (halpha : forall t, HasDerivAt alpha (onePlusLogRHS (alpha t) (K t)) t)
    (hvol : forall t, HasDerivAt (fun s => Real.log (Real.sqrt (gam s))) (-(alpha t * K t)) t)
    (ha0 : alpha 0 = 1) (hg0 : gam 0 = 1) (t : Real) :
    alpha t = 1 + Real.log (gam t) := by
  have h := onePlusLog_invariant hgam halpha hvol t
  rw [ha0, hg0, Real.log_one] at h
  linarith

/-! ## 4. COSMOLOGY_FLAT_FRW: algebra given the Friedmann equations

Registry: `H^2 = 8 pi G rho/(3 c^2)`, `Lambda = 8 pi G rho_vac / c^4`,
`q = (rho_m/2 + rho_r - rho_vac)/(rho_m + rho_r + rho_vac)` for flat FRW with
matter (w = 0), radiation (w = 1/3) and vacuum (w = -1), energy densities.
Narrow statement: these algebraic consequences, with both Friedmann
equations taken as hypotheses at one instant. Deriving the Friedmann
equations from the Einstein equations is not formalized.
Source: the Friedmann equation and acceleration equation are [WikiFried2026] Sect.
Equations; in units with `c = 1` they have the form used here after setting curvature to zero
and including the vacuum in the total density and pressure; the formula
`q = (1/2) sum Omega_i (1 + 3 w_i)` and
the matter, radiation and Lambda cases are [WikiDecel2026]. We did not find the relation
`Lambda = 8 pi G rho_vac / c^4` written on those pages, though it is the standard textbook
relation between the cosmological constant and the vacuum energy density; with
`rho_vac` an energy per unit volume, equate `Lambda c^2 / 3` with `8 pi G rho_vac / (3 c^2)`;
for `c != 0` this gives the registry's relation. -/

/-- Deceleration parameter `q = -a a'' / a'^2`. -/
def decelParam (a a1 a2 : Real) : Real := -(a * a2) / a1 ^ 2

/-- `Lambda = 8 pi G rho_vac / c^4`. -/
def cosmoLambda (G c rv : Real) : Real := 8 * Real.pi * G * rv / c ^ 4

/-- The vacuum term of the energy density is the Lambda term of the
Friedmann equation: `8 pi G rho_vac / (3 c^2)` equals `Lambda c^2 / 3`, for `c` nonzero. -/
theorem friedmann_lambda {G c : Real} (hc : Ne c 0) (rm rr rv : Real) :
    8 * Real.pi * G * (rm + rr) / (3 * c ^ 2) + cosmoLambda G c rv * c ^ 2 / 3
      = 8 * Real.pi * G * (rm + rr + rv) / (3 * c ^ 2) := by
  -- after unfolding Lambda, clear denominators (c nonzero); what remains is an identity
  unfold cosmoLambda
  field_simp

/-- Inverting the definition: `rho_vac = Lambda c^4 / (8 pi G)` (for `G`, `c` nonzero). -/
theorem vacuum_of_cosmoLambda {G c : Real} (hG : Ne G 0) (hc : Ne c 0) (rv : Real) :
    rv = cosmoLambda G c rv * c ^ 4 / (8 * Real.pi * G) := by
  unfold cosmoLambda
  have hpi : Ne Real.pi 0 := Real.pi_ne_zero
  field_simp

/-- The deceleration parameter from the two Friedmann equations with
`p = rho_r/3 - rho_vac`. The hypotheses `hF` (first equation, flat) and `hA` (acceleration
equation) are taken at one instant, with `G`, `c`, `a` and the total density nonzero; the
first equation then forces `a'/a`, hence `a'`, to be nonzero. Then
`q = -(a''/a) / (a'/a)^2 = (rm/2 + rr - rv)/(rm + rr + rv)`: indeed
`rho + 3p = rm + 2 rr - 2 rv`, and the factors `4 pi G / (3 c^2)` cancel against
`8 pi G / (3 c^2)`, leaving `(rm + 2 rr - 2 rv) / (2 (rm + rr + rv))`. Compare
[WikiDecel2026], `q = (1/2) sum Omega_i (1 + 3 w_i)`: in the flat model
`Omega_i = rho_i / (rm + rr + rv)` and `w_i = p_i / rho_i` for a nonzero component, and the
component values `0`, `1/3`, `-1` give `q = Omega_m / 2 + Omega_r - Omega_vac`. -/
theorem frw_decel {G c a a1 a2 rm rr rv : Real} (hG : Ne G 0) (hc : Ne c 0) (ha : Ne a 0)
    (hrho : Ne (rm + rr + rv) 0)
    (hF : (a1 / a) ^ 2 = 8 * Real.pi * G * (rm + rr + rv) / (3 * c ^ 2))
    (hA : a2 / a
      = -(4 * Real.pi * G / (3 * c ^ 2)) * ((rm + rr + rv) + 3 * (rr / 3 - rv))) :
    decelParam a a1 a2 = (rm / 2 + rr - rv) / (rm + rr + rv) := by
  have hpi : Ne Real.pi 0 := Real.pi_ne_zero
  -- the Hubble rate squared is nonzero: by hF it is 8 pi G (total density) / (3 c^2), a product of
  -- nonzero factors
  have hH : Ne ((a1 / a) ^ 2) 0 := by
    rw [hF]
    have : Ne (3 * c ^ 2) 0 := mul_ne_zero three_ne_zero (pow_ne_zero 2 hc)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hG) hrho) this
  -- so a' is nonzero, which is needed to divide by a'^2 in q
  have ha1 : Ne a1 0 := by
    intro h
    apply hH
    rw [h]
    simp
  -- rewrite q = -a a'' / a'^2 as -(a''/a) / (a'/a)^2 (a nonzero), then substitute hF and hA
  have hq : decelParam a a1 a2 = -(a2 / a) / (a1 / a) ^ 2 := by
    unfold decelParam
    field_simp
  -- after substitution the goal is an identity of rational functions in G, c, rm, rr, rv; clear
  -- denominators and let `ring` check it
  rw [hq, hF, hA]
  field_simp
  ring

/-- Single components: matter q = 1/2, radiation q = 1, vacuum q = -1 (the formula of
`frw_decel` with two of the three densities set to 0 and the third equal to `r`, nonzero). -/
theorem frw_decel_single (r : Real) (hr : Ne r 0) :
    (r / 2 + 0 - 0) / (r + 0 + 0) = 1 / 2 /\ (0 / 2 + r - 0) / (0 + r + 0) = 1
      /\ (0 / 2 + 0 - r) / (0 + 0 + r) = -1 := by
  -- drop the zero terms, then prove the three simplified equalities one by one
  simp only [add_zero, zero_add, sub_zero, zero_div, zero_sub]
  refine And.intro ?_ (And.intro ?_ ?_)
  next =>
    rw [div_div, div_eq_iff (mul_ne_zero two_ne_zero hr)]
    ring
  next => exact div_self hr
  next => rw [neg_div, div_self hr]

/-! ## 5. DIFFUSION_RG_HEURISTICS: finite Markov and eigenmode formulas

Registry: `P >= 0; sum_j P_ij = 1; X_n = P^n X; gap = 1 - |lambda_2(P)|;
decay_exponent = -log|lambda| / log 2`, with complex eigenpairs retained and
fixed modes requiring lambda near +1, not unit modulus alone. Narrow
statement: these finite-matrix facts. The renormalization-group reading is
not formalized.
Source: that every eigenvalue of a finite Markov transition matrix has modulus at most 1
is [LPW2017] Lemma 12.1(i), and the absolute spectral gap of Sect. 12.2 is the gap below the
largest modulus among eigenvalues other than 1. Lemma 12.1(iii) states that an irreducible,
aperiodic chain has no eigenvalue -1. The proof of Lemma 12.1 is left to the reader
(Exercise 12.1); its hint is the max-norm argument used here. `specGap lam` is the
single-eigenvalue quantity `1 - |lam|`. To obtain the absolute spectral gap under the cited
definition, choose an eigenvalue of largest modulus among those different from 1; if 1 is
simple and another eigenvalue exists, this is the second eigenvalue in modulus order. The code
does not select an eigenvalue from the spectrum. For a nonzero eigenvector, exact fixedness
requires `lam = 1`; the relative change in one step is `|lam - 1|`, since
`P v - v = (lam - 1) v`. -/

section Markov

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Row-stochastic: nonnegative entries, rows summing to 1. -/
def IsStochastic (P : Matrix n n Real) : Prop :=
  (forall i j, 0 <= P i j) /\ forall i, Finset.sum Finset.univ (fun j => P i j) = 1

omit [DecidableEq n] in
/-- Row sums of 1 give `P 1 = 1` for the all-ones vector (automatic from row normalization, as
the registry says). On a nonempty state space this vector is nonzero, so it is a right
eigenvector with eigenvalue 1. -/
theorem IsStochastic.mulVec_one {P : Matrix n n Real} (hP : IsStochastic P) :
    P.mulVec (fun _ => 1) = fun _ => 1 := by
  funext i
  simp [Matrix.mulVec, dotProduct, hP.2 i]

/-- The identity matrix is row-stochastic (entries 0 or 1, each row sums to 1). -/
theorem isStochastic_one : IsStochastic (1 : Matrix n n Real) := by
  refine And.intro (fun i j => ?_) (fun i => ?_)
  next =>
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  next =>
    simp [Matrix.one_apply]

omit [DecidableEq n] in
/-- A product of row-stochastic matrices is row-stochastic: entries are sums of products of
nonnegative numbers, and the row sum of `P Q` is `sum_k P_ik (sum_j Q_kj) = sum_k P_ik = 1`. -/
theorem IsStochastic.mul {P Q : Matrix n n Real} (hP : IsStochastic P) (hQ : IsStochastic Q) :
    IsStochastic (P * Q) := by
  refine And.intro (fun i j => ?_) (fun i => ?_)
  next =>
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hP.1 i k) (hQ.1 k j))
  next =>
    -- row sum of P Q: swap the order of the double sum, pull the constant P_ik out of the inner sum
    -- over j, use that each row of Q sums to 1, and then the row of P sums to 1
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [<- Finset.mul_sum, hQ.2, mul_one]
    exact hP.2 i

/-- Every power of a row-stochastic matrix is row-stochastic (induction, using `IsStochastic.mul`). -/
theorem IsStochastic.pow {P : Matrix n n Real} (hP : IsStochastic P) (k : Nat) :
    IsStochastic (P ^ k) := by
  induction k with
  | zero => simpa using (isStochastic_one (n := n))
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hP

/-- `X_k = P^k X`. -/
def markovIter (P : Matrix n n Real) (X : n -> Real) (k : Nat) : n -> Real :=
  (P ^ k).mulVec X

/-- One more step multiplies by `P`: `P^(k+1) X = P (P^k X)`. -/
theorem markovIter_succ (P : Matrix n n Real) (X : n -> Real) (k : Nat) :
    markovIter P X (k + 1) = P.mulVec (markovIter P X k) := by
  unfold markovIter
  rw [pow_succ', Matrix.mulVec_mulVec]

/-- Complexified matrix, so complex eigenpairs are retained. -/
def cplx (P : Matrix n n Real) : Matrix n n Complex := P.map (fun x => (x : Complex))

/-- An eigenvector of M is one of `M^k` with eigenvalue `lam^k` (induction on `k`: apply `M`
once more and use linearity of `M` on the scalar multiple `lam^k v`). -/
theorem pow_mulVec_eigen {M : Matrix n n Complex} {lam : Complex} {v : n -> Complex}
    (h : M.mulVec v = fun i => lam * v i) (k : Nat) :
    (M ^ k).mulVec v = fun i => lam ^ k * v i := by
  induction k with
  | zero => funext i; simp
  | succ k ih =>
    rw [pow_succ', <- Matrix.mulVec_mulVec, ih]
    have hlin : M.mulVec (fun i => lam ^ k * v i) = fun i => lam ^ k * M.mulVec v i := by
      funext i
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hlin, h]
    funext i
    ring

omit [DecidableEq n] in
/-- Every (complex) eigenvalue of a row-stochastic matrix has modulus <= 1. Hypotheses: `P`
is row-stochastic, `v` is a nonzero complex vector with `P v = lam v`. No irreducibility is
needed. Maximum-modulus argument: at an index `i` where `|v_i|` is largest, row `i` gives
`lam v_i = sum_j P_ij v_j`, so by the triangle inequality `|lam| |v_i| <= sum_j P_ij |v_j|
<= |v_i|` (the weights `P_ij` are nonnegative and sum to 1). Dividing by `|v_i| > 0` gives
`|lam| <= 1`. This is [LPW2017] Lemma 12.1(i). -/
theorem IsStochastic.norm_eig_le_one {P : Matrix n n Real} (hP : IsStochastic P)
    {lam : Complex} {v : n -> Complex} (hv : Ne v 0)
    (h : (cplx P).mulVec v = fun i => lam * v i) : norm lam <= 1 := by
  -- v is nonzero, so some entry is nonzero
  have hex : exists i, Ne (v i) 0 := by
    by_contra hcon
    push_neg at hcon
    exact hv (funext hcon)
  cases hex with
  | intro i0 hi0 =>
  -- choose an index i attaining the largest modulus; |v_i| >= |v_i0| > 0 since v_i0 is nonzero
  have hne : Finset.univ.Nonempty := Finset.univ_nonempty_iff.mpr (Nonempty.intro i0)
  cases Finset.exists_max_image Finset.univ (fun j => norm (v j)) hne with
  | intro i hi =>
  have hmax : forall j, norm (v j) <= norm (v i) := fun j => hi.2 j (Finset.mem_univ j)
  have hvi : 0 < norm (v i) := lt_of_lt_of_le (norm_pos_iff.mpr hi0) (hmax i0)
  have hrow := congrFun h i
  simp only [cplx, Matrix.mulVec, dotProduct, Matrix.map_apply] at hrow
  have key : norm lam * norm (v i) <= norm (v i) := by
    rw [<- norm_mul, <- hrow]
    calc norm (Finset.sum Finset.univ (fun j => (P i j : Complex) * v j))
        <= Finset.sum Finset.univ (fun j => norm ((P i j : Complex) * v j)) :=
          norm_sum_le _ _
      _ = Finset.sum Finset.univ (fun j => P i j * norm (v j)) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP.1 i j)]
      _ <= Finset.sum Finset.univ (fun j => P i j * norm (v i)) :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hmax j) (hP.1 i j))
      _ = norm (v i) := by rw [<- Finset.sum_mul, hP.2 i, one_mul]
  -- if |lam| > 1 then (|lam| - 1) |v_i| > 0, contradicting |lam| |v_i| <= |v_i|; `nlinarith`
  -- multiplies the assumption |lam| > 1 with |v_i| > 0 to find this
  nlinarith

/-- `gap = 1 - |lambda|`. -/
def specGap (lam : Complex) : Real := 1 - norm lam

omit [DecidableEq n] in
/-- For any eigenvalue `lam` of a stochastic matrix, `1 - |lam|` lies in [0, 1]: `|lam| <= 1` gives
`gap >= 0`, and `|lam| >= 0` gives `gap <= 1`. -/
theorem IsStochastic.specGap_mem {P : Matrix n n Real} (hP : IsStochastic P)
    {lam : Complex} {v : n -> Complex} (hv : Ne v 0)
    (h : (cplx P).mulVec v = fun i => lam * v i) :
    0 <= specGap lam /\ specGap lam <= 1 := by
  have := hP.norm_eig_le_one hv h
  unfold specGap
  exact And.intro (by linarith) (by linarith [norm_nonneg lam])

/-- `decay_exponent = -log|lambda| / log 2`. For `lam != 0` it is the exponent `d` with
`|lam| = 2^(-d)`; at zero the Lean definition gives 0 by the convention `log 0 = 0`. -/
def decayExp (lam : Complex) : Real := -Real.log (norm lam) / Real.log 2

/-- For `|lam| <= 1` the exponent is nonnegative (`log |lam| <= 0` for `0 < |lam| <= 1`, Lean
sets `log 0 = 0`, and `log 2 > 0`). -/
theorem decayExp_nonneg {lam : Complex} (h : norm lam <= 1) : 0 <= decayExp lam :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) h))
    (Real.log_pos one_lt_two).le

/-- The exponent is a power law in the scale `2^k`: `|lam|^k = (2^k)^(-d)`, for `lam` nonzero
(so `|lam| > 0` and exponentiation undoes its logarithm). -/
theorem norm_pow_eq_decay {lam : Complex} (hlam : Ne lam 0) (k : Nat) :
    norm lam ^ k = ((2 : Real) ^ k) ^ (-decayExp lam) := by
  have h2 : (0 : Real) < 2 ^ k := by positivity
  have hl : 0 < norm lam := norm_pos_iff.mpr hlam
  have hlog2 : Ne (Real.log 2) 0 := (Real.log_pos one_lt_two).ne'
  -- write the real power as exp(log(2^k) * (-d)) and log(2^k) = k log 2; the exponent becomes
  -- k log |lam| = log(|lam|^k), and exp undoes log for the positive number |lam|^k
  rw [Real.rpow_def_of_pos h2, Real.log_pow, decayExp]
  rw [show (k : Real) * Real.log 2 * -(-Real.log (norm lam) / Real.log 2)
      = Real.log (norm lam ^ k) by rw [Real.log_pow]; field_simp]
  rw [Real.exp_log (pow_pos hl k)]

/-- Eigenmode amplitude after k steps. If `P v = lam v` and `lam != 0`, then `P^k v = lam^k v`;
taking moduli gives `|(P^k v)_i| = (2^k)^(-d) |v_i|` with `d = decayExp lam`. Nonzero entries
decay when `|lam| < 1`, keep their amplitude when `|lam| = 1` and grow when `|lam| > 1`. -/
theorem eigenmode_decay {P : Matrix n n Real} {lam : Complex} {v : n -> Complex}
    (hlam : Ne lam 0) (h : (cplx P).mulVec v = fun i => lam * v i) (k : Nat) (i : n) :
    norm (((cplx P) ^ k).mulVec v i) = ((2 : Real) ^ k) ^ (-decayExp lam) * norm (v i) := by
  rw [pow_mulVec_eigen h k, norm_mul, norm_pow, norm_pow_eq_decay hlam k]

end Markov

/-- The flip chain `[[0, 1], [1, 0]]`: from each state go to the other one with probability 1. -/
def flipP : Matrix (Fin 2) (Fin 2) Real := !![0, 1; 1, 0]

/-- The flip chain is row-stochastic (entries 0 and 1, each row has a single 1). -/
theorem flipP_isStochastic : IsStochastic flipP := by
  refine And.intro (fun i j => ?_) (fun i => ?_)
  next => fin_cases i <;> fin_cases j <;> simp [flipP]
  next => fin_cases i <;> simp [flipP, Fin.sum_univ_two]

/-- Unit modulus alone is not a fixed mode: the flip chain has eigenvalue -1
(eigenvector (1, -1)), modulus 1, yet the mode changes sign each step. The four
conjuncts: the eigen-equation holds, `|-1| = 1`, `-1 != 1`, and one step does not
return the vector (`-v != v`). The flip chain is irreducible and has period two; Lemma 12.1(iii)
of [LPW2017] rules out -1 only when both irreducibility and aperiodicity hold. -/
theorem flip_unit_modulus_not_fixed :
    (cplx flipP).mulVec ![1, -1] = (fun i => (-1 : Complex) * ![1, -1] i)
      /\ norm (-1 : Complex) = 1 /\ Ne (-1 : Complex) 1
      /\ Ne ((cplx flipP).mulVec ![1, -1]) ![1, -1] := by
  -- the matrix swaps the two entries, so it sends (1, -1) to (-1, 1) = -1 times (1, -1)
  have hmv : (cplx flipP).mulVec ![(1 : Complex), -1] = fun i => (-1 : Complex) * ![1, -1] i := by
    funext i
    fin_cases i <;> simp [cplx, flipP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine And.intro hmv (And.intro (by simp) (And.intro (by norm_num) ?_))
  -- if the image equalled (1, -1), its entry 0 would give -1 = 1, which is false
  rw [hmv]
  intro h
  have h0 := congrFun h 0
  norm_num at h0

/-! ## 6. TRIANGLE_CANONICAL_NORMALIZATION: affine substitution and determinant

Registry: `Omega = 18 dx^dy / (L1 L2 L3)`, `L1 = y - 2x + 2`, `L2 = y + x + 2`,
`L3 = -2y + x + 2`. Narrow statement: `L1 + L2 + L3 = 6`, so `b_i = L_i / 6`
are barycentric coordinates of the triangle with vertices (-2, 0), (2, 2),
(0, -2); the substitution `(x, y) -> (b1, b2)` is affine with Jacobian
determinant -1/12 (inverse Jacobian -12, an independent barycentric check),
and `|det| / (b1 b2 b3) = 18 / (L1 L2 L3)`: in the triangle interior, where all three `b_i` are
positive. For a density, an affine change of variables multiplies the coefficient by the absolute
determinant, here `1/12`, which gives `18/(L1 L2 L3)`; an oriented differential form would use the
signed determinant `-1/12`. Lean proves the algebraic identity for all real `x, y` with its division
convention. Differential forms,
orientation and the canonical-form theorem are not formalized.
Source: barycentric coordinates sum to 1 and give a point as a weighted average of the
vertices, and the conversion described in [WikiBary2026] solves a two-by-two linear system,
and its conversion discussion gives the determinant of the vertex-based system as twice the
signed triangle area. Here the columns of the inverse linear map are `V1 - V3` and `V2 - V3`, so its
determinant is -12, and the forward determinant is its reciprocal, -1/12. The coefficient 18 is
the registry's normalization. -/

/-- `L1 = y - 2x + 2` vanishes on the side through (2, 2) and (0, -2). -/
def triL1 (x y : Real) : Real := y - 2 * x + 2
/-- `L2 = y + x + 2`, vanishing on the side through (-2, 0) and (0, -2). -/
def triL2 (x y : Real) : Real := y + x + 2
/-- `L3 = -2y + x + 2`, vanishing on the side through (-2, 0) and (2, 2). -/
def triL3 (x y : Real) : Real := -2 * y + x + 2

/-- The three forms add up to the constant 6, so `L_i / 6` sum to 1; `tri_reconstruct` below
shows these are the barycentric weights for the stated vertices. -/
theorem tri_sum (x y : Real) : triL1 x y + triL2 x y + triL3 x y = 6 := by
  unfold triL1 triL2 triL3
  ring

/-- Each `L_i` vanishes at the two other vertices and is 6 at its own. -/
theorem tri_vertices :
    (triL1 (-2) 0 = 6 /\ triL2 (-2) 0 = 0 /\ triL3 (-2) 0 = 0)
    /\ (triL1 2 2 = 0 /\ triL2 2 2 = 6 /\ triL3 2 2 = 0)
    /\ (triL1 0 (-2) = 0 /\ triL2 0 (-2) = 0 /\ triL3 0 (-2) = 6) := by
  unfold triL1 triL2 triL3
  norm_num

/-- Barycentric reconstruction `(x, y) = b1 V1 + b2 V2 + b3 V3` with `b_i = L_i / 6` and the
vertices `V1 = (-2, 0)`, `V2 = (2, 2)`, `V3 = (0, -2)`: both coordinates are polynomial
identities in `x, y`. -/
theorem tri_reconstruct (x y : Real) :
    triL1 x y / 6 * (-2) + triL2 x y / 6 * 2 + triL3 x y / 6 * 0 = x
    /\ triL1 x y / 6 * 0 + triL2 x y / 6 * 2 + triL3 x y / 6 * (-2) = y := by
  unfold triL1 triL2 triL3
  constructor <;> ring

/-- Linear part of `(x, y) -> (L1/6, L2/6)`. -/
def triJac : Matrix (Fin 2) (Fin 2) Real := !![-2 / 6, 1 / 6; 1 / 6, 1 / 6]

/-- Linear part of the inverse `(b1, b2) -> (x, y)` with `b3 = 1 - b1 - b2`. -/
def triJacInv : Matrix (Fin 2) (Fin 2) Real := !![-2, 2; 2, 4]

/-- `(b1, b2) = J (x, y) + (1/3, 1/3)`: the substitution is affine with linear part `J`. -/
theorem tri_affine (x y : Real) :
    ![triL1 x y / 6, triL2 x y / 6] = triJac.mulVec ![x, y] + ![1 / 3, 1 / 3] := by
  funext i
  fin_cases i <;> simp [triJac, triL1, triL2] <;> ring

/-- The inverse substitution, `(x, y) = J^-1 (b1, b2) + (0, -2)` (eliminating `b3 = 1 - b1 - b2`). -/
theorem tri_affine_inv (x y : Real) :
    ![x, y] = triJacInv.mulVec ![triL1 x y / 6, triL2 x y / 6] + ![0, -2] := by
  funext i
  fin_cases i <;> simp [triJacInv, triL1, triL2] <;> ring

/-- `det J = (-2)(1) / 36 - (1)(1) / 36 = -1/12`. -/
theorem triJac_det : triJac.det = -1 / 12 := by
  rw [triJac, Matrix.det_fin_two_of]
  norm_num

/-- `det J^-1 = (-2)(4) - (2)(2) = -12`, the reciprocal of `det J`, as it must be. -/
theorem triJacInv_det : triJacInv.det = -12 := by
  rw [triJacInv, Matrix.det_fin_two_of]
  norm_num

/-- `J^-1 J` is the identity matrix: the two linear parts multiply to the identity. In the affine
substitutions above the translations also cancel, since `J^-1 (1/3, 1/3) + (0, -2) = (0, 0)`. -/
theorem triJacInv_mul : triJacInv * triJac = 1 := by
  rw [triJacInv, triJac]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- The normalization coefficient 18: `|det J| = 1/12` and `b1 b2 b3 = L1 L2 L3 / 216`, so
`|det J| / (b1 b2 b3) = 216 / (12 L1 L2 L3) = 18 / (L1 L2 L3)`. As a Lean statement it
also holds where a denominator is 0 (division by zero is 0 on both sides). -/
theorem tri_density (x y : Real) :
    |triJac.det| / (triL1 x y / 6 * (triL2 x y / 6) * (triL3 x y / 6))
      = 18 / (triL1 x y * triL2 x y * triL3 x y) := by
  rw [triJac_det]
  norm_num
  ring

/-! ## 7. LANE_EMDEN_EQUATION: reduction to the scalar ODE

Registry: `theta'' + 2 theta'/xi + theta^n = 0`. Narrow statement: radial
Newtonian hydrostatic equilibrium `P' = -G m rho / r^2`, `m' = 4 pi r^2 rho`
with the polytrope `rho = rho_c theta^n`, `P = K_c theta^(n+1)`
(`K_c` a positive constant) on an interval `0 < r < R` where theta > 0 reduces,
under `r = a xi` with `a^2 = (n+1) K_c / (4 pi G rho_c^2)`, to the stated ODE.
n is a real index with n > -1 (so n + 1 > 0; with `G, Kc, rho_c > 0` the ratio
`(n+1) Kc / (4 pi G rho_c^2)` is positive, and the theorem assumes `a > 0` with that square);
the powers are `Real.rpow`, taken only at theta > 0, so n = 1.5 is covered.
Existence of equilibria and the solver-behavior claims are not formalized.
Source: the equations `dP/dr = -G m rho / r^2`, `dm/dr = 4 pi r^2 rho`, the polytropic law
`P = K rho^(1+1/n)` and the substitution `rho = rho_c theta^n` (hence
`P = K rho_c^(1+1/n) theta^(n+1)`), `r = a xi` with `a^2 = (n+1) K rho_c^(1/n - 1) / (4 pi G)` and
the resulting Lane-Emden equation are in [Poly2011] (eqs. poly.1 to poly.7; the notes cite
Chandrasekhar 1939 for the theory), there for a real positive index `n` and the boundary
conditions `theta(0) = 1`, `theta'(0) = 0`. Our version works on an interval `0 < r < R`
where theta > 0, for any real `n > -1`, with no boundary conditions at the center; it
applies the same two equilibrium equations. We did not find the range `n > -1` discussed in
the sources consulted. For the source's `n > 0`, setting `Kc = K rho_c^(1 + 1/n)` gives its
scale, because `1 + 1/n - 2 = 1/n - 1`. The Lean theorem takes `Kc` as an independent positive
constant and uses the stated pressure and density laws directly, so it also admits `n = 0`. -/

/-- Equilibrium gives the ODE in r: `theta'' + 2 theta'/r + 4 pi G rho_c^2 / ((n+1) Kc)
theta^n = 0` at every `r` with `0 < r < R`. Hypotheses: `G, Kc, rho_c > 0`, `n > -1` (used
only to make `n + 1` nonzero), `theta > 0` on `0 < r < R`, where `theta1` and `theta2` are the
successive derivatives of `theta`, `rho = rho_c theta^n`, `P = Kc theta^(n+1)`, and the two
equilibrium equations. Proof: equate the two expressions for `P'`, cancel the positive `theta^n`,
solve for `m`, differentiate, and use the mass equation. -/
theorem laneEmden_radial {G Kc rhoc R n : Real}
    {theta theta1 theta2 m P rho : Real -> Real}
    (hG : 0 < G) (hK : 0 < Kc) (hrc : 0 < rhoc) (hn : -1 < n)
    (htheta : forall r, 0 < r -> r < R -> HasDerivAt theta (theta1 r) r)
    (htheta1 : forall r, 0 < r -> r < R -> HasDerivAt theta1 (theta2 r) r)
    (hpos : forall r, 0 < r -> r < R -> 0 < theta r)
    (hrho : forall r, 0 < r -> r < R -> rho r = rhoc * theta r ^ n)
    (hpoly : forall r, 0 < r -> r < R -> P r = Kc * theta r ^ (n + 1))
    (hmass : forall r, 0 < r -> r < R -> HasDerivAt m (4 * Real.pi * r ^ 2 * rho r) r)
    (hhyd : forall r, 0 < r -> r < R -> HasDerivAt P (-(G * m r * rho r) / r ^ 2) r)
    {r : Real} (hr : 0 < r) (hrR : r < R) :
    theta2 r + 2 * theta1 r / r
      + 4 * Real.pi * G * rhoc ^ 2 / ((n + 1) * Kc) * theta r ^ n = 0 := by
  have hn1 : Ne (n + 1) 0 := by intro h; linarith
  have hGr : Ne (G * rhoc) 0 := mul_ne_zero hG.ne' hrc.ne'
  -- compute P' from the pressure law (power and chain rule on Kc theta^(n+1)) and from
  -- hydrostatic equilibrium; equate them, substitute rho = rho_c theta^n and cancel the
  -- positive factor theta^n. Solving for m gives m = -(Kc (n+1) / (G rho_c)) r^2 theta'
  have hm : forall s, 0 < s -> s < R ->
      m s = -(Kc * (n + 1)) / (G * rhoc) * (s ^ 2 * theta1 s) := by
    intro s hs hsR
    have hPpoly : HasDerivAt P (Kc * (theta1 s * (n + 1) * theta s ^ n)) s := by
      have h := ((htheta s hs hsR).rpow_const (p := n + 1)
        (Or.inl (hpos s hs hsR).ne')).const_mul Kc
      rw [add_sub_cancel_right] at h
      refine h.congr_of_eventuallyEq ?_
      exact Filter.eventually_of_mem (Ioo_mem_nhds hs hsR)
        (fun y hy => hpoly y hy.1 hy.2)
    have heq := hPpoly.unique (hhyd s hs hsR)
    rw [hrho s hs hsR, eq_div_iff (pow_ne_zero 2 hs.ne')] at heq
    have htn : 0 < theta s ^ n := Real.rpow_pos_of_pos (hpos s hs hsR) n
    rw [div_mul_eq_mul_div, eq_div_iff hGr]
    refine (mul_left_inj' htn.ne').mp ?_
    linear_combination heq
  -- apply the product rule to r^2 theta1(r): its derivative is 2 r theta1 + r^2 theta2, and
  -- the prefactor of m stays constant
  have hmd : HasDerivAt m
      (-(Kc * (n + 1)) / (G * rhoc) * (2 * r * theta1 r + r ^ 2 * theta2 r)) r := by
    have h' : HasDerivAt (fun s => -(Kc * (n + 1)) / (G * rhoc) * (s ^ 2 * theta1 s))
        (-(Kc * (n + 1)) / (G * rhoc) * (2 * r * theta1 r + r ^ 2 * theta2 r)) r := by
      have h2 := ((hasDerivAt_pow 2 r).mul (htheta1 r hr hrR)).const_mul
        (-(Kc * (n + 1)) / (G * rhoc))
      convert h2 using 1
      push_cast
      ring
    refine h'.congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (Ioo_mem_nhds hr hrR) (fun y hy => hm y hy.1 hy.2)
  -- a function has one derivative: compare with m' = 4 pi r^2 rho = 4 pi r^2 rho_c theta^n
  have heq := hmd.unique (hmass r hr hrR)
  rw [hrho r hr hrR] at heq
  have hr0 : Ne r 0 := hr.ne'
  have hKc : Ne Kc 0 := hK.ne'
  -- at this radius the left side is -G rho_c / (Kc (n+1) r^2) times the difference between the
  -- two expressions for m'; they agree by heq, so the difference is zero
  calc theta2 r + 2 * theta1 r / r
        + 4 * Real.pi * G * rhoc ^ 2 / ((n + 1) * Kc) * theta r ^ n
      = -(G * rhoc) / (Kc * (n + 1) * r ^ 2)
          * (-(Kc * (n + 1)) / (G * rhoc) * (2 * r * theta1 r + r ^ 2 * theta2 r)
            - 4 * Real.pi * r ^ 2 * (rhoc * theta r ^ n)) := by
        field_simp
        ring
    _ = 0 := by rw [heq, sub_self, mul_zero]

/-- LANE_EMDEN_EQUATION: in `xi = r / a`, `Theta(xi) = theta(a xi)` satisfies
`Theta'' + 2 Theta'/xi + Theta^n = 0` with `Theta' = a theta'(a xi)`,
`Theta'' = a^2 theta''(a xi)`, for every real index n > -1. Extra hypotheses over
`laneEmden_radial`: `a > 0` with `a^2 = (n+1) Kc / (4 pi G rho_c^2)`, and `xi > 0`,
`a xi < R`. The three conclusions are the two chain-rule derivative claims and the
equation itself. -/
theorem laneEmden_equation {G Kc rhoc R a n : Real}
    {theta theta1 theta2 m P rho : Real -> Real}
    (hG : 0 < G) (hK : 0 < Kc) (hrc : 0 < rhoc) (hn : -1 < n) (ha : 0 < a)
    (hscale : a ^ 2 = (n + 1) * Kc / (4 * Real.pi * G * rhoc ^ 2))
    (htheta : forall r, 0 < r -> r < R -> HasDerivAt theta (theta1 r) r)
    (htheta1 : forall r, 0 < r -> r < R -> HasDerivAt theta1 (theta2 r) r)
    (hpos : forall r, 0 < r -> r < R -> 0 < theta r)
    (hrho : forall r, 0 < r -> r < R -> rho r = rhoc * theta r ^ n)
    (hpoly : forall r, 0 < r -> r < R -> P r = Kc * theta r ^ (n + 1))
    (hmass : forall r, 0 < r -> r < R -> HasDerivAt m (4 * Real.pi * r ^ 2 * rho r) r)
    (hhyd : forall r, 0 < r -> r < R -> HasDerivAt P (-(G * m r * rho r) / r ^ 2) r)
    {xi : Real} (hxi : 0 < xi) (hxiR : a * xi < R) :
    HasDerivAt (fun x => theta (a * x)) (a * theta1 (a * xi)) xi
    /\ HasDerivAt (fun x => a * theta1 (a * x)) (a ^ 2 * theta2 (a * xi)) xi
    /\ a ^ 2 * theta2 (a * xi) + 2 * (a * theta1 (a * xi)) / xi + theta (a * xi) ^ n = 0 := by
  have hr : 0 < a * xi := mul_pos ha hxi
  refine And.intro ?_ (And.intro ?_ ?_)
  next =>
    -- chain rule for x -> theta(a x): the derivative is theta1(a xi) times a
    have h := (htheta (a * xi) hr hxiR).comp xi ((hasDerivAt_id' xi).const_mul a)
    convert h using 1
    ring
  next =>
    -- same for theta1, then the constant factor a: the derivative is a * a * theta2(a xi) = a^2 theta2
    have h := ((htheta1 (a * xi) hr hxiR).comp xi ((hasDerivAt_id' xi).const_mul a)).const_mul a
    convert h using 1
    ring
  next =>
    have hode := laneEmden_radial hG hK hrc hn htheta htheta1 hpos hrho hpoly hmass hhyd hr hxiR
    have hpi : 0 < Real.pi := Real.pi_pos
    have hn1 : Ne (n + 1) 0 := by intro h; linarith
    -- the scale is chosen so that a^2 C = 1, where C = 4 pi G rho_c^2 / ((n+1) Kc) is the
    -- coefficient of theta^n in the radial equation
    have hc : a ^ 2 * (4 * Real.pi * G * rhoc ^ 2 / ((n + 1) * Kc)) = 1 := by
      rw [hscale]
      field_simp
    have hxa : Ne (a * xi) 0 := hr.ne'
    -- at r = a xi the desired left side is a^2 times the radial left side plus (1 - a^2 C) theta^n,
    -- where C is the radial coefficient; multiplying by a^2 turns 2 theta'/(a xi) into
    -- 2 a theta'/xi. The radial left side is zero by hode and the correction vanishes by hc
    calc a ^ 2 * theta2 (a * xi) + 2 * (a * theta1 (a * xi)) / xi + theta (a * xi) ^ n
        = a ^ 2 * (theta2 (a * xi) + 2 * theta1 (a * xi) / (a * xi)
            + 4 * Real.pi * G * rhoc ^ 2 / ((n + 1) * Kc) * theta (a * xi) ^ n)
          + (1 - a ^ 2 * (4 * Real.pi * G * rhoc ^ 2 / ((n + 1) * Kc)))
            * theta (a * xi) ^ n := by
          field_simp
          ring
      _ = 0 := by rw [hode, hc]; ring

/-! ## 8. CZACHOR_OSCILLATOR_SPECTRUM: the transported algebra

Registry: `E_{n,f} = f^-1(f(alpha) f(beta) (2n + 1))`. Narrow statement: for
a bijection `f : X ~ R` this is `(alpha (*) beta) (*) ((2_f (*) n_f) (+) 1_f)`
in Czachor's operations (`m_f = f^-1(m)`), equivalently
`alpha * beta * (2 * n + 1)` in the transported field `czachorField`
(LaneC4 section 9); consecutive levels differ by `2_f (*) alpha (*) beta`;
and for `alpha, beta > 0` and `kap < 1` the registry specialization of the positive power
chart, `p = 1/(1 - kap)`, gives the level `alpha beta (2n+1)^(1-kap)`. That
the ordinary oscillator has spectrum `(2n + 1)` (the unbounded eigenproblem)
is not formalized: the definition uses the normalized factor `2n + 1`, the usual energy
`hbar omega (n + 1/2)` divided by `hbar omega / 2`.
Source: the level formula `E_{n,f} = f^-1(f(alpha) f(beta) (2n + 1))` is [Cz2016] Eq. (13)
(Sect. IV.6), and the power-law example `f(x) = x^q`, `q > 0`, giving a level proportional
to `(2n+1)^(1/q)` is Eq. (15) there. We did not find equal spacing in chart coordinates
stated in the paper; it is our reading of Eq. (13). Czachor's `f` is a bijection from a set
onto a subset of the reals; here `Chart X Real` is the narrower case onto all of R. The last
two theorems are plain real-number identities and do not build such a bijection for the
power law. -/

section Czachor

variable {X : Type*}

/-- `E_{n,f} = f^-1(f(alpha) f(beta) (2n + 1))`. -/
def czachorEnergy (f : Chart X Real) (alpha beta : X) (k : Nat) : X :=
  f.symm (f alpha * f beta * (2 * k + 1))

/-- In chart coordinates the level is the product `f(alpha) f(beta) (2k + 1)`: apply `f` to
`f^-1` of that number (`apply_symm_apply`). -/
theorem czachorEnergy_apply (f : Chart X Real) (alpha beta : X) (k : Nat) :
    f (czachorEnergy f alpha beta k) = f alpha * f beta * (2 * k + 1) :=
  Equiv.apply_symm_apply f _

/-- The level in Czachor's operations: `gmul` multiplies in chart coordinates and `gadd` adds,
so `(alpha (*) beta) (*) ((2_f (*) k_f) (+) 1_f)` has the chart value `f(alpha) f(beta)
(2 k + 1)`. Both sides are equal after applying the injective `f`, and `simp` unfolds the
operations. -/
theorem czachorEnergy_gform (f : Chart X Real) (alpha beta : X) (k : Nat) :
    czachorEnergy f alpha beta k
      = gmul f (gmul f alpha beta) (gadd f (gmul f (f.symm 2) (f.symm k)) (f.symm 1)) := by
  apply f.injective
  simp [czachorEnergy, gmul, gadd]

/-- The same level in the transported field, whose numerals and casts are
`f^-1` of the real ones: it is `alpha * beta * (2 k + 1)` computed there. This is
`czachorEnergy_gform` read through the field structure `czachorField`. -/
theorem czachorEnergy_transported (f : Chart X Real) (alpha beta : X) (k : Nat) :
    letI := czachorField f
    czachorEnergy f alpha beta k = alpha * beta * (2 * (k : X) + 1) := by
  letI := czachorField f
  exact czachorEnergy_gform f alpha beta k

/-- Equal transported spacing: `E_(n+1) = E_n (+) (2_f (*) (alpha (*) beta))`. In chart
coordinates `f(alpha) f(beta) (2k + 3) = f(alpha) f(beta) (2k + 1) + 2 f(alpha) f(beta)`,
which `simp` unfolds and `ring` verifies. -/
theorem czachorEnergy_succ (f : Chart X Real) (alpha beta : X) (k : Nat) :
    czachorEnergy f alpha beta (k + 1)
      = gadd f (czachorEnergy f alpha beta k) (gmul f (f.symm 2) (gmul f alpha beta)) := by
  apply f.injective
  simp [czachorEnergy, gmul, gadd]
  ring

/-- In chart coordinates consecutive levels differ by `2 f(alpha) f(beta)`: subtract the two
products `f(alpha) f(beta) (2k + 3)` and `f(alpha) f(beta) (2k + 1)`. -/
theorem czachorEnergy_spacing (f : Chart X Real) (alpha beta : X) (k : Nat) :
    f (czachorEnergy f alpha beta (k + 1)) - f (czachorEnergy f alpha beta k)
      = 2 * (f alpha * f beta) := by
  rw [czachorEnergy_apply, czachorEnergy_apply]
  push_cast
  ring

end Czachor

/-- Power chart `f(x) = x^p` on (0, inf): the level is `alpha beta (2n+1)^(1/p)`. Hypotheses:
`alpha, beta > 0`, `p != 0`. For `p != 0` the map `x -> x^p` is a bijection of the positive
reals with inverse `y -> y^(1/p)`; this theorem evaluates the corresponding real-number
expression. Applying that inverse to `alpha^p beta^p (2k+1)` gives
`alpha beta (2k+1)^(1/p)` by splitting the power across the three positive factors. Compare
Eq. (15) of [Cz2016], where `p > 0`. -/
theorem czachor_power_level {alpha beta p : Real} (ha : 0 < alpha) (hb : 0 < beta)
    (hp : Ne p 0) (k : Nat) :
    (alpha ^ p * beta ^ p * (2 * k + 1)) ^ (1 / p) = alpha * beta * (2 * k + 1) ^ (1 / p) := by
  have hk : (0 : Real) <= 2 * k + 1 := by positivity
  -- split the power of the product into powers of the factors, then cancel `(alpha^p)^(1/p) = alpha`
  -- and `(beta^p)^(1/p) = beta` (the two factors are nonnegative, `p` nonzero)
  rw [Real.mul_rpow (by positivity) hk, Real.mul_rpow (by positivity) (by positivity),
    one_div, Real.rpow_rpow_inv ha.le hp, Real.rpow_rpow_inv hb.le hp]

/-- The registry's specialization with `1/p = 1 - kap`, `kap < 1` (so `p = 1/(1 - kap) > 0`):
the previous theorem with `p = 1/(1 - kap)`, after rewriting `1/(1/(1 - kap)) = 1 - kap`. -/
theorem czachor_power_spectrum {alpha beta kap : Real} (ha : 0 < alpha) (hb : 0 < beta)
    (hk : kap < 1) (k : Nat) :
    (alpha ^ (1 / (1 - kap)) * beta ^ (1 / (1 - kap)) * (2 * k + 1)) ^ (1 - kap)
      = alpha * beta * (2 * k + 1) ^ (1 - kap) := by
  have hp : Ne (1 / (1 - kap)) 0 := one_div_ne_zero (sub_pos.mpr hk).ne'
  have h := czachor_power_level ha hb hp k
  rwa [one_div_one_div] at h

end GCC
