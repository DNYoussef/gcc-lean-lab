import GKRelatives.CantorMeasure
import GKRelatives.Staircase
import GKRelatives.DeltaIntegral

/-!
# Calculus with respect to the mass of the Cantor set

The exact Hausdorff measure supplies the integration variable. Both ends of
every gap have the same mass coordinate. Suppose f has mass derivative g
at every point of the Cantor set and g is continuous along that set.
Integrating g recovers every increment of f between points of the Cantor
set precisely when f agrees at the two endpoints of each gap.

What the file proves, in plain words. Let C be the Cantor set, `stair` its Cantor function, and mu =
`cantorMeasure` the critical Hausdorff measure restricted to C (total mass 1, cumulative
distribution `stair`, from CantorMeasure).
(1) mu is the Stieltjes measure of the staircase (`measure_eq`). So integrals against mu are the
    Stieltjes integrals of `Staircase`. For measurable g, `mass_change` equates two total
    interval integrals. When g is interval integrable from stair a to stair b, the mass
    integral of g(stair x) from a to b equals that ordinary Lebesgue integral of g.
(2) The mass derivative `HasMassDerivAt` of f at a point x of C is the limit of
    (f y - f x)/(stair y - stair x) as y tends to x through points y of C with stair y different from
    stair x. It is unique and implies continuity of f along C. There are difference and product
    rules. At x in C, an ordinary derivative of g at stair x gives the mass derivative of
    g composed with stair at x (`mass_chain`). The mass derivative of stair itself is 1.
(3) First fundamental theorem (`firstFTC`): if f is continuous along C, the mass integral of f from
    a to x has mass derivative f x at every x in C.
(4) One function can have two different derivatives at one point, one for each calculus: stair has
    mass derivative 1 at 1/3 but Hilger (delta) derivative 0 on the time scale C (`two_derivatives`).
    The points 1/3 and 2/3 are the two ends of the first gap: consecutive in C, with the same mass.
(5) Second fundamental theorem (`secondFTC_iff`): for f with mass derivative g on C, g continuous
    along C, the increments f b - f a for a, b in C equal the mass integral of g exactly when f is
    `Compatible`, meaning that f takes equal values at points of C with equal mass coordinate (the
    two ends of each gap). Compatibility is also what makes a function with mass derivative 0
    everywhere on C constant on C (`zero_compatible`); without it that fails (`step_counterexample`).

Idea of the argument. The integral facts come from the Stieltjes calculus of `Staircase`, once
`measure_eq` identifies the measures. For derivatives the filter of nearby points of C with a
different mass coordinate is the plain punctured neighborhood of x in C (`mass_filter`), by
`eventually_vary`. At a Cantor point, `varying_neBot` makes this filter nontrivial,
so uniqueness of real limits gives uniqueness of the derivative. The algebraic rules
come from `Staircase`. The key step of the second theorem is
`zero_compatible`. Suppose f is compatible, has mass derivative 0 on C, and f b > f a for some
a < b in C; put eps = (f b - f a)/2. Look at the set S of x in C between a and b with
f x <= f a + eps (stair x - stair a). It is closed, contains a, and b is not in it, so its supremum
u lies in S and u < b. If points of C accumulate to the right of u, the derivative 0 < eps puts
nearby points to the right of u into S. Otherwise u is the left end of a gap; the right end has the
same mass coordinate, hence by compatibility the same value of f, so it lies in S. Both cases
contradict that u is the supremum. Applying the result to f and to 0 - f gives f b = f a. The
equivalence `secondFTC_iff` follows by subtracting the mass primitive of g from f: the primitive is
compatible because the integral over a gap is 0, and the difference has mass derivative 0.

Comparison with the literature. Calculus with respect to a nondecreasing derivator g, with the
Cantor function as an example of g, is developed under the name Stieltjes calculus. In
[FernandezEtAl2025], Definition 2.1 uses the quotient (f(s) - f(t))/(g(s) - g(t)) where
g(s) differs from g(t), with special conventions for jumps and intervals of constancy.
Our limit uses only points of C with distinct mass coordinates.
Their Theorem 3.8 says a g-continuous function whose g-derivative vanishes everywhere is
constant. As we read it, it follows from a mean value inequality (Theorem 3.6) that is proved by a
real induction principle (Theorem 3.5) applied to the set of s where an inequality with slack
eps (g(s) - g(t)) holds. Our `zero_compatible` has the same shape with the same kind of slack set;
the supremum argument takes the place of real induction. Here `Compatible` requires agreement
on each fiber in C. In their setting, constancy on intervals of constant g follows from
g-continuity. Example 3.14 uses the Cantor function as g and notes that Corollary 3.13 gives
no conclusion across gaps. Our `step_counterexample` has different values at the two gap ends.
[Maia2025] (Proposition 3.3, as we read it) states that a g-continuous function is constant on every
interval where g is constant. In [Parvate2003], Definition 21 and Theorem 55 (pp. 13 and 24),
the primitive is continuous on the line with points of change confined to F. It is constant
on each open gap, so continuity forces equal endpoint values. This excludes our step example.
The condition `Compatible` on C is staircase concordance as in [Parvate2011], Definition 14
and equation (19). Here `secondFTC_iff` characterizes it by integration over every pair of
endpoints. [BohnerPeterson2001], Example 1.47, gives the Cantor forward jump.
Our `two_derivatives` compares the mass and time-scale derivatives at a gap end.
Grossman and Katz introduced the general calculus [GrossmanKatz1972].
Here `mass_generated` composes a coordinate function with the staircase.
The mass derivative of this composition equals the ordinary derivative in
that coordinate, which is the decoded generated derivative.

References
[FernandezEtAl2025] Francisco J. Fernandez, Ignacio Marquez Albes, F. Adrian F. Tojo, Carlos
  Villanueva Mariz, "On the kernel of the Stieltjes derivative and the space of bounded
  Stieltjes-differentiable functions", arXiv preprint, 2025, arXiv:2503.23962.
  This comparison uses material up to the start of Corollary 3.19.
[Maia2025] Lamiae Maia, F. Adrian F. Tojo, "The Fundamental Theorem of Calculus for
  Lebesgue-Stieltjes integrals involving non-monotonic derivators", arXiv preprint, 2025,
  arXiv:2509.05247.
[Parvate2003] Abhay Parvate, A. D. Gangal, "Calculus on fractal subsets of real line - I:
  formulation", arXiv preprint, 2003, arXiv:math-ph/0310047.
[Parvate2011] A. Parvate and A. D. Gangal, Fractals 19 (2011), pp. 277, 279, doi:10.1142/S0218348X11005440.
[BohnerPeterson2001] M. Bohner and A. Peterson, Dynamic Equations on Time Scales, pp. 18-19, doi:10.1007/978-1-4612-0201-1.
[GrossmanKatz1972] Michael Grossman, Robert Katz, "Non-Newtonian Calculus", Lee Press, 1972,
  isbn:0912938013.
-/
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter Set
namespace GK.Fractal

/-- The Cantor function as a clock in the sense of `Staircase`: a continuous nondecreasing coordinate
that is constant on every gap. -/
def clock : Staircase.Clock := ⟨stair, stair_mono, stair_cont⟩

/-- The clock evaluates to `stair`, by definition. -/
@[simp] theorem clock_val (x : ℝ) : clock x = stair x := rfl

/-- The critical Hausdorff measure on C is the Stieltjes measure of the Cantor function. Two finite
measures on the real line are equal if they agree on every half-line (-infinity, x]; both give that
half-line the mass stair x. -/
theorem measure_eq : cantorMeasure = clock.measure := by
  -- Two finite measures on the line agree if they agree on every half-line (-infinity, x]. Fix x.
  -- The Stieltjes measure of a half-line is the value of the function at x minus its limit at minus
  -- infinity.
  apply Measure.ext_of_Iic
  intro x
  -- The limit of stair at minus infinity is 0, since stair is 0 on x <= 0.
  have h0 : Tendsto clock.stieltjes atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with y hy
    exact (stair_le_zero hy).symm
  -- The mass of the half-line under `cantorMeasure` is stair x (`cumulative`), and the Stieltjes
  -- measure of the half-line is stair x - 0; the two agree.
  rw [cumulative, Staircase.Clock.measure, StieltjesFunction.measure_Iic _ h0, sub_zero]
  rfl

/-- The Stieltjes measure of the staircase is carried by C: almost every point lies in C. This holds
because it equals `cantorMeasure`, which is a restriction to the closed, measurable set C. -/
theorem carried : ∀ᵐ t ∂clock.measure, t ∈ cantorSet := by
  rw [← measure_eq, cantorMeasure]
  exact ae_restrict_mem isClosed_cantorSet.measurableSet

/-- The mass integral of f from a to b: the oriented integral of f against `cantorMeasure`. -/
def massIntegral (f : ℝ → ℝ) (a b : ℝ) := ∫ t in a..b, f t ∂cantorMeasure

/-- The mass integral is the Stieltjes integral of `Staircase` for the clock `stair`, by `measure_eq`. -/
theorem mass_eq (f : ℝ → ℝ) (a b : ℝ) :
    massIntegral f a b = Staircase.integral clock f a b := by
  rw [massIntegral, measure_eq]
  rfl

/-- The oriented integral of one is the signed increment stair b - stair a.
For a constant c the oriented mass integral is c times that increment. -/
theorem mass_const (a b c : ℝ) :
    massIntegral (fun _ => c) a b = (stair b - stair a) * c := by
  rw [mass_eq, Staircase.integral_const]
  rfl

/-- For measurable g, substitution by stair equates the mass integral of g(stair t) from a to b
with the integral of g from stair a to stair b. Both sides use Mathlib's total interval integral,
which returns zero on failure of interval integrability. With interval integrability this gives
the usual change of variables for finite integrals. -/
theorem mass_change {g : ℝ → ℝ} (hg : Measurable g) (a b : ℝ) :
    massIntegral (g ∘ stair) a b = ∫ t in stair a..stair b, g t := by
  rw [mass_eq]
  exact Staircase.integral_comp clock g a b hg

/-- The mass derivative of f at x is d: x lies in C, and the quotient (f y - f x)/(stair y - stair x)
tends to d as y tends to x through points of C whose mass coordinate differs from that of x. The
membership proof excludes a vacuous derivative off the set, where the filter is trivial. -/
def HasMassDerivAt (f : ℝ → ℝ) (d x : ℝ) :=
  x ∈ cantorSet ∧ Staircase.HasD clock cantorSet f d x

variable {x a b d e : ℝ} {f g : ℝ → ℝ}

/-- The filter of points of C near x with mass coordinate different from stair x is the plain punctured
neighborhood of x inside C. By `eventually_vary`, every sufficiently close point of C
other than x has a different mass coordinate. -/
theorem mass_filter (x : ℝ) : Staircase.varying clock cantorSet x = 𝓝[cantorSet \ {x}] x :=
  Staircase.varying_eq (eventually_vary x)

/-- Unfolded form of the mass derivative: x is in C and the difference quotient tends to d along the
punctured neighborhood of x inside C. -/
theorem hasMass_iff : HasMassDerivAt f d x ↔ x ∈ cantorSet ∧
    Tendsto (fun y => (f y - f x)/(stair y - stair x)) (𝓝[cantorSet \ {x}] x) (𝓝 d) := by
  rw [HasMassDerivAt, Staircase.HasD, mass_filter]
  rfl

/-- The mass derivative is unique, because the filter it is taken along is nontrivial (`varying_neBot`)
and limits in the real numbers are unique. -/
theorem HasMassDerivAt.unique (hf : HasMassDerivAt f d x) (hg : HasMassDerivAt f e x) : d = e :=
  hf.2.unique hg.2 (varying_neBot hf.1)

/-- A function with a mass derivative at x is continuous along C at x: the quotient has a limit, and the
denominator stair y - stair x tends to 0, so f y - f x tends to 0. -/
theorem HasMassDerivAt.continuous (hf : HasMassDerivAt f d x) : ContinuousWithinAt f cantorSet x := by
  have h := hf.2.tendsto
  rw [mass_filter] at h
  exact (continuousWithinAt_diff_singleton (y := x)).mp h

/-- Difference rule for mass derivatives: derivatives subtract. -/
theorem HasMassDerivAt.sub (hf : HasMassDerivAt f d x) (hg : HasMassDerivAt g e x) :
    HasMassDerivAt (fun y => f y - g y) (d-e) x := ⟨hf.1,hf.2.sub hg.2⟩

/-- Product rule for mass derivatives. Split the product increment into two terms and use
continuity for the undifferentiated factors to obtain (f g)' = f' g(x) + f(x) g'. -/
theorem HasMassDerivAt.mul (hf : HasMassDerivAt f d x) (hg : HasMassDerivAt g e x) :
    HasMassDerivAt (fun y => f y * g y) (d*g x + f x*e) x := ⟨hf.1,hf.2.mul hg.2⟩

/-- Chain rule through the mass coordinate: if g has an ordinary derivative d at stair x and x is in C,
then g composed with stair has mass derivative d at x. The quotient of g(stair y) - g(stair x) by
stair y - stair x is the ordinary slope of g, and stair y tends to stair x. -/
theorem mass_chain (hx : x ∈ cantorSet) (hg : HasDerivAt g d (stair x)) :
    HasMassDerivAt (g ∘ stair) d x := ⟨hx, Staircase.hasD_comp clock cantorSet hg⟩

/-- The mass derivative of the mass coordinate itself is 1 at every point of C. -/
theorem mass_stair (hx : x ∈ cantorSet) : HasMassDerivAt stair 1 x :=
  ⟨hx,Staircase.hasD_self clock cantorSet x⟩

/-- Let x belong to C. If F has generated derivative v at alpha(stair x), its coordinate
function has ordinary derivative beta.symm v at stair x. By `mass_chain`, composing that
coordinate function with stair gives mass derivative beta.symm v at x. -/
theorem mass_generated {A B : Type*} {α : Scale A} {β : Scale B} {F : A → B}
    {v : B} (hx : x ∈ cantorSet) (hf : GK.HasD α β F v (α (stair x))) :
    HasMassDerivAt ((coord α β F) ∘ stair) (β.symm v) x := by
  rw [GK.HasD, Equiv.symm_apply_apply] at hf
  exact mass_chain hx hf

/-- First fundamental theorem for the mass integral. If f is continuous along C and x is in C, the
primitive t -> mass integral of f from a to t has mass derivative f(x) at x. The proof transports
the Stieltjes result `Staircase.firstFTC_on`, which needs C closed, the measure carried by C, and f
continuous along C. -/
theorem firstFTC (hf : ContinuousOn f cantorSet) (a : ℝ) (hx : x ∈ cantorSet) :
    HasMassDerivAt (massIntegral f a) (f x) x := by
  have he : massIntegral f a = Staircase.integral clock f a := funext (mass_eq f a)
  rw [he]
  exact ⟨hx, Staircase.firstFTC_on clock cantorSet a x isClosed_cantorSet carried hf hx⟩

/-- The Cantor set as a time scale in the sense of Hilger: a nonempty closed set of reals. Both the
time-scale calculus and the mass calculus live on the same closed set. -/
def cantorTime : Hilger.TimeScale :=
  ⟨cantorSet, ⟨0,zero_mem_cantorSet⟩, isClosed_cantorSet⟩

/-- The forward jump preserves the mass coordinate for every real x. At a left gap endpoint
it sends x to the other endpoint, where the staircase has the same value. -/
theorem jump_same_mass (x : ℝ) :
    stair (Hilger.sigma cantorTime x) = stair x := by
  -- Two inequalities. stair x <= stair(sigma x) holds because x <= sigma x and stair is
  -- nondecreasing. For the other, assume stair x < stair(sigma x) and find a contradiction.
  refine le_antisymm (le_of_not_gt fun h => ?_) (stair_mono (Hilger.le_sigma _ _))
  -- Pick a value w strictly between. Since the staircase maps C onto [0,1] (`stair_surjective`), w
  -- = stair y for some y in C. Then y > x, because y <= x would give stair y <= stair x < w. So y
  -- is a point of C after x, and sigma x <= y, whence stair(sigma x) <= stair y = w < stair(sigma
  -- x).
  obtain ⟨w,h1,h2⟩ := exists_between h
  have hw : w ∈ stair '' cantorSet := by
    rw [stair_surjective]
    exact ⟨(stair_range _).1.trans h1.le, h2.le.trans (stair_range _).2⟩
  obtain ⟨y,hy,rfl⟩ := hw
  have hxy : x < y := lt_of_not_ge fun hle => (not_le.mpr h1) (stair_mono hle)
  have hσ := Hilger.sigma_le cantorTime hy hxy
  exact (not_le.mpr h2) (stair_mono hσ)

/-- The first gap: the next point of C after 1/3 is 2/3. Hilger differentiation crosses the gap in one
jump, while the mass coordinate collapses it. -/
theorem middle_jump : Hilger.sigma cantorTime (1/3) = 2/3 := by
  -- 2/3 is the right copy (2+0)/3 of 0, so it is in C.
  have hm : (2:ℝ)/3 ∈ cantorSet := by simpa using right_mem zero_mem_cantorSet
  -- The next point after 1/3 is 2/3 if 2/3 is in C, is after 1/3, and every point of C after 1/3 is
  -- at least 2/3. A point z of C is a left copy t/3 <= 1/3 or a right copy (2+t)/3 >= 2/3
  -- (`split_cantor`); the left case contradicts z > 1/3.
  refine Hilger.sigma_eq_of_next _ hm (by norm_num) ?_
  intro z hz h
  rcases split_cantor hz with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
  · linarith [(cantorSet_subset_unitInterval ht).2]
  · linarith [(cantorSet_subset_unitInterval ht).1]

/-- At 1/3 the same function has two different derivatives: mass derivative 1 and Hilger (delta)
derivative 0 on the time scale C. The staircase is continuous along C at this right-scattered
point, so its delta derivative is the jump quotient (stair(2/3) - stair(1/3))/(1/3) = 0. -/
theorem two_derivatives :
    HasMassDerivAt stair 1 (1/3) ∧ Hilger.HasDelta cantorTime stair 0 (1/3) := by
  -- 1/3 = 1/3 is the left copy of 1, so it is in C. The mass derivative is 1 by `mass_stair`.
  have hx := left_mem one_mem
  refine ⟨mass_stair hx, ?_⟩
  -- 1/3 is a scattered point of the time scale: its next point is 2/3, not 1/3.
  have hσ : Hilger.sigma cantorTime (1/3) ≠ 1/3 := by rw [middle_jump]; norm_num
  -- At a scattered point, a delta derivative d exists exactly when f is continuous along the set
  -- there and f(sigma t) = f t + graininess * d. Here stair is continuous, and stair(sigma(1/3)) =
  -- stair(1/3) by `jump_same_mass`, so d = 0 works.
  exact (Hilger.scattered_iff (T := cantorTime) hx hσ).mpr
    ⟨stair_cont.continuousWithinAt, by rw [jump_same_mass _, mul_zero, add_zero]⟩

/-- Compatibility of f with the mass coordinate: f takes equal values at points of C with equal mass
coordinate, that is, f is a function of the mass coordinate on C. Equal mass coordinates record
precisely the identifications required for a single-valued primitive in the mass coordinate. -/
def Compatible (f : ℝ → ℝ) : Prop :=
  ∀ u ∈ cantorSet, ∀ v ∈ cantorSet, stair u = stair v → f u = f v

/-- It suffices to check the two endpoints of each complementary gap: f is compatible iff f u = f(sigma
u) for every u in C. Points of C with equal mass coordinate are either equal or the two ends of one
gap. -/
theorem compatible_iff_jumps : Compatible f ↔
    ∀ u ∈ cantorSet, f u = f (Hilger.sigma cantorTime u) := by
  -- Forward: sigma u is in C and has the same mass coordinate as u (`jump_same_mass`), so
  -- compatibility gives f u = f(sigma u). Backward: take points of C with equal mass coordinate.
  constructor
  · intro h u hu
    exact h u hu _ (Hilger.sigma_mem cantorTime hu) (jump_same_mass u).symm
  · intro h
    -- Two points u < v of C with equal mass coordinate. Then v is the next point of C after u: a
    -- point z of C with u < z < v would lie strictly inside the plateau [u,v], which
    -- `plateau_interior` forbids. So sigma u = v, and f u = f(sigma u) = f v.
    have hpair {u v : ℝ} (hu : u ∈ cantorSet) (hv : v ∈ cantorSet) (huv : u < v)
        (he : stair u = stair v) : f u = f v := by
      have heq := Hilger.sigma_eq_of_next cantorTime hv huv (fun _ hz hz' =>
        le_of_not_gt fun hz'' => plateau_interior hz' hz'' he hz)
      exact (h u hu).trans (congrArg f heq)
    -- General pair: compare u and v by order. Equal points are trivial, and the case v < u is the
    -- previous case with the roles swapped.
    intro u hu v hv he
    rcases lt_trichotomy u v with hlt|heq|hgt
    · exact hpair hu hv hlt he
    · rw [heq]
    · exact (hpair hv hu hgt he.symm).symm

/-- A nonconstant, locally constant function on the Cantor set: step x is 0 for x < 1/2 and 1 otherwise.
It changes value only at 1/2, which lies in a gap, so on C it is 0 on the left half and 1 on the
right half. -/
def step (x : ℝ) : ℝ := if x < 1/2 then 0 else 1

/-- The function `step` has mass derivative 0 at every point of C: near x, step is constant on C, so
every difference quotient is 0. -/
theorem zero_step (hx : x ∈ cantorSet) : HasMassDerivAt step 0 x := by
  -- The quotient is 0 on a neighborhood of x, because step takes one value there. A point x of C is
  -- a left copy u/3 <= 1/3 < 1/2, or a right copy (2+u)/3 >= 2/3 > 1/2 (`split_cantor`); in both
  -- cases a neighborhood of x lies on one side of 1/2.
  refine (hasMass_iff).mpr ⟨hx, tendsto_const_nhds.congr' ?_⟩
  rcases split_cantor hx with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
  · have h : u/3 < 1/2 := by linarith [(cantorSet_subset_unitInterval hu).2]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with y hy
    simp only [step, if_pos h, if_pos (show y < 1/2 from hy), sub_self, zero_div]
  · have h : 1/2 < (2+u)/3 := by linarith [(cantorSet_subset_unitInterval hu).1]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with y hy
    simp only [step, if_neg (not_lt.mpr h.le), if_neg (not_lt.mpr (show 1/2 < y from hy).le), sub_self, zero_div]

/-- Mass derivative 0 everywhere on C does not make a function constant, unless it is compatible. The
function `step` has mass derivative 0 at every point of C, yet step 0 = 0 differs from step 1 = 1,
and it is not compatible: 1/3 and 2/3 have the same mass coordinate but step values 0 and 1. -/
theorem step_counterexample :
    (∀ x ∈ cantorSet, HasMassDerivAt step 0 x) ∧ step 0 ≠ step 1 ∧ ¬Compatible step := by
  refine ⟨fun _ => zero_step,by norm_num [step],fun hc => ?_⟩
  -- Compatibility would force step(1/3) = step(2/3), because both points have mass coordinate 1/2
  -- (`stair_L`, `stair_R`); but `step` is 0 at 1/3 and 1 at 2/3.
  have h := hc _ (left_mem one_mem) _ (right_mem zero_mem_cantorSet)
    (by rw [stair_L le_rfl,stair_R le_rfl,stair_one,stair_zero,add_zero])
  norm_num [step] at h


/-- Comparison with an affine function of the staircase. At a gap the compatibility condition takes over
from the derivative estimate. Statement: for a < b in C, if f is compatible and has mass derivative
0 at every point of C, then f b <= f a. It is the half of `zero_compatible` that is proved by a
supremum argument; the other half follows by applying it to 0 - f. -/
private theorem zero_le_start (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a < b)
    (hc : Compatible f) (hd : ∀ x ∈ cantorSet, HasMassDerivAt f 0 x) : f b ≤ f a := by
  -- Suppose f b > f a, and let eps = (f b - f a)/2 > 0. The idea is to follow the set where f stays
  -- below the line f a + eps (stair x - stair a) and show that it cannot stop before b.
  by_contra! h
  let ε := (f b - f a) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr h)
  -- S is the set of points x of C between a and b with f x <= f a + eps (stair x - stair a). It
  -- contains a.
  let S := {x | x ∈ cantorSet ∩ Icc a b ∧ f x ≤ f a + ε * (stair x - stair a)}
  have hf : ContinuousOn f (cantorSet ∩ Icc a b) :=
    (show ContinuousOn f cantorSet from fun x hx => (hd x hx).continuous).mono inter_subset_left
  have hl : Continuous (fun x => f a + ε * (stair x - stair a)) :=
    continuous_const.add (continuous_const.mul (stair_cont.sub continuous_const))
  -- S is closed and bounded: f is continuous along C (a mass derivative gives continuity,
  -- `HasMassDerivAt.continuous`), stair is continuous, and S is cut out of the compact set C
  -- intersected with [a,b] by a non-strict inequality between continuous functions. So its supremum
  -- u exists and lies in S.
  have hS : IsClosed S :=
    (isClosed_cantorSet.inter isClosed_Icc).isClosed_le hf hl.continuousOn
  have hn : S.Nonempty := ⟨a,⟨ha,left_mem_Icc.mpr hab.le⟩,by simp⟩
  have hu : BddAbove S := ⟨b,fun _ hy => hy.1.2.2⟩
  let u := sSup S
  have hm : u ∈ S := hS.csSup_mem hn hu
  have huC := hm.1.1
  have hau := hm.1.2.1
  have hline := hm.2
  -- u < b. If u = b then f b <= f a + eps (stair b - stair a) <= f a + eps, because stair b - stair
  -- a <= 1; but f a + eps = (f a + f b)/2 < f b, a contradiction.
  have hub : u < b := by
    refine lt_of_le_of_ne hm.1.2.2 ?_
    intro heq
    rw [heq] at hline
    have hh : ε*(stair b - stair a) ≤ ε :=
      mul_le_of_le_one_right he.le (by linarith [(stair_range b).2,(stair_range a).1])
    linarith [show 2*ε = f b - f a by unfold ε; ring]
  -- It suffices to find a point of S larger than u, since u is an upper bound of S.
  suffices ∃ v ∈ S, u < v by
    obtain ⟨v,hv,huv⟩ := this
    exact (not_le.mpr huv) (le_csSup hu hv)
  -- If the forward jump fixes u, points of C accumulate on its right. Otherwise u starts a gap.
  rcases (Hilger.le_sigma cantorTime u).eq_or_lt with hσ|hσ
  -- Accumulation case. The mass derivative of f at u is 0 < eps, so for points y of C near u on the
  -- right, with stair y different from stair u, the quotient (f y - f u)/(stair y - stair u) is
  -- below eps. Such y exist and are below b. Since stair y > stair u (stair is nondecreasing and
  -- the values differ), f y - f u < eps (stair y - stair u). Adding this to the inequality
  -- satisfied by u shows y is in S, and y > u.
  · haveI := Hilger.right_dense cantorTime hb hub hσ.symm
    have hsub : 𝓝[cantorTime.carrier ∩ Ioi u] u ≤ 𝓝[cantorSet \ {u}] u :=
      nhdsWithin_mono u (fun _ hy => ⟨hy.1, (show u < _ from hy.2).ne'⟩)
    have hs := ((hasMass_iff.mp (hd u huC)).2.mono_left hsub).eventually (gt_mem_nhds he)
    have hn' := (eventually_vary u).filter_mono hsub
    obtain ⟨v,⟨⟨⟨hv,hv'⟩,hvb⟩,hne⟩,hsl⟩ :=
      (((eventually_mem_nhdsWithin.and
        (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hub))).and hn').and hs).exists
    change u < v at hv'
    change v < b at hvb
    have hp := sub_pos.mpr (lt_of_le_of_ne (stair_mono hv'.le) (Ne.symm hne))
    have hh : f v - f u < ε * (stair v - stair u) := (div_lt_iff₀ hp).mp hsl
    exact ⟨v,⟨⟨hv,hau.trans hv'.le,hvb.le⟩,by linarith⟩,hv'⟩
  -- Gap case. The next point s = sigma(u) is in C, is at most b (b is a later point of C), and has
  -- the same mass coordinate as u (`jump_same_mass`), so by compatibility f s = f u. Then s
  -- satisfies the same inequality as u, because the right side depends only on the mass coordinate,
  -- so s is in S and s > u.
  · have hs := Hilger.sigma_mem cantorTime huC
    have heq := jump_same_mass u
    exact ⟨Hilger.sigma cantorTime u,
      ⟨⟨hs,hau.trans hσ.le,Hilger.sigma_le cantorTime hb hub⟩,by
        rw [hc _ hs _ huC heq,heq]
        exact hline⟩,hσ⟩

/-- If f is compatible and has mass derivative 0 at every point of C, then f is constant on C: f b = f a
for all a, b in C. Compatibility cannot be dropped (`step_counterexample`). -/
theorem zero_compatible (ha : a ∈ cantorSet) (hb : b ∈ cantorSet)
    (hc : Compatible f) (hd : ∀ x ∈ cantorSet, HasMassDerivAt f 0 x) : f b = f a := by
  -- The case u < v. Apply `zero_le_start` to f, giving f v <= f u, and to the function 0 - f, which
  -- is also compatible and has mass derivative 0 (the constant 0 has derivative 0, then the
  -- difference rule), giving f u <= f v.
  have he {u v : ℝ} (hu : u ∈ cantorSet) (hv : v ∈ cantorSet) (hlt : u < v) : f v = f u := by
    have hneg : Compatible (fun t => 0 - f t) :=
      fun _ hx _ hy h => congrArg (fun z => 0 - z) (hc _ hx _ hy h)
    have hdown := zero_le_start hu hv hlt hc hd
    have hup := zero_le_start hu hv hlt hneg (fun x hx =>
      ⟨hx,by simpa only [sub_zero] using
        (Staircase.hasD_const clock cantorSet x 0).sub (hd x hx).2⟩)
    linarith
  -- Order the two points; equal points are trivial, and a > b is the previous case with the roles
  -- swapped.
  rcases lt_trichotomy a b with h|h|h
  · exact he ha hb h
  · rw [h]
  · exact (he hb ha h).symm

/-- A necessary and sufficient condition for recovery by integrating the mass derivative. Hypotheses: g
is continuous along C, and f has mass derivative g x at every x in C. Conclusion: f is compatible if
and only if f b - f a equals the mass integral of g from a to b for all a, b in C. The derivative
need only be continuous relative to the set. -/
theorem secondFTC_iff (hg : ContinuousOn g cantorSet)
    (hd : ∀ x ∈ cantorSet, HasMassDerivAt f (g x) x) :
    Compatible f ↔ ∀ a ∈ cantorSet, ∀ b ∈ cantorSet, massIntegral g a b = f b - f a := by
  -- If two points have the same mass coordinate, the mass integral between them is 0: the mass of
  -- the interval between them is stair y - stair x = 0 (`Staircase.integral_flat`).
  have flat {x y : ℝ} (he : stair x = stair y) : massIntegral g x y = 0 := by
    rw [mass_eq]
    exact Staircase.integral_flat (S := clock) he g
  -- Forward: compatible implies the increment formula. Backward: the increment formula implies
  -- compatible.
  constructor
  · intro hc a ha b hb
    -- g is integrable against mu on every interval: it is continuous on the closed set C, and mu is
    -- carried by C.
    have hi (x y : ℝ) : IntervalIntegrable g cantorMeasure x y := by
      rw [measure_eq]
      exact Staircase.intervalIntegrable_on isClosed_cantorSet carried hg x y
    -- Let h t = f t - (mass integral of g from a to t). It is compatible: f is, and for x, y with
    -- the same mass coordinate the integral from x to y vanishes (`flat`), so by additivity of the
    -- integral over adjacent intervals the primitive takes the same value at x and y.
    have hh : Compatible (fun t => f t - massIntegral g a t) := by
      intro x hx y hy he
      have heq : massIntegral g a x + massIntegral g x y = massIntegral g a y :=
        intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)
      rw [flat he, add_zero] at heq
      dsimp only
      rw [hc _ hx _ hy he,heq]
    -- h has mass derivative g x - g x = 0 at every point of C, by the first fundamental theorem
    -- (`firstFTC`) and the difference rule. By `zero_compatible`, h b = h a.
    have hv := zero_compatible ha hb hh (fun x hx => by
      simpa only [sub_self] using (hd x hx).sub (firstFTC hg a hx))
    -- h a = f a minus the integral from a to a, which is 0. Rearranging h b = h a gives f b -
    -- (integral) = f a, the increment formula.
    rw [flat (x := a) rfl] at hv
    linarith
  -- Backward direction. If stair x = stair y, the increment formula says f y - f x equals the
  -- integral from x to y, which is 0 by `flat`; so f x = f y.
  · intro h x hx y hy he
    have hv := h x hx y hy
    rw [flat he] at hv
    exact (sub_eq_zero.mp hv.symm).symm

/-- The mass primitive of a function g that is continuous along C is compatible: it takes equal values
at points of C with equal mass coordinate, so it factors through the collapsed coordinate. Proof:
apply `secondFTC_iff` to the primitive itself, whose mass derivative is g by `firstFTC`. -/
theorem mass_primitive_compatible (hg : ContinuousOn g cantorSet) (a : ℝ) :
    Compatible (massIntegral g a) := by
  -- Apply the second fundamental theorem to the primitive. Its mass derivative is g by `firstFTC`.
  -- What remains is the increment formula for the primitive: the integral from a to y minus the
  -- integral from a to x equals the integral from x to y, which is additivity of the integral over
  -- adjacent intervals.
  refine (secondFTC_iff hg (fun _ hx => firstFTC hg a hx)).mpr ?_
  intro x _ y _
  have hi (u v : ℝ) : IntervalIntegrable g cantorMeasure u v := by
    rw [measure_eq]
    exact Staircase.intervalIntegrable_on isClosed_cantorSet carried hg u v
  exact (eq_sub_iff_add_eq'.mpr (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)))

end GK.Fractal
