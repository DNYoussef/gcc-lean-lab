import GrossmanKatz.Base

/-!
# The partition limits behind generated integration and averaging

References: Grossman & Katz, *Non-Newtonian Calculus* §§6.4, 6.6,
Grossman, Grossman & Katz, *Averages* §§4.2–4.6 and *The First Systems
of Weighted Differential and Integral Calculus* §§2.1–2.2, 2.9, 3.1–3.2, 3.9,
and Jane Grossman, *Meta-Calculus* §§2.3–2.4, 2.9, 2.12.

Here `n` counts cells, so a partition into `n` cells has `n + 1` points.
Left sums use the indices i with 0 <= i < n. For n > 0 the grid averages use
indices 0 through n, including both endpoints.
The estimates use continuity only on the interval under consideration.
The comparisons below give the editions and printed pages for the main claims.

## What this file proves

Notation: a grid is a list of points `s 0 = a <= s 1 <= ... <= s n = b` (`IsGrid`). A `Weight`
`u` is a positive continuous density; `u.mass a b` is its integral over `[a, b]`,
`u.integral f a b` is the weighted integral of `f` against `u`, and `u.average f a b` is that
weighted integral divided by the mass (all from `Base`). `cellSum g f n s` sums the integral
of `g` over each cell multiplied by `f` at its left end.

* Convergence of left sums (`cell_error`, `error_bound`, `tendsto_cellSum`): if `a < b`, `g`
  and `f` are continuous on `[a, b]`, and each `S n` for `n > 0` is a grid from `a` to `b` with
  `n` cells, then `cellSum g f n (S n)` tends to the integral of `g f` as the largest cell
  width tends to zero (`VanishingMesh`). Cells need not have equal widths, and the estimate
  |cellSum - integral| <= C eta (b - a) is explicit.
* Equally spaced grids (`node`): the ordinary left sums `leftSum` (`tendsto_leftSum`,
  `tendsto_mass`, `tendsto_weightedSum`), an explicit bound for Lipschitz `f`
  (`leftSum_error`), the mean over all n + 1 points including both ends (`tendsto_sampleMean`),
  the weighted mean (`tendsto_weightedMean`), and the Stieltjes limits for a continuous
  sample function and a path with continuous derivative on `[a, b]` (`tendsto_stieltjes`,
  `tendsto_metaChange`).
* Equal-mass grids (`IsMassGrid`): all cells carry the same mass of `u`. For a given weight,
  `a < b` and `n > 0` they exist (`exists_massGrid`) and their points at indices 0 through `n`
  are determined (`IsMassGrid.unique`). Along a sequence of such grids the mesh vanishes
  (`massGrid_mesh`), and for `f` continuous on `[a, b]` the plain sample mean tends to the
  weighted average (`tendsto_massGrid_mean`, `two_weighted_limits`).
* Generated scales: the same limits after decoding with the generators of `Base`
  (`tendsto_integral`, `tendsto_average`, `tendsto_weighted_average`,
  `tendsto_weighted_integral`).
* Characterization (`IsIntegral`): for `a < b` and `f` continuous on `[a, b]`, an operator `Q`
  that gives `mu a b * k` on constants, preserves pointwise order of continuous functions and
  adds over adjacent intervals equals the weighted integral when `mu` is the mass of a weight
  (`weighted_integral_unique`), the ordinary integral when `mu r t = t - r` for every `r < t`
  (`ordinary_integral_unique`), and the generated integral after decoding
  (`generated_integral_unique`, `generated_weighted_integral_unique`). No linearity or
  continuity of `Q` is assumed; the laws leave the diagonal and reversed intervals free.

## Idea of the argument

One cell. On a cell `[p, q]` the sample `f p` differs from `f x` by at most eta. So the term
(integral of `g` over the cell) times `f p` differs from the integral of `g f` over the cell by
at most (positive bound `C` on `|g|`) times eta times the cell length (`cell_error`).
Adding up. The cell lengths add to `b - a` (a telescoping sum), so the total error is at most
`C eta (b - a)` (`error_bound`).
Making eta small. A continuous `f` on a closed bounded interval is uniformly continuous
(Heine-Cantor): for each eta > 0 there is a delta > 0 such that points less than delta apart
have values less than eta apart. When the mesh is below delta every sample is within eta of `f` on
its cell, and eta = epsilon/(2 C (b - a)) makes the total error below epsilon
(`tendsto_cellSum`).
Counting points. For n > 0, when each cell has mass m/n, m != 0, and the last node is b, the
mean of all the samples is n/(n + 1) times the left sum divided by m, plus `f b/(n + 1)`. The
factor tends to one and the last term to zero (`tendsto_sampleMean_of_cellSum`).
Equal-mass cells. The cumulative mass `x |-> u.mass a x` is continuous, being the integral of a
continuous density with a varying upper end. If c > 0 bounds `u` below on [a, b],
then for a <= x <= y <= b the increment in mass from x to y is at least c (y - x).
The cumulative mass is therefore strictly increasing on [a, b]. The intermediate
value theorem pulls the equally spaced values back to grid points (`exists_massGrid`). The
same lower bound makes the mesh vanish: a cell of mass m/n has width at most m/(n c)
(`massGrid_mesh`).
Characterization. For one cell, squeeze `f` between the constants `f a - eta` and `f a + eta`;
monotonicity and the value on constants put `Q f` within (mass) times eta of (mass) times
`f a` (`IsIntegral.cell_bound`). Pasting adds the cells (`IsIntegral.sum_grid`). So `Q f a b`
is within epsilon of the left sums for fine equally spaced grids, that is, it is their limit
(`IsIntegral.tendsto_sum`); the weighted integral is also their limit, and limits are unique
(`weighted_integral_unique`).

## How the route compares with the literature

Statement. Convergence of left Riemann sums of a continuous function as the mesh goes to zero
is the basic theory of the Riemann integral. Compare [WikiRiemannSum2026] on Riemann
sums and [WikiRiemannStieltjes2026] on continuously differentiable integrators.

If G(x) integrates g from a to x and g is continuous on [a,b] with a < b, the cell
weights in `cellSum` are increments of G. Its derivative on the interior is g and
the corresponding one-sided derivatives hold at a and b. The theorem
`tendsto_stieltjes` treats equal cells and assumes continuous f and g on [a,b]
and an integrator p with ordinary derivative g at every point of [a,b],
including both endpoints. Under these assumptions the left sums against p
converge to the integral of the product f g.

For equal cells, integrating the usual pointwise bound on the left-rule error
for a K-Lipschitz function gives K (b - a)^2/(2n). The proof of `leftSum_error`
uses K (b - a)/n throughout each cell in place of K (x - left end). The resulting
bound K (b - a)^2/n is twice the integrated bound for the same K. We read no written proof of
`tendsto_cellSum` and compare no route for it; the uniform continuity argument above is the
standard way to prove that continuous functions are Riemann integrable.

Equal-mass grids. [GrossmanGrossmanKatz1983], Section 1.5, p. 8, and Section 4.5,
pp. 40-41, gives the mean over equally weighted cells using both endpoints.
See also [GrossmanEtAl1980], Section 2.9, pp. 24-25, and Section 3.9, pp. 44-45,
and [Gro1981], Section 2.9, pp. 20-21. For a continuous function on [a,b] with
a < b and a positive continuous density, the unweighted sample mean on an
equal-mass grid tends to the weighted average. The alternative takes a weighted
mean on an equally spaced grid. Lean counts n cells and n+1 nodes, proves
that a grid exists for n > 0 and supplies the mesh estimate used for convergence.

A second way to see the limit is to set H(x) = `u.mass a x`/`u.mass a b` and let h be
`f` composed with the inverse of H on [0, 1]; an equal-mass grid has nodes H^(-1)(i/n). The
first n samples with weight 1/n form an ordinary left Riemann sum for h, and the mean of all
n + 1 samples is that sum times n/(n + 1) plus h(1)/(n + 1), so it has the same limit.
Substituting t = H(x) gives the weighted average by the quantile change of variable.

Characterization. [GrossmanKatz1972], Section 6.6, pp. 43-44, states uniqueness
from values on constants, order and pasting. [GrossmanGrossmanKatz1983] gives
the weighted average counterpart in Sections 1.2 and 1.5, pp. 3-4 and 7-9.
Multiplying that average by the positive mass gives the weighted integral,
as in [Gro1981], Section 2.12, p. 25. For ordered endpoints one can also
divide the integral laws by the mass to recover the three average laws.
The proof here goes directly through cell bounds and left sums.
Compare two other formulations.
[CavalcanteTodorov2008] (Lemma 3.1 in section 3) assumes a continuous density `rho`,
additivity `I x y + I y z = I x z` for every ordering of the three points, and the local formula
`I x (x + h) = rho x * h + r(h)` with `r(h)/h` tending to zero; it shows that at most one such
two-variable function `I` exists. Additivity makes `I x (x + h)/h` the difference quotient of
`I a x`, so that function has derivative `rho`; a function with zero derivative is constant,
and no partitions are used. [Merkle2015] (section 2)
axiomatizes the integral as a linear functional with a positivity condition, and proves mean
value theorems, not our uniqueness. Our hypotheses differ from the first (values on constants,
order, and pasting for ordered intervals, with the mass given), and our route, a limit of left
sums with an epsilon estimate, differs from the first source's argument. For a fixed
`f` one could try to apply their lemma to `I x y = Q f x y`, extended to reversed intervals by
changing sign and set to zero on the diagonal. Continuity makes the largest change of `f` on a
cell of width |h| tend to zero, while the cell mass is at most a constant times |h|, so the
error in replacing `Q f x (x+h)` by `f x` times the signed cell mass,
divided by |h|, tends to zero. For nonzero h with x and x+h in [a,b],
continuity of u at x gives `u.mass x (x+h) / h` tending to `u x`. This gives
the expansion with `rho = u f` in the interior and the one-sided versions at the
endpoints. This last comparison is informal. Lean uses sums.

## References

* [GrossmanEtAl1980] Jane Grossman, Michael Grossman and Robert Katz, The First Systems of
  Weighted Differential and Integral Calculus, first printing, July 1980.
* [GrossmanKatz1972] M. Grossman and R. Katz, Non-Newtonian Calculus, Lee Press, 1972,
  fourth printing, 1978, ISBN 0912938013.
* [GrossmanGrossmanKatz1983] J. Grossman, M. Grossman and R. Katz, Averages: A New Approach,
  Archimedes Foundation, first printing, 1983.
* [Gro1981] Jane Grossman, Meta-Calculus: Differential and Integral, first printing, July 1981.
* [WikiRiemannSum2026] Wikipedia, "Riemann sum", Left rule and Connection with integration.
  https://en.wikipedia.org/wiki/Special:PermanentLink/1367425751
* [WikiRiemannStieltjes2026] Wikipedia, "Riemann-Stieltjes integral", Differentiable g.
  https://en.wikipedia.org/wiki/Special:PermanentLink/1386900886
* [CavalcanteTodorov2008] R. Cavalcante and T. D. Todorov, "A Lost Theorem: Definite Integrals
  in Asymptotic Setting", American Mathematical Monthly 115 (2008), arXiv:0804.3156.
* [Merkle2015] M. Merkle, "An axiomatic integral and a multivariate mean value theorem",
  arXiv:1506.05551 (2015).
-/
noncomputable section
open MeasureTheory Set Filter Topology

namespace GK.Partitions

variable {a b : ℝ} {n : ℕ} {s : ℕ → ℝ} {f g : ℝ → ℝ}

/-- A grid of `n` cells from `a` to `b`: `s 0 = a`, `s n = b`, and `s` is nondecreasing on the
indices `0` to `n`. Only indices from zero through `n` matter; later values are unconstrained. -/
structure IsGrid (a b : ℝ) (n : ℕ) (s : ℕ → ℝ) : Prop where
  start : s 0 = a
  finish : s n = b
  mono : ∀ {i j}, i ≤ j → j ≤ n → s i ≤ s j

/-- Every grid point `s i` with `i <= n` lies in `[a, b]`: `a = s 0 <= s i <= s n = b` by
monotonicity. -/
theorem IsGrid.mem (hs : IsGrid a b n s) {i : ℕ} (hi : i ≤ n) :
    s i ∈ Icc a b :=
  ⟨hs.start ▸ hs.mono (Nat.zero_le i) hi, hs.finish ▸ hs.mono hi le_rfl⟩

/-- Each cell `[s i, s (i+1)]` with `i < n` lies in `[a, b]`, because both of its ends are grid
points. -/
theorem IsGrid.cell (hs : IsGrid a b n s) {i : ℕ} (hi : i < n) :
    Icc (s i) (s (i+1)) ⊆ Icc a b :=
  Icc_subset_Icc (hs.mem hi.le).1 (hs.mem hi).2

/-- A function continuous on `[a, b]` is interval integrable over each cell of a grid: it is
continuous, hence integrable, on the smaller closed interval. -/
theorem IsGrid.integrable (hs : IsGrid a b n s) (hf : ContinuousOn f (Icc a b))
    {i : ℕ} (hi : i < n) : IntervalIntegrable f volume (s i) (s (i+1)) :=
  (hf.mono (hs.cell hi)).intervalIntegrable_of_Icc (hs.mono (Nat.le_succ i) hi)

/-- A weighted left sum. The density `g` may change sign. It is the sum over the `n` cells of
(the integral of `g` over the cell) times the value of `f` at the left end of the cell. With
`g = 1` and equal cells this is the usual left Riemann sum. -/
def cellSum (g f : ℝ → ℝ) (n : ℕ) (s : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (∫ x in s i..s (i+1), g x) * f (s i)

/-- The absolute error on one cell is at most its length times the density bound times the
oscillation of the sampled function. If `p <= q`, `g` and `f` are continuous on `[p, q]`,
`|g| <= C` there and `|f p - f x| <= eta`
there, then `(integral of g) * f p` differs from the integral of `g f` by at most `C * eta * (q - p)`.
The difference is the integral of `g x * (f p - f x)`, whose integrand is at most `C * eta` in absolute
value. -/
theorem cell_error {p q C η : ℝ} (hpq : p ≤ q)
    (hg : ContinuousOn g (Icc p q)) (hf : ContinuousOn f (Icc p q))
    (hC : ∀ x ∈ Icc p q, |g x| ≤ C)
    (hη : ∀ x ∈ Icc p q, |f p - f x| ≤ η) :
    |(∫ x in p..q, g x) * f p - (∫ x in p..q, g x * f x)| ≤ C * η * (q - p) := by
  -- Write the difference as one integral over the cell. The integral of `g` times `f p` is the
  -- integral of `g x * f p` (a constant factor comes out of an integral), and subtracting the
  -- integral of `g f` leaves the integral of `g x * f p - g x * f x`. Both integrands are
  -- continuous on the cell, hence integrable.
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub
    (f := fun x => g x * f p) (g := fun x => g x * f x)
    ((hg.mul continuousOn_const).intervalIntegrable_of_Icc hpq)
    ((hg.mul hf).intervalIntegrable_of_Icc hpq)]
  -- Pass to the norm, and write the length `q - p` as `|q - p|` (the cell has nonnegative
  -- length).
  rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hpq)]
  -- An integral of a function whose norm is at most `C eta` has norm at most `C eta` times the
  -- length of the interval; it remains to bound the integrand.
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  -- At a point `x` of the cell, `|g x * (f p - f x)| = |g x| * |f p - f x| <= C * eta`, by the
  -- bound on the density and the bound on the oscillation (`mul_le_mul`, all factors nonnegative).
  intro x hx
  rw [uIoc_of_le hpq] at hx
  have h : x ∈ Icc p q := Ioc_subset_Icc_self hx
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact mul_le_mul (hC x h) (hη x h) (abs_nonneg _) ((abs_nonneg _).trans (hC x h))

/-- A global error estimate valid also for nonuniform grids. On a grid from `a` to `b`, assume `g` and
`f`
are continuous on `[a, b]`, `|g| <= C` there, and each sample `f (s i)` is within `eta` of `f` on its
cell. Then the left sum differs from the integral of `g f` by at most `C * eta * (b - a)`. The integral
is split over the cells, `cell_error` is applied to each cell, and the cell lengths add up to `b - a`. -/
theorem error_bound (hs : IsGrid a b n s)
    (hg : ContinuousOn g (Icc a b)) (hf : ContinuousOn f (Icc a b))
    {C η : ℝ} (hC : ∀ x ∈ Icc a b, |g x| ≤ C)
    (hη : ∀ i < n, ∀ x ∈ Icc (s i) (s (i+1)), |f (s i) - f x| ≤ η) :
    |cellSum g f n s - (∫ x in a..b, g x * f x)| ≤ C * η * (b - a) := by
  -- The integral over `[a, b]` is the sum of the integrals over the cells (additivity over
  -- adjacent intervals); the grid endpoints are `a` and `b`.
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x => g x * f x) (a := s) (n := n) (fun _ hi => hs.integrable (hg.mul hf) hi)
  rw [hs.start, hs.finish] at hsplit
  -- Subtract cell by cell: the difference is a sum of cell errors, and the absolute value of a
  -- sum is at most the sum of the absolute values (triangle inequality).
  rw [cellSum, ← hsplit, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  -- The cell lengths telescope: the sum of `s (i+1) - s i` is `s n - s 0 = b - a`, so
  -- `C * eta * (b - a)` is the sum of `C * eta` times the cell length.
  have hsum : C * η * (b - a) =
      ∑ i ∈ Finset.range n, C * η * (s (i+1) - s i) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub, hs.start, hs.finish]
  rw [hsum]
  -- Compare the two sums cell by cell: each cell is bounded by `cell_error`, using continuity and
  -- the bounds restricted to that cell.
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact cell_error (hs.mono (Nat.le_succ i) hi') (hg.mono (hs.cell hi'))
    (hf.mono (hs.cell hi')) (fun x hx => hC x (hs.cell hi' hx)) (hη i hi')

/-- For every `delta > 0`, all increments `S n (i+1) - S n i` with `i < n` are below `delta` for all
sufficiently large `n`. For nondecreasing grids these increments are the cell widths, so the condition
says the largest width tends to zero, with no hypothesis on the relative lengths of neighboring cells. -/
def VanishingMesh (S : ℕ → ℕ → ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ i < n, S n (i+1) - S n i < δ

/-- Left sums with a continuous density converge to the integral of the product. If `g` and `f`
are continuous on `[a, b]` with `a < b`, and `S n` is a grid with `n` cells for each `n > 0` whose
mesh vanishes, then `cellSum g f n (S n)` tends to the integral of `g f` over `[a, b]`. The
grids need not be equally spaced. The proof is the estimate `error_bound` plus uniform
continuity of `f`. -/
theorem tendsto_cellSum (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hf : ContinuousOn f (Icc a b))
    {S : ℕ → ℕ → ℝ} (hs : ∀ n > 0, IsGrid a b n (S n)) (hm : VanishingMesh S) :
    Tendsto (fun n => cellSum g f n (S n)) atTop (𝓝 (∫ x in a..b, g x * f x)) := by
  -- A continuous function on a closed bounded interval is bounded (extreme value theorem). Take
  -- `C = |K| + 1`, a positive bound for `|g|`.
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let C := |K| + 1
  have hC : 0 < C := by unfold C; positivity
  have hcb : ∀ x ∈ Icc a b, |g x| ≤ C := by
    intro x hx
    rw [← Real.norm_eq_abs]
    exact (hK x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  -- Fix epsilon > 0; we must show the sums are within epsilon of the integral for large `n`.
  -- Choose `eta = epsilon/(2 C (b - a))`, so that `C eta (b - a) = epsilon/2`.
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hw : 0 < b - a := sub_pos.mpr hab
  let η := ε / 2 / (C * (b - a))
  have hη : 0 < η := by unfold η; positivity
  -- `f` is uniformly continuous on `[a, b]` (continuous on a compact set, Heine-Cantor): there
  -- is `delta > 0` such that points of `[a, b]` less than `delta` apart have `f` values less than
  -- `eta` apart.
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
  -- For all large `n`, `n > 0` (so the grid exists) and every cell is narrower than `delta`.
  filter_upwards [eventually_gt_atTop 0, hm δ hδ] with n hn hnδ
  have hgrid := hs n hn
  rw [Real.dist_eq]
  -- Apply `error_bound` with this eta. Two goals remain: the oscillation hypothesis, and
  -- `C eta (b - a) < epsilon`.
  refine lt_of_le_of_lt (error_bound hgrid hg hf hcb (η := η) ?_) ?_
  -- Oscillation hypothesis: a point `x` of the `i`-th cell is within the cell width of the left
  -- end `s i`, which is below `delta`, so `|f (s i) - f x| < eta` by uniform continuity.
  · intro i hi x hx
    rw [← Real.dist_eq]
    apply le_of_lt
    apply huc _ (hgrid.mem hi.le) _ (hgrid.cell hi hx)
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact lt_of_le_of_lt (sub_le_sub_right hx.2 _) (hnδ i hi)
  -- `C eta (b - a) = epsilon/2`, which is below `epsilon`.
  · calc
      C * η * (b - a) = ε / 2 := by unfold η; field_simp
      _ < ε := half_lt_self hε

/-- Equally spaced partition in real coordinates: `node a b n i = a + i * ((b - a)/n)`, so for `n > 0`
the
nodes start at `a`, end at `b`, and have signed step `(b - a)/n`. When `n = 0` only index `0` is used,
and the function returns `a` at every index. -/
def node (a b : ℝ) (n i : ℕ) : ℝ := a + i * ((b - a) / n)

/-- The first node is `a`: the offset `0 * ((b - a)/n)` vanishes. -/
@[simp] theorem node_zero : node a b n 0 = a := by simp [node]

/-- For `n > 0` the `n`-th node is `b`: `a + n * ((b - a)/n) = b`. -/
theorem node_end (hn : 0 < n) : node a b n n = b := by
  have h : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [node, mul_div_cancel₀ _ h, add_sub_cancel]

/-- Consecutive nodes differ by `(b - a)/n`: the multiple `i` of the step grows by one. -/
theorem node_step (a b : ℝ) (n i : ℕ) :
    node a b n (i+1) - node a b n i = (b - a) / n := by
  simp only [node, Nat.cast_add, Nat.cast_one]
  ring

/-- For `a < b` and `n > 0` the nodes form a grid: they start at `a`, end at `b`, and are
nondecreasing because the step `(b - a)/n` is nonnegative. -/
theorem node_isGrid (hab : a < b) (hn : 0 < n) : IsGrid a b n (node a b n) where
  start := node_zero
  finish := node_end hn
  mono h _ := add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h) (div_nonneg (sub_nonneg.mpr hab.le) (Nat.cast_nonneg _))) _

/-- The equally spaced grids have vanishing mesh: the step `(b - a)/n` tends to zero as `n` grows,
so eventually it is below any positive `delta`. -/
theorem node_mesh (a b : ℝ) : VanishingMesh (node a b) := by
  intro δ hδ
  -- A fixed number divided by `n` tends to 0 as `n` tends to infinity.
  have h : Tendsto (fun n : ℕ => (b - a) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_lt_const hδ] with n hn i _
  rw [node_step]
  exact hn

/-- The sum of left samples times the common cell width: the ordinary left Riemann sum of `f`
over `[a, b]` with `n` equal cells. -/
def leftSum (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ((b - a) / n) * f (node a b n i)

/-- The mean of the `n+1` samples including both endpoints of a grid: the sum of `f (s i)` for
`i = 0` to `n`, divided by `n + 1`. -/
def sampleMean (f : ℝ → ℝ) (n : ℕ) (s : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range (n+1), f (s i)) / ((n : ℝ) + 1)

/-- The ordinary left Riemann sums of a continuous `f` on `[a, b]` with `a < b`, using `n` equal
cells, tend to the integral of `f`. This is `tendsto_cellSum` with `g = 1` on the equally spaced
grids. -/
theorem tendsto_leftSum (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (leftSum f a b) atTop (𝓝 (∫ t in a..b, f t)) := by
  -- Apply `tendsto_cellSum` with `g = 1` and the equally spaced grids, whose mesh vanishes.
  have h := tendsto_cellSum hab (g := fun _ => 1) continuousOn_const hf
    (fun _ hn => node_isGrid hab hn) (node_mesh a b)
  -- With `g = 1` the integral over a cell is its width `(b - a)/n`, so `cellSum` is `leftSum`.
  simpa [cellSum, intervalIntegral.integral_const, smul_eq_mul, node_step, leftSum] using h

/-- For `a < b`, left sums of the density `u` over `n` equal cells of `[a, b]` tend to
the interval mass `u.mass a b` as `n` tends to infinity. -/
theorem tendsto_mass (u : Weight) (hab : a < b) :
    Tendsto (leftSum u a b) atTop (𝓝 (u.mass a b)) :=
  tendsto_leftSum hab u.cont.continuousOn

/-- For `a < b` and `f` continuous on `[a, b]`, left sums of the product `u f` over `n`
equal cells tend to the weighted integral `u.integral f a b` as `n` tends to infinity. -/
theorem tendsto_weightedSum (u : Weight) (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (leftSum (fun x => u x * f x) a b) atTop (𝓝 (u.integral f a b)) :=
  tendsto_leftSum hab (u.cont.continuousOn.mul hf)

open scoped NNReal in
/-- A finite error guarantee, in the real coordinates used by the calculus. The estimate is valid for any
supplied Lipschitz bound; it need not be sharp. If `a < b` and `f` is `K`-Lipschitz on `[a, b]`, the
left sum with `n > 0` equal cells differs from the integral by at most `K (b - a)^2/n`. It is
`error_bound` with `g = 1`, `C = 1` and oscillation `K (b - a)/n` on each cell. -/
theorem leftSum_error {K : ℝ≥0} (hab : a < b) (hf : LipschitzOnWith K f (Icc a b))
    (hn : 0 < n) :
    |leftSum f a b n - (∫ t in a..b, f t)| ≤ (K : ℝ) * (b - a) ^ 2 / n := by
  have grid := node_isGrid hab hn
  -- Oscillation on a cell: for `x` in the `i`-th cell, the Lipschitz condition gives
  -- `|f (s i) - f x| <= K * |s i - x| <= K * (b - a)/n`, since `x` is within one step of the left
  -- end `s i`.
  have hlocal : ∀ i < n, ∀ x ∈ Icc (node a b n i) (node a b n (i+1)),
      |f (node a b n i) - f x| ≤ K * ((b - a) / n) := by
    intro i hi x hx
    rw [← Real.dist_eq]
    refine (hf.dist_le_mul _ (grid.mem hi.le) x (grid.cell hi hx)).trans ?_
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact (sub_le_sub_right hx.2 _).trans_eq (node_step a b n i)
  have h := error_bound grid (g := fun _ => 1) continuousOn_const hf.continuousOn
    (C := 1) (fun _ _ => by simp) hlocal
  -- Rewrite the target `K (b - a)^2/n` as `K ((b - a)/n) * (b - a)`, which is `eta (b - a)`;
  -- `ring` checks that identity.
  rw [show (K : ℝ) * (b - a) ^ 2 / n = K * ((b - a) / n) * (b - a) by ring]
  simpa [cellSum, intervalIntegral.integral_const, smul_eq_mul, node_step, leftSum] using h

/-- Passing from `n` left samples to `n+1` samples, with equal cell masses `m/n`, preserves the limiting
mean. Setting: each cell of the `n`-th grid has `g`-mass `m/n` (`m != 0`) and the grid ends at `b`. For
`n > 0`, `cellSum g f n (S n)` is `m/n` times the sum of `f (S n i)` over `i < n`; the mean over `i = 0`
through `n` is therefore `n/(n + 1)` times that cell sum divided by `m`, plus `f b/(n + 1)`. If
`cellSum` tends to `L`, the mean tends to `L/m`. -/
theorem tendsto_sampleMean_of_cellSum {S : ℕ → ℕ → ℝ} {m L : ℝ}
    (hm : m ≠ 0) (hend : ∀ n > 0, S n n = b)
    (heq : ∀ n > 0, ∀ i < n, (∫ x in S n i..S n (i+1), g x) = m / n)
    (h : Tendsto (fun n => cellSum g f n (S n)) atTop (𝓝 L)) :
    Tendsto (fun n => sampleMean f n (S n)) atTop (𝓝 (L / m)) := by
  -- Combine limits: `cellSum/m` tends to `L/m`, the factor `n/(n + 1)` tends to 1, and
  -- `f b/(n + 1)` tends to 0, so `(cellSum/m) * (n/(n + 1)) + f b/(n + 1)` tends to `L/m`.
  have h' := ((h.div_const m).mul (tendsto_natCast_div_add_atTop (1 : ℝ))).add
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (f b))
  rw [mul_one, mul_zero, add_zero] at h'
  -- It remains to show this combination is the sample mean for every large `n`.
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Each cell has mass `m/n`, so `cellSum` is `m/n` times the sum of `f` at the left ends.
  have hsum : cellSum g f n (S n) = m / n * ∑ i ∈ Finset.range n, f (S n i) := by
    rw [cellSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [heq n hn i (Finset.mem_range.mp hi)]
  -- Let `Sigma` be the sum over the first `n` samples. Split off the final sample `f (S n n) = f b`.
  -- Since `m != 0` and `n > 0`, `field_simp` cancels `(m/n)/m` against the `n` in `n/(n + 1)`, leaving
  -- `(Sigma + f b)/(n + 1)`.
  rw [hsum, sampleMean, Finset.sum_range_succ, hend n hn]
  field_simp

/-- Averages taken over all the points of an arithmetic partition: for continuous `f` on
`[a, b]` with `a < b`, the mean of `f` over the `n + 1` equally spaced points tends to the integral
of `f` divided by `b - a`. -/
theorem tendsto_sampleMean (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => sampleMean f n (node a b n)) atTop
      (𝓝 ((∫ t in a..b, f t) / (b - a))) := by
  -- Use `tendsto_sampleMean_of_cellSum` with `g = 1` and `m = b - a`: each cell then has mass
  -- `(b - a)/n`. The two remaining goals are the cell masses and the convergence of the left sums.
  apply tendsto_sampleMean_of_cellSum (g := fun _ => 1) (b := b)
    (sub_pos.mpr hab).ne' (fun _ hn => node_end hn)
  -- Cell mass: the integral of the constant 1 over a cell is its width `(b - a)/n`.
  · intro n _ i _
    simp [intervalIntegral.integral_const, smul_eq_mul, node_step]
  -- Convergence of the left sums, by `tendsto_cellSum` with `g = 1`.
  · simpa only [one_mul] using tendsto_cellSum hab (g := fun _ => 1) continuousOn_const hf
      (fun _ hn => node_isGrid hab hn) (node_mesh a b)

/-- Left sums recover changes measured against a differentiable path. Use `f = v`, `p = h`,
`g = deriv h` for *Meta-Calculus*, Section 2.4, p. 13. Let `a < b` and suppose
`f` and `g` are continuous on `[a, b]` and `p` has derivative `g x` at every `x` in `[a, b]`. On equal
subdivisions, the sum of each left value of `f` times the corresponding increment of `p` tends to the
integral of `f g`. The increment of `p` over a cell is the integral of `g` over it. -/
theorem tendsto_stieltjes (hab : a < b) (hf : ContinuousOn f (Icc a b))
    {p : ℝ → ℝ} (hp : ∀ x ∈ Icc a b, HasDerivAt p (g x) x)
    (hg : ContinuousOn g (Icc a b)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n,
      f (node a b n i) * (p (node a b n (i+1)) - p (node a b n i))) atTop
      (𝓝 (∫ x in a..b, f x * g x)) := by
  -- Apply `tendsto_cellSum` to the density `g` and the sample `f` on the equally spaced grids,
  -- and swap the factors to match the integral of `f g`.
  have h := tendsto_cellSum hab hg hf (fun _ hn => node_isGrid hab hn) (node_mesh a b)
  simp_rw [mul_comm (g _) (f _)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have grid := node_isGrid hab hn
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  -- Each cell lies in `[a, b]`, where `p` has derivative `g`.
  have dh : ∀ x ∈ uIcc (node a b n i) (node a b n (i+1)), HasDerivAt p (g x) x := by
    rw [uIcc_of_le (grid.mono (Nat.le_succ i) hi')]
    exact fun x hx => hp x (grid.cell hi' hx)
  -- Fundamental theorem of calculus on the cell: the integral of `g` over it is
  -- `p (right end) - p (left end)`; `g` is continuous, hence integrable on the cell.
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dh (grid.integrable hg hi'), mul_comm]

/-- A positive continuous density supplies the weights for all `n+1` samples: the sum of
`u (s i) * f (s i)` for `i = 0` to `n`, divided by the sum of `u (s i)`. -/
def weightedMean (u : Weight) (f : ℝ → ℝ) (n : ℕ) (s : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range (n+1), u (s i) * f (s i)) / (∑ i ∈ Finset.range (n+1), u (s i))

/-- A positive continuous density has a positive lower bound `c` on `[a, b]`, so the mass of any
subinterval `[p, q]` of `[a, b]` is at least `c * (q - p)`. A continuous function attains its
minimum on a closed bounded interval, and the minimum is positive. -/
private theorem lower_bound (u : Weight) (hab : a < b) :
    ∃ c > 0, ∀ p q, a ≤ p → q ≤ b → p ≤ q → c * (q-p) ≤ u.mass p q := by
  -- The extreme value theorem gives a point `x` where `u` is smallest on `[a, b]`; `u x > 0`.
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) u.cont.continuousOn
  refine ⟨u x, u.pos x, fun p q hp hq hpq => ?_⟩
  -- On `[p, q]` we have `u >= u x`, so the integral of `u` is at least the integral of the
  -- constant `u x` (monotonicity of the integral).
  have h := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => u x) hpq
    intervalIntegrable_const (u.cont.intervalIntegrable p q)
    (fun _ hy => hx (Icc_subset_Icc hp hq hy))
  -- The integral of a constant is the constant times the length.
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
  exact h

/-- The mass of `[a, b]` is nonzero when `a < b`: it is at least `c * (b - a) > 0` by the lower
bound. -/
private theorem mass_ne (u : Weight) (hab : a < b) : u.mass a b ≠ 0 := by
  obtain ⟨c, hc, h⟩ := lower_bound u hab
  exact ((mul_pos hc (sub_pos.mpr hab)).trans_le (h a b le_rfl le_rfl hab.le)).ne'

/-- The weighted mean over the `n + 1` equally spaced points tends to the weighted average `u.average f a
b`, for `f` continuous on `[a, b]`, `a < b`. Divide both sums by `n + 1` to express the quotient as the
sample mean of `u f` divided by the sample mean of `u`; both sample means converge by
`tendsto_sampleMean`. -/
theorem tendsto_weightedMean (u : Weight) (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => weightedMean u f n (node a b n)) atTop (𝓝 (u.average f a b)) := by
  -- The limit of the sample mean in the denominator, the average of `u` over `[a, b]`, is nonzero:
  -- positive mass over positive length.
  have hw : (∫ t in a..b, u t) / (b - a) ≠ 0 :=
    div_ne_zero (mass_ne u hab) (sub_pos.mpr hab).ne'
  -- The sample mean of `u f` tends to `(integral of u f)/(b - a)` and that of `u` to
  -- `(integral of u)/(b - a)`; the quotient of the sequences tends to the quotient of the limits,
  -- which is allowed since the second limit is nonzero.
  have h := (tendsto_sampleMean hab (u.cont.continuousOn.mul hf)).div
    (tendsto_sampleMean hab u.cont.continuousOn) hw
  -- Cancel the common factor `1/(b - a)`: the quotient of the limits is `u.average f a b`.
  rw [div_div_div_cancel_right₀ (sub_pos.mpr hab).ne'] at h
  -- For each `n` the quotient of the two sample means is `weightedMean`: both sums are divided
  -- by `n + 1`, which cancels; the cancellation needs `n + 1 != 0`, checked by `positivity`.
  refine h.congr ?_
  intro n
  simp only [Pi.div_apply, sampleMean, weightedMean]
  apply div_div_div_cancel_right₀
  positivity

/-- Equal mass cells, which need not have equal Euclidean length. For `n > 0` the value of each mass is
forced by additivity of the integral: `n` cells of equal mass add up to the whole mass `u.mass a b`, so
each has mass `u.mass a b / n`. For `n = 0` there are no cells to constrain. -/
structure IsMassGrid (u : Weight) (a b : ℝ) (n : ℕ) (s : ℕ → ℝ) : Prop
    extends IsGrid a b n s where
  equal : ∀ i < n, u.mass (s i) (s (i+1)) = u.mass a b / n

/-- The cumulative mass is additive: `mass a y - mass a x = mass x y`. Oriented interval integrals
satisfy
`mass a x + mass x y = mass a y` for any order of the three points; rearranging gives the claim. -/
private theorem primitive_diff (u : Weight) (a x y : ℝ) :
    u.mass a y - u.mass a x = u.mass x y := by
  rw [sub_eq_iff_eq_add, add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (u.cont.intervalIntegrable a x) (u.cont.intervalIntegrable x y)).symm

/-- The cumulative mass `x |-> u.mass a x` is strictly increasing, because each increment is at
least `c * (y - x) > 0` by the lower bound. -/
private theorem primitive_strict (u : Weight) (a : ℝ) : StrictMono (u.mass a) := by
  intro x y hxy
  -- Positive lower bound `c` for `u` (`lower_bound`) and the increment identity
  -- `mass a y - mass a x = mass x y >= c (y - x) > 0`.
  obtain ⟨c, hc, h⟩ := lower_bound u hxy
  rw [← sub_pos, primitive_diff]
  exact (mul_pos hc (sub_pos.mpr hxy)).trans_le (h x y le_rfl le_rfl hxy.le)

/-- Existence needs no global surjectivity of the cumulative mass function.
Only its image on the given interval is used. For `a < b` and `n > 0` there is a grid whose `n`
cells all have mass `u.mass a b / n`. The cumulative mass is continuous and strictly increasing,
so by the intermediate value theorem each equally spaced value between `0` and the total mass
is the cumulative mass of some point of `[a, b]`; those points form the grid. -/
theorem exists_massGrid (u : Weight) (hab : a < b) (hn : 0 < n) :
    ∃ s, IsMassGrid u a b n s := by
  -- The cumulative mass is strictly increasing, so it is injective and order preserving.
  have hmono := primitive_strict u a
  -- It is also continuous, being a primitive of a continuous function.
  have hc : Continuous (u.mass a) :=
    intervalIntegral.continuous_primitive (fun p q => u.cont.intervalIntegrable p q) a
  -- The target values: `n + 1` equally spaced numbers from `0` (the mass of `[a, a]`) to the
  -- total mass, an ordinary grid (`node_isGrid`).
  let t := node (u.mass a a) (u.mass a b) n
  have ht : IsGrid (u.mass a a) (u.mass a b) n t := node_isGrid (hmono hab) hn
  -- For each index `i <= n` the intermediate value theorem gives a point `x` of `[a, b]` whose
  -- cumulative mass is `t i`, because `t i` lies between the values at `a` and at `b`. For
  -- `i > n` the statement is vacuous and `b` is used as a placeholder.
  have hpre : ∀ i : ℕ, ∃ x : ℝ, i ≤ n → u.mass a x = t i := by
    intro i
    by_cases hi : i ≤ n
    · obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab.le hc.continuousOn (ht.mem hi)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨b, fun h => (hi h).elim⟩
  -- Define `s i` to be such a point.
  choose s hs using hpre
  -- Check the grid axioms and the equal masses. Injectivity gives the endpoints. Strict increase lets us
  -- infer the order of the nodes from the order of their cumulative masses. Subtracting successive
  -- cumulative masses gives each cell's mass.
  refine ⟨s, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  -- `s 0 = a`: both points have cumulative mass `t 0 = 0`.
  · exact hmono.injective ((hs 0 (Nat.zero_le n)).trans ht.start)
  -- `s n = b`: both points have cumulative mass `t n`, the total mass.
  · exact hmono.injective ((hs n le_rfl).trans ht.finish)
  -- Monotone: `s i <= s j` because their cumulative masses satisfy `t i <= t j`.
  · intro i j hij hj
    rw [← hmono.le_iff_le, hs i (hij.trans hj), hs j hj]
    exact ht.mono hij hj
  -- Equal masses: the mass of the `i`-th cell is `mass a (s (i+1)) - mass a (s i) = t (i+1) - t i`,
  -- which is the step `(total mass)/n` of the equally spaced values (`node_step`).
  · intro i hi
    rw [← primitive_diff u a, hs (i+1) hi, hs i hi.le]
    unfold t
    rw [node_step]
    simp [Weight.mass]

/-- It is enough to know that the cell masses coincide; summation recovers their common value. If all `n
>
0` cell masses equal some `k`, they add up to the total mass, so `n * k = u.mass a b` and `k = u.mass a
b / n`. -/
theorem IsMassGrid.of_equal {u : Weight} (hs : IsGrid a b n s) (hn : 0 < n)
    {k : ℝ} (heq : ∀ i < n, u.mass (s i) (s (i+1)) = k) : IsMassGrid u a b n s := by
  -- The cell masses add up to the mass of `[a, b]` (additivity over adjacent intervals).
  have hsum : ∑ i ∈ Finset.range n, u.mass (s i) (s (i+1)) = u.mass a b := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := s) (n := n)
      (fun i hi => hs.integrable u.cont.continuousOn hi)
    rw [hs.start, hs.finish] at h
    exact h
  -- All terms equal `k`, so the sum is `n * k`; hence `n * k` is the total mass.
  rw [Finset.sum_congr rfl (g := fun _ => k) (fun i hi => heq i (Finset.mem_range.mp hi)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] at hsum
  -- Therefore `k = u.mass a b / n`, as an equal-mass grid requires.
  exact ⟨hs, fun i hi => (heq i hi).trans
    ((eq_div_iff (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne').mpr hsum)⟩

/-- In an equal-mass grid over `a < b` every cell has positive width: its mass
`u.mass a b / n` is positive, and cumulative mass is strictly increasing. -/
theorem IsMassGrid.strict {u : Weight} (hs : IsMassGrid u a b n s)
    (hab : a < b) {i : ℕ} (hi : i < n) : s i < s (i+1) := by
  -- The total mass is positive: the integral of a positive continuous function over a
  -- nondegenerate interval.
  have hpos : 0 < u.mass a b :=
    intervalIntegral.integral_pos hab u.cont.continuousOn (fun x _ => (u.pos x).le)
      ⟨a, left_mem_Icc.mpr hab.le, u.pos a⟩
  -- `s i < s (i+1)` holds exactly when the cumulative masses compare the same way, that is, when
  -- the mass of the cell is positive; and that mass is `u.mass a b / n`.
  rw [← (primitive_strict u a).lt_iff_lt, ← sub_pos, primitive_diff, hs.equal i hi]
  exact div_pos hpos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi))

/-- A canonical family of equal-mass grids, chosen by `Classical.choose` from
`exists_massGrid` when `a < b` and `0 < n`, and arbitrary (constant `a`) otherwise. Only
positive cell counts and strictly increasing endpoints are used by the limit theorems. -/
def massGrid (u : Weight) (a b : ℝ) (n : ℕ) : ℕ → ℝ :=
  if h : a < b ∧ 0 < n then (exists_massGrid u h.1 h.2).choose else fun _ => a

/-- For `a < b` and `n > 0` the chosen grid `massGrid u a b n` is an equal-mass grid. -/
theorem massGrid_spec (u : Weight) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    IsMassGrid u a b n (massGrid u a b n) := by
  rw [massGrid, dif_pos ⟨hab, hn⟩]
  exact (exists_massGrid u hab hn).choose_spec

/-- All equal-mass grids agree through the final index. Induction on `i`: the points `s i`
and `t i` agree, both next cells have the same mass, and the cumulative mass from `t i` is
strictly increasing, so the next points agree. -/
theorem IsMassGrid.unique {u : Weight} {t : ℕ → ℝ} (hs : IsMassGrid u a b n s)
    (ht : IsMassGrid u a b n t) {i : ℕ} (hi : i ≤ n) : s i = t i := by
  -- Induction on the index. At index 0 both grids start at `a`.
  induction i with
  | zero => exact hs.start.trans ht.start.symm
  | succ i ih =>
    -- Both `(i+1)`-st cells have mass `u.mass a b / n`, so the masses of `[s i, s (i+1)]` and
    -- `[t i, t (i+1)]` are equal.
    have h := (hs.equal i hi).trans (ht.equal i hi).symm
    rw [ih (Nat.le_of_succ_le hi)] at h
    -- By the induction hypothesis the cells start at the same point `t i`. The mass from `t i`
    -- is strictly increasing, hence injective, so the right ends agree.
    exact (primitive_strict u (t i)).injective h

/-- On a compact interval a positive continuous density has a positive minimum. Hence a small mass also
forces a small cell width. Let `c > 0` be the minimum of `u` on `[a, b]`. A cell of width `w` has mass
at least `c * w`, so an equal-mass cell has width at most `u.mass a b / (n * c)`, which tends to zero
uniformly over the cells. -/
theorem massGrid_mesh {u : Weight} (hab : a < b) {S : ℕ → ℕ → ℝ}
    (hs : ∀ n > 0, IsMassGrid u a b n (S n)) : VanishingMesh S := by
  -- Positive lower bound `c` for the density (`lower_bound`).
  obtain ⟨c, hc, h⟩ := lower_bound u hab
  intro δ hδ
  -- The cell mass `u.mass a b / n` tends to 0.
  have hm : Tendsto (fun n : ℕ => u.mass a b / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  -- For large `n`, the cell mass is below `c * delta`.
  filter_upwards [eventually_gt_atTop 0, hm.eventually_lt_const (mul_pos hc hδ)]
    with n hn hnδ i hi
  have grid := hs n hn
  -- A cell of width `w` has mass at least `c * w`.
  have hcell := h _ _ (grid.mem hi.le).1 (grid.mem hi).2 (grid.mono (Nat.le_succ i) hi)
  rw [grid.equal i hi] at hcell
  -- Hence `c * w <= mass < c * delta`, so `w < delta` (divide by `c > 0`).
  exact lt_of_mul_lt_mul_left (hcell.trans_lt hnδ) hc.le

/-- Let `a < b` and let `f` be continuous on `[a, b]`. On a family of equal-mass grids for `u`, the sums
of
`(u.mass a b / n) * f (S n i)` for `i < n` tend to the weighted integral `u.integral f a b`. This is
`tendsto_cellSum` with `g = u`, in which every cell integral of `u` equals `u.mass a b / n`. -/
theorem tendsto_massGrid_sum {u : Weight} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    {S : ℕ → ℕ → ℝ} (hs : ∀ n > 0, IsMassGrid u a b n (S n)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, u.mass a b / n * f (S n i)) atTop
      (𝓝 (u.integral f a b)) := by
  -- Apply `tendsto_cellSum` with `g = u`; the grids have vanishing mesh by `massGrid_mesh`.
  have h := tendsto_cellSum hab u.cont.continuousOn hf
    (fun _ hn => (hs _ hn).toIsGrid) (massGrid_mesh hab hs)
  -- For `n > 0`, each cell integral of `u` equals `u.mass a b / n`, so the two sums agree.
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (fun w => w * f (S n i)) ((hs n hn).equal i (Finset.mem_range.mp hi))

/-- The unweighted sample mean on equal-mass grids has the very same limit as the weighted sample mean on
equal-width grids: for `a < b` and continuous `f` on `[a, b]` both tend to `u.average f a b`. This is
`tendsto_sampleMean_of_cellSum` with `g = u` and `m = u.mass a b`. -/
theorem tendsto_massGrid_mean {u : Weight} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    {S : ℕ → ℕ → ℝ} (hs : ∀ n > 0, IsMassGrid u a b n (S n)) :
    Tendsto (fun n => sampleMean f n (S n)) atTop (𝓝 (u.average f a b)) := by
  exact tendsto_sampleMean_of_cellSum (g := u) (b := b) (mass_ne u hab)
    (fun n hn => (hs n hn).finish) (fun n hn => (hs n hn).equal)
    (tendsto_cellSum hab u.cont.continuousOn hf (fun _ hn => (hs _ hn).toIsGrid)
      (massGrid_mesh hab hs))

/-- The same continuous weighted average can be obtained in two ways.
The first sequence weights the samples, while the second moves the nodes. -/
theorem two_weighted_limits (u : Weight) (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => weightedMean u f n (node a b n)) atTop (𝓝 (u.average f a b)) ∧
    Tendsto (fun n => sampleMean f n (massGrid u a b n)) atTop (𝓝 (u.average f a b)) :=
  ⟨tendsto_weightedMean u hab hf, tendsto_massGrid_mean hab hf (massGrid_spec u hab)⟩

/-- Compare *Meta-Calculus*, Section 2.4, p. 13.
For a < b, assume f is differentiable at each point of [a,b]
and its derivative is continuous on that interval. Sampling v at each left argument,
rather than at the path value, gives sums converging to the v-weighted integral of f'. -/
theorem tendsto_metaChange (v : Weight) (hab : a < b)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hc : ContinuousOn (deriv f) (Icc a b)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n,
      v (node a b n i) * (f (node a b n (i+1)) - f (node a b n i))) atTop
      (𝓝 (v.integral (deriv f) a b)) :=
  tendsto_stieltjes hab v.cont.continuousOn (fun x hx => (hd x hx).hasDerivAt) hc

/-! ### Generated scales

Convergence on the value scale means convergence after decoding with `β.symm`.
There is no ambient continuity requirement on the generators themselves.
-/
section Generated

variable {A B : Type*} (α : Scale A) (β : Scale B) (F : A → B) (r t : A)

/-- The points of the alpha-partition of the alpha-interval from `r` to `t`: for `0 <= i <= n`, `point
alpha
r t n i` encodes the `i`-th equally spaced coordinate between `alpha.symm r` and `alpha.symm t`. The
formula also accepts `i > n`, which lies outside the partition. -/
def point (n i : ℕ) : A := α (node (α.symm r) (α.symm t) n i)

/-- The partition starts at `r`: the first coordinate is `alpha.symm r`, whose encoding is `r`. -/
@[simp] theorem point_start (n : ℕ) : point α r t n 0 = r := by simp [point]

/-- For `n > 0` the partition ends at `t`: encoding the last coordinate `alpha.symm t` gives `t`. -/
theorem point_end (hn : 0 < n) : point α r t n n = t := by simp [point, node_end hn]

/-- The generated difference of consecutive points is `alpha` applied to the signed coordinate step
`(alpha.symm t - alpha.symm r)/n`: equal steps in coordinates are equal generated steps. -/
theorem point_step (n i : ℕ) :
    sub α (point α r t n (i+1)) (point α r t n i) =
      α ((α.symm t - α.symm r) / n) := by simp [point, sub, node_step]

/-- Decode each left sample with `beta.symm`, multiply by the common signed coordinate step, sum the real
products, and encode the sum with `beta`: in coordinates this is the left sum of the coordinate
function. -/
def starSum (n : ℕ) : B :=
  β (∑ i ∈ Finset.range n,
    ((α.symm t - α.symm r) / n) * β.symm (F (point α r t n i)))

/-- Decode the `n + 1` samples with `beta.symm`, take their arithmetic mean, and encode it with `beta`;
the
last sample is included. -/
def starMean (n : ℕ) : B :=
  β ((∑ i ∈ Finset.range (n+1), β.symm (F (point α r t n i))) / ((n : ℝ) + 1))

/-- Compare *Non-Newtonian Calculus*, Section 6.6, p. 43. If `r`
precedes `t` in the generated order and the coordinate function of `F` is continuous on the coordinate
interval, the generated sums `starSum`, decoded with `beta.symm`, tend to the decoded generated
integral. It is `tendsto_leftSum` read in coordinates. -/
theorem tendsto_integral (hrt : lt α r t)
    (hc : ContinuousOn (coord α β F) (Icc (α.symm r) (α.symm t))) :
    Tendsto (fun n => β.symm (starSum α β F r t n)) atTop (𝓝 (β.symm (integral α β F r t))) := by
  simp only [starSum, integral, Equiv.symm_apply_apply]
  exact tendsto_leftSum hrt hc

/-- Compare *Non-Newtonian Calculus*, Section 6.4, p. 41, and
*Averages*, section 4.2. Under the same hypotheses the generated means `starMean` over the `n + 1`
points, decoded with `beta.symm`, tend to the decoded generated average. It is `tendsto_sampleMean` read
in coordinates. -/
theorem tendsto_average (hrt : lt α r t)
    (hc : ContinuousOn (coord α β F) (Icc (α.symm r) (α.symm t))) :
    Tendsto (fun n => β.symm (starMean α β F r t n)) atTop (𝓝 (β.symm (average α β F r t))) := by
  simp only [starMean, average, Equiv.symm_apply_apply]
  simpa only [sampleMean, point, coord] using tendsto_sampleMean hrt hc

/-- Compare *Averages*, Section 4.5, pp. 40-41. Suppose `coord alpha
beta
W = u.w` for a positive continuous density `u`, `alpha.symm r < alpha.symm t`, and `coord alpha beta F`
is continuous on that closed coordinate interval. The weighted sample means of the decoded values over
the `n + 1` points of the generated partition then converge to `u.average` of the coordinate function
over that interval. It is `tendsto_weightedMean` read in coordinates. -/
theorem tendsto_weighted_average (W : A → B) (u : Weight)
    (hu : coord α β W = u.w) (hrt : lt α r t)
    (hc : ContinuousOn (coord α β F) (Icc (α.symm r) (α.symm t))) :
    Tendsto (fun n =>
      (∑ i ∈ Finset.range (n+1), β.symm (W (point α r t n i)) * β.symm (F (point α r t n i))) /
      (∑ i ∈ Finset.range (n+1), β.symm (W (point α r t n i)))) atTop
      (𝓝 (u.average (coord α β F) (α.symm r) (α.symm t))) := by
  -- Apply `tendsto_weightedMean` to the coordinate function, unfold the weighted mean, and
  -- replace `u` by the coordinates of `W` using `hu`; the result is the claim.
  have h := tendsto_weightedMean u hrt hc
  unfold weightedMean at h
  rw [← hu] at h
  exact h

/-- The generated weighted integral. Suppose the coordinates of `W` form the density `u`, the coordinate
of
`r` is strictly below that of `t`, and the coordinate function of `F` is continuous on the closed
coordinate interval. Then the sums `starSum` for the generated products of `W` and `F`, decoded with
`beta.symm`, tend to `u.integral` of the coordinate function of `F`. It is `tendsto_weightedSum` read in
coordinates. -/
theorem tendsto_weighted_integral (W : A → B) (u : Weight)
    (hu : coord α β W = u.w) (hrt : lt α r t)
    (hc : ContinuousOn (coord α β F) (Icc (α.symm r) (α.symm t))) :
    Tendsto (fun n => β.symm (starSum α β (fun x => mul β (W x) (F x)) r t n)) atTop
      (𝓝 (u.integral (coord α β F) (α.symm r) (α.symm t))) := by
  -- Apply `tendsto_weightedSum` to the coordinate function and replace `u` by the coordinates
  -- of `W`. The generated product `mul beta` decodes to the ordinary product, which is what `simpa`
  -- unfolds to match the sums.
  have h := tendsto_weightedSum u hrt hc
  rw [← hu] at h
  simpa only [starSum, point, mul, Equiv.symm_apply_apply, leftSum, coord] using h

end Generated

/-! ### Characterization by three laws

An alternative interval rule need only integrate constants correctly,
preserve order and paste adjacent intervals. No linearity or continuity
of the rule is required. The proof forces it to be the limit of the same
left sums as the ordinary weighted integral.
-/

section Uniqueness

/-- An interval operator: it assigns a real number `Q f a b` to a real function `f` and endpoints `a`,
`b`.
The three laws below specify the behavior used to characterize interval integrals on continuous
functions. -/
abbrev Operator := (ℝ → ℝ) → ℝ → ℝ → ℝ

/-- The three laws of an integral with interval mass `mu`. For `a < b`: `Q` sends the constant function
`k`
to `mu a b * k` (`constant`); `Q` preserves the pointwise order of functions continuous on `[a, b]`
(`monotone`); and `Q` is additive over adjacent intervals `a < b < c` for `f` continuous on `[a, c]`
(`paste`). No linearity is assumed. -/
structure IsIntegral (μ : ℝ → ℝ → ℝ) (Q : Operator) : Prop where
  constant : ∀ {a b : ℝ}, a < b → ∀ k : ℝ, Q (fun _ => k) a b = μ a b * k
  monotone : ∀ {a b : ℝ} {f g : ℝ → ℝ}, a < b →
    ContinuousOn f (Icc a b) → ContinuousOn g (Icc a b) →
    (∀ x ∈ Icc a b, f x ≤ g x) → Q f a b ≤ Q g a b
  paste : ∀ {a b c : ℝ} {f : ℝ → ℝ}, a < b → b < c → ContinuousOn f (Icc a c) →
    Q f a b + Q f b c = Q f a c

variable {μ : ℝ → ℝ → ℝ} {Q : Operator}

/-- For `f` continuous on `[a, b]`, pasting extends to any grid from `a` to `b` with at least one cell
and
strictly increasing points: the sum of `Q f` over the cells is `Q f a b`. Induction on the number `k` of
cells: the first `k + 1` cells are the first `k` cells, covering `[s 0, s k]`, pasted with the next one.
-/
theorem IsIntegral.sum_grid (hQ : IsIntegral μ Q) (hf : ContinuousOn f (Icc a b))
    (hs : IsGrid a b n s) (hn : 0 < n) (hstep : ∀ i < n, s i < s (i+1)) :
    ∑ i ∈ Finset.range n, Q f (s i) (s (i+1)) = Q f a b := by
  -- Claim: for `0 < k <= n` the sum over the first `k` cells is `Q f (s 0) (s k)`.
  have aux (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
      ∑ i ∈ Finset.range k, Q f (s i) (s (i+1)) = Q f (s 0) (s k) := by
    induction k with
    | zero => exact absurd hk (lt_irrefl _)
    | succ k ih =>
      -- Split the last cell off the sum.
      rw [Finset.sum_range_succ]
      -- If `k = 0` there is a single cell and nothing to prove. Otherwise use the induction
      -- hypothesis for the first `k` cells, then the paste law for `[s 0, s k]` and `[s k, s (k+1)]`
      -- (both nondegenerate by strict increase); `f` is continuous on their union.
      rcases k.eq_zero_or_pos with rfl | hk'
      · simp
      · rw [ih hk' (Nat.le_of_succ_le hkn)]
        have h0k := (hstep 0 hn).trans_le (hs.mono hk' (Nat.le_of_succ_le hkn))
        exact hQ.paste h0k (hstep _ hkn) (hf.mono
          (Icc_subset_Icc (hs.mem (Nat.zero_le n)).1 (hs.mem hkn).2))
  -- Take `k = n`; the grid endpoints are `a` and `b`.
  simpa only [hs.start, hs.finish] using aux n hn le_rfl

/-- On a cell with `a < b`, suppose `f` is continuous on `[a, b]` and stays within `eta` of its left
value
`f a`. Then `Q f a b` is within `mu a b * eta` of `mu a b * f a`. Squeeze `f` between the constants `f a
- eta` and `f a + eta`: monotonicity compares `Q f` with `Q` of each constant, and the law on constants
evaluates those as `mu a b * (f a - eta)` and `mu a b * (f a + eta)`. -/
theorem IsIntegral.cell_bound (hQ : IsIntegral μ Q) (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) {η : ℝ} (hη : ∀ x ∈ Icc a b, |f a - f x| ≤ η) :
    |μ a b * f a - Q f a b| ≤ μ a b * η := by
  -- Lower constant: `f a - eta <= f` on the cell, so `Q` of that constant is at most `Q f`.
  have hl := hQ.monotone (f := fun _ => f a - η) hab continuousOn_const hf
    (fun x hx => sub_le_comm.mp (abs_sub_le_iff.mp (hη x hx)).1)
  -- Upper constant: `f <= f a + eta` on the cell, so `Q f` is at most `Q` of that constant.
  have hu := hQ.monotone (g := fun _ => f a + η) hab hf continuousOn_const
    (fun x hx => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hη x hx)).2)
  -- Evaluate `Q` on the constants with the law on constants.
  rw [hQ.constant hab, mul_sub] at hl
  rw [hQ.constant hab, mul_add] at hu
  -- The two inequalities say `mu f a - Q f <= mu eta` and `Q f - mu f a <= mu eta`; `linarith`
  -- derives each from `hl` and `hu`.
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- If `Q` satisfies the three laws for `u.mass`, `a < b`, and `f` is continuous on `[a, b]`, then
`cellSum
u f n (node a b n)` tends to `Q f a b`. Pasting writes `Q f a b` as a sum over the cells, `cell_bound`
compares each cell with its left sample, and uniform continuity makes the oscillation on cells small, so
the total error is at most (total mass) times `eta`. -/
theorem IsIntegral.tendsto_sum (u : Weight) (hQ : IsIntegral u.mass Q)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => cellSum u f n (node a b n)) atTop (𝓝 (Q f a b)) := by
  -- The total mass is positive: a positive continuous integrand on a nondegenerate interval.
  have hpos : 0 < u.mass a b :=
    intervalIntegral.integral_pos hab u.cont.continuousOn (fun x _ => (u.pos x).le)
      ⟨a, left_mem_Icc.mpr hab.le, u.pos a⟩
  -- Fix epsilon > 0 and choose `eta = epsilon/(2 * total mass)`, so that (total mass) times
  -- `eta` is `epsilon/2`.
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / 2 / u.mass a b
  have hη : 0 < η := div_pos (half_pos hε) hpos
  -- `f` is uniformly continuous on `[a, b]`: points less than `delta` apart have `f` values
  -- less than `eta` apart.
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
  -- For large `n`, `n > 0` and the equal cells are narrower than `delta`.
  filter_upwards [eventually_gt_atTop 0, node_mesh a b δ hδ] with n hn hmesh
  -- The equally spaced grid `p`, with strictly increasing points.
  let p := node a b n
  have hp : IsGrid a b n p := node_isGrid hab hn
  have hs (i : ℕ) (_ : i < n) : p i < p (i+1) := by
    rw [← sub_pos, node_step]
    exact div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
  -- The cell masses add up to the total mass.
  have hsum : ∑ i ∈ Finset.range n, u.mass (p i) (p (i+1)) = u.mass a b := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := n)
      (fun i hi => hp.integrable u.cont.continuousOn hi)
    rw [hp.start, hp.finish] at h
    exact h
  -- Write `Q f a b` as the sum of `Q f` over the cells (`sum_grid`) and subtract it from the
  -- left sum cell by cell.
  rw [Real.dist_eq, ← hQ.sum_grid hf hp hn hs, cellSum, ← Finset.sum_sub_distrib]
  -- Triangle inequality over the cells, then bound the `i`-th difference by (mass of the cell)
  -- times `eta`; that leaves two goals.
  refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun i => u.mass (p i) (p (i+1)) * η) ?_)) ?_
  -- Each cell: `cell_bound` applies, because inside a cell (width below `delta`) `f` stays
  -- within `eta` of its left value, by uniform continuity.
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    apply hQ.cell_bound (hs i hi') (hf.mono (hp.cell hi'))
    intro x hx
    rw [← Real.dist_eq]
    apply le_of_lt
    apply huc _ (hp.mem hi'.le) _ (hp.cell hi' hx)
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact lt_of_le_of_lt (sub_le_sub_right hx.2 _) (hmesh i hi')
  -- The sum of (cell mass) times `eta` is (total mass) times `eta`, which is `epsilon/2`,
  -- below `epsilon`.
  · rw [← Finset.sum_mul, hsum, show u.mass a b * η = ε / 2 from
      mul_div_cancel₀ _ hpos.ne']
    exact half_lt_self hε

/-- The weighted integral obeys the three laws for its own mass, so the characterization
applies to it: it is the sort of operator the theorems below single out. -/
theorem weighted_integral_laws (u : Weight) : IsIntegral u.mass u.integral where
  -- Law on constants: the integral of `u * k` over `[a, b]` is (the mass) times `k`, since a
  -- constant factor comes out of the integral.
  constant _ k := intervalIntegral.integral_mul_const k u.w
  -- Order: `f <= g` and `u >= 0` give `u f <= u g` pointwise, and integrals preserve order
  -- (`intervalIntegral.integral_mono_on`); the products are continuous, hence integrable.
  monotone {a b f g} hab hf hg hfg :=
    intervalIntegral.integral_mono_on hab.le
      ((u.cont.continuousOn.mul hf).intervalIntegrable_of_Icc hab.le)
      ((u.cont.continuousOn.mul hg).intervalIntegrable_of_Icc hab.le)
      (fun x hx => mul_le_mul_of_nonneg_left (hfg x hx) (u.pos x).le)
  -- Pasting: the integral of `u f` over `[a, c]` is the integral over `[a, b]` plus the integral
  -- over `[b, c]` (additivity over adjacent intervals).
  paste {a b c f} hab hbc hf := by
    have hc := u.cont.continuousOn.mul hf
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono (Icc_subset_Icc_right hbc.le)).intervalIntegrable_of_Icc hab.le)
      ((hc.mono (Icc_subset_Icc_left hab.le)).intervalIntegrable_of_Icc hbc.le)

/-- Characterization of the weighted integral: any operator `Q` with the three laws for the mass
`u.mass` equals `u.integral f a b` for `f` continuous on `[a, b]`, `a < b`. Both are the
limit of the same left sums (`IsIntegral.tendsto_sum` and `tendsto_cellSum`), and limits are
unique. -/
theorem weighted_integral_unique (u : Weight) (hQ : IsIntegral u.mass Q)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) : Q f a b = u.integral f a b :=
  tendsto_nhds_unique (hQ.tendsto_sum u hab hf) (tendsto_cellSum hab u.cont.continuousOn hf
    (fun _ hn => node_isGrid hab hn) (node_mesh a b))

/-- The case of unit density: an operator with the three laws for the length `mu a b = b - a`
is the ordinary integral of a continuous function over `[a, b]`, `a < b`. No linearity or
continuity of `Q` is assumed. -/
theorem ordinary_integral_unique (hQ : IsIntegral (fun r t => t - r) Q)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) : Q f a b = ∫ x in a..b, f x := by
  -- The length `b - a` is the mass of the constant weight 1.
  have hu : Weight.unit.mass = fun r t => t - r := by
    funext r t
    simp [Weight.mass, Weight.unit, smul_eq_mul]
  -- View the length as that mass and apply `weighted_integral_unique` with unit density;
  -- `simpa` unfolds the weighted integral of the unit weight to the ordinary integral.
  rw [← hu] at hQ
  simpa [Weight.integral, Weight.unit] using weighted_integral_unique Weight.unit hQ hab hf

variable {A B : Type*}

/-- The real-coordinate operator of a generated operator `T`. To apply `T` to a real function `g`, turn
`g`
into a function on the generated scales by sending `x` to `beta (g (alpha.symm x))`; use `alpha r` and
`alpha t` as the endpoints given to `T`, then apply `beta.symm` to its result. -/
def decodeIntegral (α : Scale A) (β : Scale B) (T : (A → B) → A → A → B) : Operator :=
  fun g r t => β.symm (T (lift α β g) (α r) (α t))

/-- Characterization of the generated integral: if `T` obeys the three laws in coordinates for
ordinary length (`IsIntegral (fun r t => t - r) (decodeIntegral alpha beta T)`), then `T F r t` equals
the generated integral `integral alpha beta F r t` whenever `r` precedes `t` and the coordinate function
of `F` is continuous on the coordinate interval. Apply `beta.symm` to both sides, which is
injective, and use `ordinary_integral_unique`. -/
theorem generated_integral_unique (α : Scale A) (β : Scale B)
    (T : (A → B) → A → A → B)
    (hT : IsIntegral (fun r t => t - r) (decodeIntegral α β T))
    {F : A → B} {r t : A} (hrt : lt α r t)
    (hc : ContinuousOn (coord α β F) (Icc (α.symm r) (α.symm t))) :
    T F r t = integral α β F r t := by
  apply β.symm.injective
  simpa [decodeIntegral, integral] using ordinary_integral_unique hT hrt hc

/-- The weighted version of `generated_integral_unique`. Suppose the decoded operator obeys the three
laws
for `u.mass`, the coordinate of `r` is strictly below that of `t`, and the coordinate function of `F` is
continuous on the closed coordinate interval. Then `T F r t` is the encoding of the `u`-weighted
integral of that coordinate function. -/
theorem generated_weighted_integral_unique (α : Scale A) (β : Scale B) (u : Weight)
    (T : (A → B) → A → A → B) (hT : IsIntegral u.mass (decodeIntegral α β T))
    {F : A → B} {r t : A} (hrt : lt α r t)
    (hc : ContinuousOn (coord α β F) (Icc (α.symm r) (α.symm t))) :
    T F r t = β (u.integral (coord α β F) (α.symm r) (α.symm t)) := by
  -- Compare decoded values, where `weighted_integral_unique` applies.
  apply β.symm.injective
  simpa [decodeIntegral] using weighted_integral_unique u hT hrt hc

end Uniqueness

end GK.Partitions
