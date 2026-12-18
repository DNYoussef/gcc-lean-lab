import GrossmanKatz.Integral

/-! # The tangent defined by approximation
In Non-Newtonian Calculus §6.3, the tangent wins every pairwise comparison
against another uniform function through the point, sufficiently close to
the point. The neighborhood may depend on the competitor. We prove both
directions of the equivalence with differentiability.

## What this file proves

For two generators `alpha` (input) and `beta` (output), a function `f` and a point `a`, call a
function `through alpha beta a y d` the uniform function (the straight line in coordinates) through
the point `(a, y)` whose generated slope is `d`. The theorem `hasD_iff_tangent` says: `f` has
generated derivative `d` at `a` exactly when `TangentSlope alpha beta f d a` holds, that is, for
every other slope `e != d`, the line of slope `d` through `(a, f a)` is strictly closer to `f` than
the line of slope `e`, at every input whose real coordinate is close to `alpha.symm a` and different
from it. The distance is the vertical distance measured in the coordinates of `beta`, and the
neighbourhood is allowed to depend on the competitor `e`. Consequently the slope is unique
(`TangentSlope.unique`). Supporting facts: a function is uniform exactly when it is a line through
its own graph point `(a, f a)` (`isUniform_iff_through`), and the line of slope `d` has generated
derivative `d` (`through_hasD`).

## Idea of the argument

Write `a0 = alpha.symm a` and let `s` be the real coordinate of the line's slope. At a real input
coordinate `t != a0` the vertical error of the line through `(a, f a)` is `|g(t) - s| * |t - a0|`,
where `g(t)` is the real secant slope of the coordinate function of `f` from `a0` to `t`
(`error_eq`). Both errors share the factor `|t - a0| > 0`, so comparing the two lines is comparing
`|g(t) - beta.symm d|` with `|g(t) - beta.symm e|`. The real fact needed is then `closer_iff`: a
real function `u` tends to `d` along a filter exactly when, for every `m != d`, eventually `|u - d|
< |u - m|` (in the application, "eventually" means at every sufficiently nearby point other than the
base point). Forward, `|u - d| -> 0` while `|u - m| -> |d - m| > 0`. Backward, for `eps > 0` the
midpoints of `d` with `d + 2 eps` and with `d - 2 eps` are `d + eps` and `d - eps`; being closer to
`d` than to each of those two points places `u` strictly between the midpoints, so `u` is within
`eps` of `d`. With `hasD_iff_limit` (a generated derivative is the limit of the secant slopes) this
gives the theorem.

## How the route compares with the published one

Statement. That the tangent line is the best linear approximation of a function near a point
is stated without proof in the lead of [WikiDerivative2026] and in the section on the
relation with Taylor polynomials of [SubwikiTangent2026], which also says that any other line
through the point must cut across the curve (section "Tangent line and crossing the curve", no
proof). We did not find stated, in the sources consulted, the pairwise form used here (the
tangent beats every competitor of different slope, with a neighbourhood depending on the
competitor), nor its version for two generators. The original header above attributes the generated
tangent to Sect. 6.3 of the book [GrossmanKatz1972]; that section number is secondhand and was
not checked, the book was not opened, and a 1973 review quoted on its authors' site says it omits
all proofs. Route: we read no published proof of the
equivalence, so the verdict is "no published proof read". Our proof uses the ordinary
characterization of the derivative as a limit of difference quotients; `error_eq` followed by
`closer_iff` reduces the pairwise comparison to exactly that limit, which is `hasD_iff_limit`.

## References

* [GrossmanKatz1972] M. Grossman and R. Katz, "Non-Newtonian Calculus", Lee Press, 1972
  (original publication year), isbn:0912938013 (the authors' web site was read; the book was
  not opened for this file).
* [WikiDerivative2026] Wikipedia, "Derivative" (lead: tangent line as best linear approximation;
  opened 2026-12; the sections after the definition were not read verbatim).
* [SubwikiTangent2026] Calculus Subwiki, "Tangent line" (sections 2.2 and 2.3; opened 2026-12).
-/
noncomputable section
open Filter Topology Set
namespace GK
variable {A B : Type*} {α : Scale A} {β : Scale B} {f : A → B} {a : A} {d e : B}

/-- The line (uniform function) through the point `(a, y)` with generated slope `d`: in
coordinates `s |-> beta.symm y + beta.symm d * (s - alpha.symm a)`, encoded by `beta`. The
coordinate of the point `x` is read by `alpha.symm`, so `x = a` gives `y`. -/
def through (α : Scale A) (β : Scale B) (a : A) (y d : B) (x : A) : B :=
  β (β.symm y + β.symm d * (α.symm x - α.symm a))

/-- The line passes through its base point: at `x = a` the increment is zero and the value is
`y`. -/
@[simp] theorem through_self (α : Scale A) (β : Scale B) (a : A) (y d : B) :
    through α β a y d a = y := by simp [through]

/-- The line through `(a, y)` with slope `d` is the uniform function with coordinate slope
`beta.symm d` and intercept `beta.symm y - beta.symm d * alpha.symm a`. Expanding the
definition, the two coordinate expressions differ by a rearrangement checked by `ring`. -/
theorem through_uniform (α : Scale A) (β : Scale B) (a : A) (y d : B) :
    through α β a y d =
    uniform α β (β.symm d) (β.symm y - β.symm d * α.symm a) := by
  funext x
  simp only [through, uniform, lift, Equiv.apply_eq_iff_eq]
  ring

/-- The line of slope `d` has generated derivative `d` at every point (a uniform function
has constant derivative, `uniform_hasD`). -/
theorem through_hasD (α : Scale A) (β : Scale B) (a : A) (y d : B) (x : A) :
    HasD α β (through α β a y d) d x := by
  rw [through_uniform]
  simpa using uniform_hasD α β (β.symm d) (β.symm y - β.symm d * α.symm a) x

/-- Through `(a, f a)` the line whose slope is the secant gradient from `a` to `b != a` passes
through `(b, f b)`. In coordinates the secant slope times the increment `alpha.symm b - alpha.symm a`
is the rise, so the line arrives at the value of `f` at `b`. -/
theorem through_gradient (α : Scale A) (β : Scale B) (f : A → B) {a b : A} (hn : a ≠ b) :
    through α β a (f a) (gradient α β f a b) b = f b := by
  have h := sub_ne_zero.mpr (α.symm.injective.ne hn.symm)
  simp [through, gradient, div_mul_cancel₀ _ h]

/-- A function `f` is uniform exactly when it is a line through its own graph point `(a, f a)`:
`f` is uniform iff `f` equals the line through `(a, f a)` with some slope `d`. Forward, a uniform
function is `m * t + c` in coordinates and the slope is `beta m`; backward, a line is uniform
by `through_uniform`. -/
theorem isUniform_iff_through (α : Scale A) (β : Scale B) (f : A → B) (a : A) :
    IsUniform α β f ↔ ∃ d, f = through α β a (f a) d := by
  rw [isUniform_iff]
  constructor
  · rintro ⟨m, c, rfl⟩
    exact ⟨β m, by simp [through_uniform, uniform, lift]⟩
  · rintro ⟨d, hd⟩
    exact ⟨_, _, hd.trans (through_uniform α β a (f a) d)⟩

/-- A formulation using only strict local comparison of vertical errors.
Every possible competitor through (a,f a) is covered by isUniform_iff_through.
For each slope `e != d` the line of slope `d` is strictly closer to `f` than the line of
slope `e` at all points of some punctured neighbourhood of the coordinate of `a`; the
neighbourhood may depend on `e`. Distances are the absolute differences of the `beta`-coordinates
of the values at `alpha t`, with `t` the input coordinate. -/
def TangentSlope (α : Scale A) (β : Scale B) (f : A → B) (d : B) (a : A) : Prop :=
  ∀ e : B, e ≠ d → ∀ᶠ t in 𝓝[≠] (α.symm a),
    |coord α β f t - β.symm (through α β a (f a) d (α t))| <
    |coord α β f t - β.symm (through α β a (f a) e (α t))|

/-- The vertical error of the line of slope `d` is the absolute difference between the
coordinate secant slope and `beta.symm d`, multiplied by the horizontal distance
`|t - alpha.symm a|` (for `t` other than the coordinate of `a`). It follows by factoring the
signed error and then taking its absolute value: the secant slope times the increment cancels
the division, and `ring` collects terms. -/
private theorem error_eq (α : Scale A) (β : Scale B) (f : A → B) (a : A) (d : B)
    {t : ℝ} (ht : t ≠ α.symm a) :
    |coord α β f t - β.symm (through α β a (f a) d (α t))| =
      |coord α β (gradient α β f a) t - β.symm d| * |t - α.symm a| := by
  -- put the right side under one absolute value, then show the two arguments are equal:
  -- write `F = coord alpha beta f` and `a0 = alpha.symm a`: the secant slope times `t - a0` is
  -- `F t - F a0`; subtracting the line's rise `slope * (t - a0)` leaves the signed vertical error
  rw [← abs_mul]
  congr 1
  simp only [coord, through, gradient, Equiv.symm_apply_apply]
  rw [sub_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr ht)]
  ring

/-- A real-variable fact: `u` tends to `d` along a filter exactly when, for every `m != d`,
eventually `u` is strictly closer to `d` than to `m`. Forward: `|u - d| -> 0` and `|u - m| -> |d -
m| > 0` (`Tendsto.eventually_lt`). Backward: with `m = d + 2 eps` the inequality says `u` is closer
to `d` than to `d + 2 eps`, that is `u < d + eps` (the midpoint of `d` and `d + 2 eps`); with `m = d
- 2 eps` it says `u > d - eps`; together `|u - d| < eps`. -/
private theorem closer_iff {s : Filter ℝ} {u : ℝ → ℝ} {d : ℝ} :
    Tendsto u s (𝓝 d) ↔ ∀ m, m ≠ d → ∀ᶠ t in s, |u t - d| < |u t - m| := by
  constructor
  · intro h m hm
    have h1 := (h.sub (tendsto_const_nhds (x := d))).abs
    have h2 := (h.sub (tendsto_const_nhds (x := m))).abs
    exact h1.eventually_lt h2 (by simpa using abs_pos.mpr (sub_ne_zero.mpr hm.symm))
  · intro h
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    -- use the two competitors `d + 2 eps` and `d - 2 eps`; on the intersection of the two
    -- eventual sets `u t` is closer to `d` than to each of them, which pins `u t` to the
    -- interval `(d - eps, d + eps)`
    filter_upwards [h (d + 2*ε) (by linarith), h (d - 2*ε) (by linarith)] with t hr hl
    rw [Real.dist_eq, abs_lt]
    constructor
    -- suppose `u t - d <= -eps`; then `u t` is at least as close to `d - 2 eps` as to `d`,
    -- contradicting `hl` (case on the sign of `u t - (d - 2 eps)` to remove the absolute value)
    · by_contra! hn
      have ht := neg_le_abs (u t - d)
      rcases le_total 0 (u t - (d - 2*ε)) with hh | hh
      · rw [abs_of_nonneg hh] at hl; linarith
      · rw [abs_of_nonpos hh] at hl; linarith
    -- symmetric: `u t - d >= eps` contradicts `hr` for the competitor `d + 2 eps`
    · by_contra! hn
      have ht := le_abs_self (u t - d)
      rcases le_total 0 (u t - (d + 2*ε)) with hh | hh
      · rw [abs_of_nonneg hh] at hr; linarith
      · rw [abs_of_nonpos hh] at hr; linarith

/-- A generated derivative `d` exists at `a` exactly when the line of slope `d` through
`(a, f a)` beats the line of every other slope, on a punctured coordinate neighbourhood that
may depend on that slope. First rewrite the derivative as the
limit of the secant gradients (`hasD_iff_limit`) and apply `closer_iff` to it. Forward: for each
`e`, apply the comparison with `m = beta.symm e`, then multiply both sides by the positive
factor `|t - alpha.symm a|` (`mul_lt_mul_of_pos_right`) and convert to errors with
`error_eq`. Backward: given a competitor coordinate `m`, divide the error inequality by the same
positive factor (`lt_of_mul_lt_mul_right`). Direction of hypotheses: `e != d` is equivalent to
`beta.symm e != beta.symm d` since `beta.symm` is injective. -/
theorem hasD_iff_tangent : HasD α β f d a ↔ TangentSlope α β f d a := by
  -- a generated derivative is a limit of secant slopes (`hasD_iff_limit`); `closer_iff`
  -- restates that limit as the pairwise comparison with every other slope `m`
  rw [hasD_iff_limit, TendsTo, closer_iff]
  constructor
  · intro h e he
    filter_upwards [h (β.symm e) (β.symm.injective.ne he), self_mem_nhdsWithin] with t hte ht
    have hn : t ≠ α.symm a := ht
    rw [error_eq α β f a d hn, error_eq α β f a e hn]
    exact mul_lt_mul_of_pos_right hte (abs_pos.mpr (sub_ne_zero.mpr hn))
  -- backward: use the generated competitor `beta m`, which differs from `d` because decoding
  -- equality would force `m = beta.symm d`; then cancel the positive factor `|t - alpha.symm a|`
  · intro h m hm
    have hn : β m ≠ d := by
      intro he
      exact hm (by rw [← he, Equiv.symm_apply_apply])
    filter_upwards [h (β m) hn, self_mem_nhdsWithin] with t ht ht'
    have he : t ≠ α.symm a := ht'
    rw [error_eq α β f a d he, error_eq α β f a (β m) he, Equiv.symm_apply_apply] at ht
    exact lt_of_mul_lt_mul_right ht (abs_nonneg _)

/-- The tangent slope is unique: two slopes that both beat all competitors near `a` are generated
derivatives (`hasD_iff_tangent`), and generated derivatives are unique (`HasD.unique`). -/
theorem TangentSlope.unique (h : TangentSlope α β f d a) (k : TangentSlope α β f e a) :
    d = e := (hasD_iff_tangent.mpr h).unique (hasD_iff_tangent.mpr k)
end GK
