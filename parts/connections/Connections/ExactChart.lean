import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Exact charts for scalar autonomous equations

Let `f` be nonzero on a domain `D` and let `z` have derivative `1 / f` at every point
of `D`. Then `z` is an exact chart for `y' = f y`: along any solution that stays in
`D`, the value `z (y t)` moves at unit speed. In the chart the right-hand side is the
constant `1`, so one step of explicit Euler or of classical Runge-Kutta 4 is exact
there, for every nonnegative step on whose time interval the solution exists and stays in
`D`. These are identities in exact real arithmetic. They say
nothing about floating-point error, and they do not compare solvers.

On an open interval where `f` is continuous and nonzero, integrating `1 / f`
from a fixed point of the interval gives an exact chart there. The results
below start with a chart satisfying the two-sided derivative condition.

The six instances give a chart and a domain on which its derivative is certified; the
domains need not be maximal.

What is proved, in plain words. A chart `z` with `z' = 1 / f` turns the equation
`y' = f y` into `(z (y t))' = 1`. Three consequences follow. (1) By the mean value
theorem, `z (y t) - z (y s) = t - s` on any time interval where the solution stays in
`D`. (2) Hence one Euler step, `w + h * 1`, and one classical RK4 step, whose four slopes
are all `1`, reproduce `z (y (s + h))` exactly, for any step `h >= 0` (the solution must
stay in `D` on `[s, s + h]`). In both (1) and (2), Lean requires the two-sided
derivative of `y` to equal `f (y r)` at every time `r` in the closed interval,
including its endpoints. (3) Two charts for the same field differ by a constant on
each interval in the domain. Scaling the field by a nonzero `k` gives the chart
`z / k` on the same domain.
The step-size statement concerns the chart value `z (y t)`, not `y t` itself; recovering
`y` from its chart value requires an inverse of `z` on the branch containing the solution.

Idea of the argument. This is "separation of variables" in the language of coordinates:
if `dz/dy = 1 / f (y)`, then `dz/dt = (dz/dy) * (dy/dt) = (1 / f) * f = 1` by the chain
rule. A function with constant derivative changes by that constant times the elapsed time
(mean value theorem). A numerical step is exact in the chart because the slope there is
the constant `1`, so every stage of the method sees the same slope.

Comparison with the published route. The cited straightening theorems construct local coordinates
from the flow of a sufficiently regular vector field near a point where it is nonzero, in which
the field is constant ([Walcher2019], Theorem 1.4.5; [WikiStraightening2026]). The one-dimensional
form is textbook material: [Teschl2012] (Section 1.3, equations (1.20) to (1.22)) integrates `1 /
f` from the initial point on a branch where `f` is nonzero, and the resulting `F` satisfies `F (y
t) = t` when the initial time is zero. In the chart the field is the constant `1`, so Euler and
classical RK4 both add exactly the step length. Starting from the exact chart value, repeated
steps give the chart solution at every mesh time in the domain, which is an exact discretization
in the sense of [Cieslinski2009] (Section 1). Getting `y` back uses the inverse of the chart on
the chosen branch. The logistic example in [WikiSepVar2026] separates variables, `dy / (y (1 - y))
= dt`, and integrating the left side in `y` gives the chart `log (y / (1 - y))` used below. The
cited straightening proofs use the local flow to construct coordinates. Here `IsExactChart.sub_eq`
starts with a given chart and uses the chain rule and the mean value theorem to obtain an
elapsed-time identity along a given solution. Once the chart exists, the Euler and RK4 exactness
is two lines of arithmetic.

References.

* [Walcher2019] Sebastian Walcher, "Symmetries of Ordinary Differential Equations: A Short
  Introduction", arXiv:1911.01053v1, 2019. Theorem 1.4.5 and Remark 1.4.6,
  printed pp. 6-7 (PDF pages 8-9), on straightening via a local flow.
* [Teschl2012] Gerald Teschl, "Ordinary Differential Equations and Dynamical Systems",
  Graduate Studies in Mathematics 140, American Mathematical Society, 2012.
  See the author's preliminary version, Section 1.3, p. 9, equations (1.20)-(1.22).
* [Cieslinski2009] Jan L. Cieslinski, "On the exact discretization of the classical harmonic
  oscillator equation", arXiv:0911.3672v1, 2009. Section 1, p. 2.
* [WikiStraightening2026] Wikipedia contributors, "Straightening theorem for vector
  fields", Wikipedia, page read 2026-12-17 (no identifier). Statement and flow-based proof.
* [WikiSepVar2026] Wikipedia contributors, "Separation of variables", Wikipedia, page read
  2026-12-17 (no identifier). Section on ordinary differential equations, logistic example.
-/

noncomputable section

namespace Connections

/-- `z` is an exact chart for the field `f` on the domain `D`: on `D` the field is
nonzero and `z` has derivative `1 / f`. -/
structure IsExactChart (f z : Real -> Real) (D : Real -> Prop) : Prop where
  ne_zero : forall x, D x -> Ne (f x) 0
  hasDerivAt : forall x, D x -> HasDerivAt z (1 / f x) x

variable {f z : Real -> Real} {D : Real -> Prop}

/-- (a) On the domain, the chart derivative times the field is one. -/
theorem IsExactChart.deriv_mul (h : IsExactChart f z D) {x : Real} (hx : D x) :
    deriv z x * f x = 1 := by
  rw [(h.hasDerivAt x hx).deriv, one_div_mul_cancel (h.ne_zero x hx)]

/-- (b) Constant speed: along a solution of `y' = f y`, the chart moves at speed one.
Here `y` has derivative `f (y t)` at `t` and `y t` lies in the domain. This is the chain
rule: `(1 / f (y t)) * f (y t) = 1`, using that `f (y t)` is not zero. -/
theorem IsExactChart.hasDerivAt_comp (h : IsExactChart f z D) {y : Real -> Real} {t : Real}
    (hD : D (y t)) (hy : HasDerivAt y (f (y t)) t) :
    HasDerivAt (fun s => z (y s)) 1 t := by
  -- Chain rule: the derivative of `z o y` is `(1 / f (y t)) * f (y t)`.
  have k := (h.hasDerivAt (y t) hD).comp t hy
  -- That product is one because `f (y t)` is nonzero on the domain.
  rw [one_div_mul_cancel (h.ne_zero _ hD)] at k
  exact k

/-- A function with constant derivative `c` on `[s, t]` changes by `c * (t - s)`. This is
the mean value theorem: the derivative exists at every point of the closed interval, so
`g` is continuous there. If `s = t` both increments are zero. If `s < t`, the mean value
theorem gives an interior point where the derivative equals the average slope
`(g t - g s) / (t - s)`, which must therefore be `c`. -/
theorem sub_eq_mul_of_hasDerivAt {g : Real -> Real} {c s t : Real} (hst : s <= t)
    (hg : forall r, s <= r -> r <= t -> HasDerivAt g c r) : g t - g s = c * (t - s) := by
  -- If `s = t` both sides are zero. Otherwise `s < t` and the mean value theorem applies.
  rcases eq_or_lt_of_le hst with e | e
  . rw [e]; ring
  -- Second case `s < t`: differentiable at each point of `[s, t]` implies continuous on it.
  . have hc : ContinuousOn g (Set.Icc s t) := fun r hr =>
      (hg r hr.1 hr.2).continuousAt.continuousWithinAt
    -- The mean value theorem gives a point `r` where the derivative `c` equals the
    -- average slope.
    cases exists_hasDerivAt_eq_slope (f := g) (f' := fun _ => c) e hc
        (fun r hr => hg r hr.1.le hr.2.le) with
    | intro r hr =>
      have q : c = (g t - g s) / (t - s) := hr.2
      -- Clear the denominator (nonzero as `s < t`) and rearrange: `g t - g s = c * (t - s)`.
      rw [eq_div_iff (sub_pos.mpr e).ne'] at q
      linarith

/-- (c) The chart value advances by exactly the elapsed time: if on `[s, t]` the solution
stays in the domain and solves `y' = f y`, then `z (y t) - z (y s) = t - s`. By
`hasDerivAt_comp` the chart value has constant derivative one, and the mean value theorem
turns that into an exact increment. -/
theorem IsExactChart.sub_eq (h : IsExactChart f z D) {y : Real -> Real} {s t : Real}
    (hst : s <= t) (hy : forall r, s <= r -> r <= t -> D (y r) /\ HasDerivAt y (f (y r)) r) :
    z (y t) - z (y s) = t - s := by
  -- On `[s, t]` the chart value has derivative one at every point, so its increment is
  -- `1 * (t - s)`.
  have k := sub_eq_mul_of_hasDerivAt (g := fun r => z (y r)) (c := 1) hst
    (fun r h1 h2 => h.hasDerivAt_comp (hy r h1 h2).1 (hy r h1 h2).2)
  simpa only [one_mul] using k

/-- One explicit Euler step for the autonomous equation `w' = g w`: from `w`, move along
the slope `g w` for a step of length `h`. -/
def eulerStep (g : Real -> Real) (h w : Real) : Real := w + h * g w

/-- One classical Runge-Kutta 4 step for the autonomous equation `w' = g w`: four slope
samples `k1` to `k4` (at the initial state, at two midpoint estimates formed with the preceding slopes, and
at an
endpoint estimate formed with the third slope) combined with weights `1, 2, 2, 1` out of six. -/
def rk4Step (g : Real -> Real) (h w : Real) : Real :=
  let k1 := g w
  let k2 := g (w + h / 2 * k1)
  let k3 := g (w + h / 2 * k2)
  let k4 := g (w + h * k3)
  w + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)

/-- (c) In the chart the field is the constant one, and one Euler step of any
nonnegative size reproduces the exact chart value. The solution must stay in the domain
and solve the equation on `[s, s + dt]`. The step applied is Euler for the chart equation
`w' = 1` (that is, `w + dt`), not Euler applied to `y' = f y`. -/
theorem IsExactChart.euler_exact (h : IsExactChart f z D) {y : Real -> Real} {s dt : Real}
    (hdt : 0 <= dt)
    (hy : forall r, s <= r -> r <= s + dt -> D (y r) /\ HasDerivAt y (f (y r)) r) :
    z (y (s + dt)) = eulerStep (fun _ => 1) dt (z (y s)) := by
  -- The exact increment of the chart over `[s, s + dt]` is `dt` (needs `s <= s + dt`).
  have k := h.sub_eq (by linarith) hy
  -- The Euler step is `z (y s) + dt * 1`; linear arithmetic combines it with the increment.
  simp only [eulerStep]
  linarith

/-- (c) The same for one classical Runge-Kutta 4 step. With the constant field one, all
four slopes are `1`, so the step adds `dt / 6 * (1 + 2 + 2 + 1) = dt`, which is again the
exact chart increment. -/
theorem IsExactChart.rk4_exact (h : IsExactChart f z D) {y : Real -> Real} {s dt : Real}
    (hdt : 0 <= dt)
    (hy : forall r, s <= r -> r <= s + dt -> D (y r) /\ HasDerivAt y (f (y r)) r) :
    z (y (s + dt)) = rk4Step (fun _ => 1) dt (z (y s)) := by
  -- The exact increment of the chart over `[s, s + dt]` is `dt`.
  have k := h.sub_eq (by linarith) hy
  -- Unfolded, the step is `z (y s) + dt / 6 * 6`, equal to `z (y s) + dt` (linear in `dt`).
  simp only [rk4Step]
  linarith

/-- Two exact charts for the same field differ by a constant on any interval inside
the domain. Shifting a chart by a constant is therefore not a new choice. The proof applies
the mean value theorem to the difference `z - z'`, whose derivative is `1 / f - 1 / f = 0`. -/
theorem IsExactChart.sub_eq_sub {z' : Real -> Real} (h : IsExactChart f z D)
    (h' : IsExactChart f z' D) {a b : Real} (hab : a <= b)
    (hD : forall x, a <= x -> x <= b -> D x) : z b - z a = z' b - z' a := by
  -- The difference `z - z'` has derivative `1 / f x - 1 / f x = 0` at each point of `[a, b]`,
  -- so it has zero increment.
  have k := sub_eq_mul_of_hasDerivAt (g := fun x => z x - z' x) (c := 0) hab
    (fun r h1 h2 => by
      have e := (h.hasDerivAt r (hD r h1 h2)).sub (h'.hasDerivAt r (hD r h1 h2))
      rw [sub_self] at e
      exact e)
  simp only [zero_mul] at k
  linarith

/-- Adding a constant to an exact chart gives an exact chart: a constant has derivative
zero, so the derivative `1 / f` is unchanged. -/
theorem IsExactChart.add_const (h : IsExactChart f z D) (c : Real) :
    IsExactChart f (fun x => z x + c) D where
  ne_zero := h.ne_zero
  hasDerivAt x hx := (h.hasDerivAt x hx).add_const c

/-- Scaling the field by a nonzero `k` divides the chart by `k`: if `z' = 1 / f` then
`(z / k)' = 1 / (k f)`. -/
theorem IsExactChart.const_mul (h : IsExactChart f z D) {k : Real} (hk : Ne k 0) :
    IsExactChart (fun x => k * f x) (fun x => z x / k) D where
  ne_zero x hx := mul_ne_zero hk (h.ne_zero x hx)
  hasDerivAt x hx := by
    have e := (h.hasDerivAt x hx).div_const k
    have hf := h.ne_zero x hx
    convert e using 1
    -- The two sides are `1 / (k * f x)` and `(1 / f x) / k`, equal for nonzero `k`, `f x`.
    field_simp

/-! ## The six instances -/

/-- `y' = exp y` on the whole line: chart `1 - exp (-y)`. Its derivative is `exp (-y)`,
which is `1 / exp y`. -/
theorem isExactChart_exp :
    IsExactChart Real.exp (fun y => 1 - Real.exp (-y)) (fun _ => True) where
  ne_zero x _ := (Real.exp_pos x).ne'
  hasDerivAt x _ := by
    have e := (((hasDerivAt_id' x).neg).exp).const_sub 1
    simp only [Pi.neg_apply] at e
    convert e using 1
    -- Both sides equal `exp (-x)` once `exp (-x) = (exp x)^(-1)` is used.
    rw [Real.exp_neg]
    ring

/-- `y' = y (1 + y)` on `y > 0`: chart `log (y / (1 + y))`. By the quotient and chain
rules its derivative is `(1 / (1 + y) ^ 2) / (y / (1 + y)) = 1 / (y (1 + y))`. -/
theorem isExactChart_mul_one_add :
    IsExactChart (fun y => y * (1 + y)) (fun y => Real.log (y / (1 + y))) (fun y => 0 < y) where
  ne_zero x hx := (mul_pos hx (by linarith)).ne'
  hasDerivAt x hx := by
    have h1 : Ne (1 + x) 0 := (show (0 : Real) < 1 + x by linarith).ne'
    have e := ((hasDerivAt_id' x).div ((hasDerivAt_id' x).const_add 1) h1).log
      (div_pos hx (show (0 : Real) < 1 + x by linarith)).ne'
    simp only [Pi.div_apply] at e
    convert e using 1
    have hx' := hx.ne'
    -- Clearing denominators leaves a polynomial identity in `x`, checked by `ring`.
    field_simp
    ring

/-- `y' = 1 + y ^ 2` on the whole line: chart `arctan`, whose derivative is the library
fact `1 / (1 + y ^ 2)`. -/
theorem isExactChart_arctan :
    IsExactChart (fun y => 1 + y ^ 2) Real.arctan (fun _ => True) where
  ne_zero x _ := (show (0 : Real) < 1 + x ^ 2 by positivity).ne'
  hasDerivAt x _ := Real.hasDerivAt_arctan x

/-- The log ratio `log ((1 + y) / (1 - y))` has derivative `2 / (1 - y ^ 2)` on `|y| < 1`.
Quotient rule: the ratio has derivative `2 / (1 - y) ^ 2`; dividing by the ratio
`(1 + y) / (1 - y)` gives `2 / ((1 - y) (1 + y))`. -/
theorem hasDerivAt_logRatio {x : Real} (h1 : -1 < x) (h2 : x < 1) :
    HasDerivAt (fun y => Real.log ((1 + y) / (1 - y))) (2 / (1 - x ^ 2)) x := by
  have hm : (0 : Real) < 1 - x := by linarith
  have hp : (0 : Real) < 1 + x := by linarith
  -- Chain rule for `log` applied to the quotient `(1 + y) / (1 - y)`, which is positive.
  have e := (((hasDerivAt_id' x).const_add 1).div ((hasDerivAt_id' x).const_sub 1) hm.ne').log
    (div_pos hp hm).ne'
  simp only [Pi.div_apply] at e
  convert e using 1
  -- Nonvanishing of `1 - x ^ 2` (since `-1 < x < 1`) lets `field_simp` clear denominators.
  have hq : Ne (1 - x ^ 2) 0 := by nlinarith
  field_simp
  ring

/-- `y' = 1 - y ^ 2` on `-1 < y < 1`: chart `artanh` (rapidity). Mathlib's `artanh` equals
`(1 / 2) * log ((1 + y) / (1 - y))` on this interval, so its derivative is half of
`2 / (1 - y ^ 2)`, namely `1 / (1 - y ^ 2)`. -/
theorem isExactChart_artanh :
    IsExactChart (fun y => 1 - y ^ 2) Real.artanh (fun y => -1 < y /\ y < 1) where
  ne_zero x hx := by
    have := hx.1
    have := hx.2
    -- `1 - x ^ 2 > 0` because `|x| < 1`: the product of the margins `(1 - x) (1 + x)`.
    exact (show (0 : Real) < 1 - x ^ 2 by nlinarith).ne'
  hasDerivAt x hx := by
    have e := (hasDerivAt_logRatio hx.1 hx.2).const_mul (1 / 2)
    -- `artanh` agrees with `(1/2) log ((1+y)/(1-y))` on the open interval around `x`, so
    -- the two have the same derivative at `x`.
    have q : Filter.EventuallyEq (nhds x) Real.artanh
        (fun y => 1 / 2 * Real.log ((1 + y) / (1 - y))) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
      exact Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hu)
    convert e.congr_of_eventuallyEq q using 1
    have hq : Ne (1 - x ^ 2) 0 := by nlinarith [hx.1, hx.2]
    field_simp

/-- `y' = k y ^ p` on `y > 0`, `k` nonzero, `p` not one: chart
`y ^ (1 - p) / (k (1 - p))`: the Box-Cox transform with exponent `1 - p`, divided by `k`
and shifted by the constant `1 / (k (1 - p))`. The power rule
gives derivative `(1 - p) y ^ (-p) / (k (1 - p)) = 1 / (k y ^ p)`. -/
theorem isExactChart_power (k p : Real) (hk : Ne k 0) (hp : Ne p 1) :
    IsExactChart (fun y => k * y ^ p) (fun y => y ^ (1 - p) / (k * (1 - p)))
      (fun y => 0 < y) where
  ne_zero x hx := mul_ne_zero hk (Real.rpow_pos_of_pos hx p).ne'
  hasDerivAt x hx := by
    have hq : Ne (1 - p) 0 := sub_ne_zero.mpr (Ne.symm hp)
    -- Power rule for the real exponent `1 - p` at a positive point; the new exponent is
    -- `(1 - p) - 1 = -p`, and for positive `x` negating an exponent takes the reciprocal.
    have e := (Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hx.ne')).div_const (k * (1 - p))
    rw [show 1 - p - 1 = -p by ring, Real.rpow_neg hx.le] at e
    convert e using 1
    have hxp := (Real.rpow_pos_of_pos hx p).ne'
    field_simp

/-- `y' = y (1 - y)` on `0 < y < 1`: chart `log (y / (1 - y))` (logit). Its derivative is
`(1 / (1 - y) ^ 2) / (y / (1 - y)) = 1 / (y (1 - y))`. -/
theorem isExactChart_logistic :
    IsExactChart (fun y => y * (1 - y)) (fun y => Real.log (y / (1 - y)))
      (fun y => 0 < y /\ y < 1) where
  ne_zero x hx := (mul_pos hx.1 (by linarith [hx.2])).ne'
  hasDerivAt x hx := by
    have hm : (0 : Real) < 1 - x := by linarith [hx.2]
    have e := ((hasDerivAt_id' x).div ((hasDerivAt_id' x).const_sub 1) hm.ne').log
      (div_pos hx.1 hm).ne'
    simp only [Pi.div_apply] at e
    convert e using 1
    have hx' := hx.1.ne'
    have hm' := hm.ne'
    -- Clear denominators (`x` and `1 - x` are nonzero); the rest is a polynomial identity.
    field_simp
    ring

/-! ## A rejected chart -/

/-- `arctan` is not an exact chart for `y' = 1 - y ^ 2` on `-1 < y < 1`: at `y = 1/2`
its derivative is `4/5`, while `1 / f` is `4/3`. This gives a concrete example of a
function that fails the exact-chart condition. The proof compares the two derivatives at `1/2`, which must
agree
if both held, by uniqueness of derivatives, and `norm_num` finds `4/5 = 4/3` false. -/
theorem not_isExactChart_arctan_one_sub_sq :
    Not (IsExactChart (fun y => 1 - y ^ 2) Real.arctan (fun y => -1 < y /\ y < 1)) := by
  intro h
  -- At `1/2` the chart axiom gives derivative `1 / (1 - (1/2)^2)`, the library gives
  -- `1 / (1 + (1/2)^2)`; uniqueness of the derivative forces these to be equal.
  have e := (h.hasDerivAt (1 / 2) (by norm_num)).unique (Real.hasDerivAt_arctan (1 / 2))
  norm_num at e

end Connections
