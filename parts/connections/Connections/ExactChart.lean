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
there, for every step size. These are identities in exact real arithmetic. They say
nothing about floating-point error, and they do not compare solvers.

Continuity of `f` is what makes an antiderivative of `1 / f` exist on an interval.
The theorems below do not need it: they take the antiderivative as given.

The six instances record the chart together with its exact domain.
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

/-- (b) Constant speed: along a solution of `y' = f y`, the chart moves at speed one. -/
theorem IsExactChart.hasDerivAt_comp (h : IsExactChart f z D) {y : Real -> Real} {t : Real}
    (hD : D (y t)) (hy : HasDerivAt y (f (y t)) t) :
    HasDerivAt (fun s => z (y s)) 1 t := by
  have k := (h.hasDerivAt (y t) hD).comp t hy
  rw [one_div_mul_cancel (h.ne_zero _ hD)] at k
  exact k

/-- A function with constant derivative `c` on `[s, t]` changes by `c * (t - s)`. -/
theorem sub_eq_mul_of_hasDerivAt {g : Real -> Real} {c s t : Real} (hst : s <= t)
    (hg : forall r, s <= r -> r <= t -> HasDerivAt g c r) : g t - g s = c * (t - s) := by
  rcases eq_or_lt_of_le hst with e | e
  . rw [e]; ring
  . have hc : ContinuousOn g (Set.Icc s t) := fun r hr =>
      (hg r hr.1 hr.2).continuousAt.continuousWithinAt
    cases exists_hasDerivAt_eq_slope (f := g) (f' := fun _ => c) e hc
        (fun r hr => hg r hr.1.le hr.2.le) with
    | intro r hr =>
      have q : c = (g t - g s) / (t - s) := hr.2
      rw [eq_div_iff (sub_pos.mpr e).ne'] at q
      linarith

/-- (c) The chart value advances by exactly the elapsed time. -/
theorem IsExactChart.sub_eq (h : IsExactChart f z D) {y : Real -> Real} {s t : Real}
    (hst : s <= t) (hy : forall r, s <= r -> r <= t -> D (y r) /\ HasDerivAt y (f (y r)) r) :
    z (y t) - z (y s) = t - s := by
  have k := sub_eq_mul_of_hasDerivAt (g := fun r => z (y r)) (c := 1) hst
    (fun r h1 h2 => h.hasDerivAt_comp (hy r h1 h2).1 (hy r h1 h2).2)
  simpa only [one_mul] using k

/-- One explicit Euler step for the autonomous equation `w' = g w`. -/
def eulerStep (g : Real -> Real) (h w : Real) : Real := w + h * g w

/-- One classical Runge-Kutta 4 step for the autonomous equation `w' = g w`. -/
def rk4Step (g : Real -> Real) (h w : Real) : Real :=
  let k1 := g w
  let k2 := g (w + h / 2 * k1)
  let k3 := g (w + h / 2 * k2)
  let k4 := g (w + h * k3)
  w + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)

/-- (c) In the chart the field is the constant one, and one Euler step of any
nonnegative size reproduces the exact chart value. -/
theorem IsExactChart.euler_exact (h : IsExactChart f z D) {y : Real -> Real} {s dt : Real}
    (hdt : 0 <= dt)
    (hy : forall r, s <= r -> r <= s + dt -> D (y r) /\ HasDerivAt y (f (y r)) r) :
    z (y (s + dt)) = eulerStep (fun _ => 1) dt (z (y s)) := by
  have k := h.sub_eq (by linarith) hy
  simp only [eulerStep]
  linarith

/-- (c) The same for one classical Runge-Kutta 4 step. -/
theorem IsExactChart.rk4_exact (h : IsExactChart f z D) {y : Real -> Real} {s dt : Real}
    (hdt : 0 <= dt)
    (hy : forall r, s <= r -> r <= s + dt -> D (y r) /\ HasDerivAt y (f (y r)) r) :
    z (y (s + dt)) = rk4Step (fun _ => 1) dt (z (y s)) := by
  have k := h.sub_eq (by linarith) hy
  simp only [rk4Step]
  linarith

/-- Two exact charts for the same field differ by a constant on any interval inside
the domain. Shifting a chart by a constant is therefore not a new choice. -/
theorem IsExactChart.sub_eq_sub {z' : Real -> Real} (h : IsExactChart f z D)
    (h' : IsExactChart f z' D) {a b : Real} (hab : a <= b)
    (hD : forall x, a <= x -> x <= b -> D x) : z b - z a = z' b - z' a := by
  have k := sub_eq_mul_of_hasDerivAt (g := fun x => z x - z' x) (c := 0) hab
    (fun r h1 h2 => by
      have e := (h.hasDerivAt r (hD r h1 h2)).sub (h'.hasDerivAt r (hD r h1 h2))
      rw [sub_self] at e
      exact e)
  simp only [zero_mul] at k
  linarith

/-- Adding a constant to an exact chart gives an exact chart. -/
theorem IsExactChart.add_const (h : IsExactChart f z D) (c : Real) :
    IsExactChart f (fun x => z x + c) D where
  ne_zero := h.ne_zero
  hasDerivAt x hx := (h.hasDerivAt x hx).add_const c

/-- Scaling the field by `k` divides the chart by `k`. -/
theorem IsExactChart.const_mul (h : IsExactChart f z D) {k : Real} (hk : Ne k 0) :
    IsExactChart (fun x => k * f x) (fun x => z x / k) D where
  ne_zero x hx := mul_ne_zero hk (h.ne_zero x hx)
  hasDerivAt x hx := by
    have e := (h.hasDerivAt x hx).div_const k
    have hf := h.ne_zero x hx
    convert e using 1
    field_simp

/-! ## The six instances -/

/-- `y' = exp y` on the whole line: chart `1 - exp (-y)`. -/
theorem isExactChart_exp :
    IsExactChart Real.exp (fun y => 1 - Real.exp (-y)) (fun _ => True) where
  ne_zero x _ := (Real.exp_pos x).ne'
  hasDerivAt x _ := by
    have e := (((hasDerivAt_id' x).neg).exp).const_sub 1
    simp only [Pi.neg_apply] at e
    convert e using 1
    rw [Real.exp_neg]
    ring

/-- `y' = y (1 + y)` on `y > 0`: chart `log (y / (1 + y))`. -/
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
    field_simp
    ring

/-- `y' = 1 + y ^ 2` on the whole line: chart `arctan`. -/
theorem isExactChart_arctan :
    IsExactChart (fun y => 1 + y ^ 2) Real.arctan (fun _ => True) where
  ne_zero x _ := (show (0 : Real) < 1 + x ^ 2 by positivity).ne'
  hasDerivAt x _ := Real.hasDerivAt_arctan x

/-- The log ratio `log ((1 + y) / (1 - y))` has derivative `2 / (1 - y ^ 2)` on `|y| < 1`. -/
theorem hasDerivAt_logRatio {x : Real} (h1 : -1 < x) (h2 : x < 1) :
    HasDerivAt (fun y => Real.log ((1 + y) / (1 - y))) (2 / (1 - x ^ 2)) x := by
  have hm : (0 : Real) < 1 - x := by linarith
  have hp : (0 : Real) < 1 + x := by linarith
  have e := (((hasDerivAt_id' x).const_add 1).div ((hasDerivAt_id' x).const_sub 1) hm.ne').log
    (div_pos hp hm).ne'
  simp only [Pi.div_apply] at e
  convert e using 1
  have hq : Ne (1 - x ^ 2) 0 := by nlinarith
  field_simp
  ring

/-- `y' = 1 - y ^ 2` on `-1 < y < 1`: chart `artanh` (rapidity). -/
theorem isExactChart_artanh :
    IsExactChart (fun y => 1 - y ^ 2) Real.artanh (fun y => -1 < y /\ y < 1) where
  ne_zero x hx := by
    have := hx.1
    have := hx.2
    exact (show (0 : Real) < 1 - x ^ 2 by nlinarith).ne'
  hasDerivAt x hx := by
    have e := (hasDerivAt_logRatio hx.1 hx.2).const_mul (1 / 2)
    have q : Filter.EventuallyEq (nhds x) Real.artanh
        (fun y => 1 / 2 * Real.log ((1 + y) / (1 - y))) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
      exact Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hu)
    convert e.congr_of_eventuallyEq q using 1
    have hq : Ne (1 - x ^ 2) 0 := by nlinarith [hx.1, hx.2]
    field_simp

/-- `y' = k y ^ p` on `y > 0`, `k` nonzero, `p` not one: chart
`y ^ (1 - p) / (k (1 - p))`, the Box-Cox transform with exponent `1 - p`. -/
theorem isExactChart_power (k p : Real) (hk : Ne k 0) (hp : Ne p 1) :
    IsExactChart (fun y => k * y ^ p) (fun y => y ^ (1 - p) / (k * (1 - p)))
      (fun y => 0 < y) where
  ne_zero x hx := mul_ne_zero hk (Real.rpow_pos_of_pos hx p).ne'
  hasDerivAt x hx := by
    have hq : Ne (1 - p) 0 := sub_ne_zero.mpr (Ne.symm hp)
    have e := (Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hx.ne')).div_const (k * (1 - p))
    rw [show 1 - p - 1 = -p by ring, Real.rpow_neg hx.le] at e
    convert e using 1
    have hxp := (Real.rpow_pos_of_pos hx p).ne'
    field_simp

/-- `y' = y (1 - y)` on `0 < y < 1`: chart `log (y / (1 - y))` (logit). -/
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
    field_simp
    ring

/-! ## A rejected chart -/

/-- `arctan` is not an exact chart for `y' = 1 - y ^ 2` on `-1 < y < 1`: at `y = 1/2`
its derivative is `4/5`, while `1 / f` is `4/3`. -/
theorem not_isExactChart_arctan_one_sub_sq :
    Not (IsExactChart (fun y => 1 - y ^ 2) Real.arctan (fun y => -1 < y /\ y < 1)) := by
  intro h
  have e := (h.hasDerivAt (1 / 2) (by norm_num)).unique (Real.hasDerivAt_arctan (1 / 2))
  norm_num at e

end Connections
