import Kur.Base

/-!
Kur.Tail: the grid sum for large grids, by comparison with an integral.

What is proved. With `g = F (4/3)` (Kur.Base), `tail`: for every `q >= 61`,
`grid q (4/3) < 0.683877 * q`. This covers all grid sizes beyond the finite certificates of
Kur.Checks (which handle `2 <= q <= 60`, `q != 4`).

Idea. Multiplying `grid q (4/3)` by the cell width `2*pi/q` gives a midpoint Riemann sum for the
integral of `g` over one period. On `[-pi, pi]`, `g` is positive exactly when `|y| < 2*pi/3`; there
it equals `1/3 + 4/3 cos y - 2/3 cos 2y` (`expansion`), and integrating gives
`4*pi/9 + 5*sqrt 3/3` for the full period (`integralG`). The
per-cell error of the midpoint rule is controlled by the one-sided estimate `curve`: averaging `g`
at `x + t` and `x - t` loses at most `2 t^2` relative to `g x`. Integrating it gives `cell`,
`2h g(x) - 4h^3/3 <= integral over [x-h, x+h]`. Summing the `q` cells (half-width `h = pi/q`)
tiles one period, so `2h * grid - q * 4h^3/3 <= 4*pi/9 + 5*sqrt 3/3`. Dividing by `2h * q = 2*pi`,
`grid q (4/3) / q <= 2/9 + 5*sqrt 3/(6*pi) + (2/3) (pi/q)^2`. Numerically the first two terms
give about `0.68166`, and for `q >= 61` (`h = pi/q <= 0.052`) the last is at most about `0.0018`,
so the bound is below `0.68347 < 0.683877`.

Comparison with the published route. This midpoint estimate supplies the case `q >= 61` of `cert`
in Kur.Exclude. No literature search was recorded for the estimate itself.
The multiplier `4/3` makes the expression
inside the maximum change sign at `cos y = -1/2`; the maximum with 0 gives `g y = 0` whenever
`cos y <= -1/2`.
-/
noncomputable section
namespace Kur
open Real Finset intervalIntegral
/-- `g = F (4/3)`, the grid summand `max 0 (1 + (4/3) b(cos y))` of Kur.Base. -/
def g := F (4/3)
/-- `g` is continuous (a `max` of continuous functions), so it is integrable on every interval. -/
theorem cg : Continuous g := by unfold g F b; fun_prop
/-- Trigonometric form: `1 + (4/3) b(cos x) = 1/3 + (4/3) cos x - (2/3) cos 2x`, from
`b(c) = c - c^2` and `cos^2 x = (1 + cos 2x)/2`. -/
theorem expansion (x : ℝ) :
    1+4/3*b (cos x) = 1/3+4/3*cos x-2/3*cos (2*x) := by
  unfold b; rw [cos_two_mul]; ring
/-- Midpoint inequality: `2 g(x) - 4 t^2 <= g(x + t) + g(x - t)` for all `x`, `t`. If the bracket
at `x` is nonpositive, `g x = 0` and the right side is nonnegative. Otherwise `g x` is the bracket,
and `g` at `x +- t` is at least the bracket there. The two brackets at `x +- t` minus twice the
bracket at `x` equal `(8/3) cos x (cos t - 1) - (4/3) cos 2x (cos 2t - 1)`. Since `cos t - 1` and
`cos 2t - 1` are nonpositive, `cos x <= 1` and `cos 2x >= -1` bound this below by
`(8/3)(cos t - 1) + (4/3)(cos 2t - 1)`, and `cos t >= 1 - t^2/2`, `cos 2t >= 1 - 2 t^2` make that at
least `-4 t^2`. -/
theorem curve (x t : ℝ) :
    2*g x - 4*t^2 ≤ g (x+t)+g (x-t) := by
  unfold g F
  -- case 1: the bracket at x is nonpositive, so g x = 0 and both g(x +- t) >= 0 give the claim
  rcases le_total (1+4/3*b (cos x)) 0 with h|h
  · rw [max_eq_left h]
    linarith [sq_nonneg t,le_max_left (0:ℝ) (1+4/3*b (cos (x+t))),
      le_max_left (0:ℝ) (1+4/3*b (cos (x-t)))]
  -- case 2: g x equals the bracket; g(x +- t) is at least the bracket there (`le_max_right`)
  rw [max_eq_right h,expansion,expansion,expansion]
  apply le_trans _ (add_le_add (le_max_right _ _) (le_max_right _ _))
  -- expand cos(x + t), cos(x - t), cos(2x + 2t), cos(2x - 2t) with the addition formulas
  rw [mul_add 2 x t,mul_sub 2 x t,cos_add,cos_sub,cos_add,cos_sub]
  -- two products of nonnegative factors: (1 - cos x)(1 - cos t) >= 0 and
  -- (cos 2x + 1)(1 - cos 2t) >= 0; they give cos x (cos t - 1) >= cos t - 1 and
  -- cos 2x (cos 2t - 1) <= 1 - cos 2t
  have u := mul_nonneg (sub_nonneg.mpr (cos_le_one x)) (sub_nonneg.mpr (cos_le_one t))
  have v := mul_nonneg (sub_nonneg.mpr (neg_one_le_cos (2*x))) (sub_nonneg.mpr (cos_le_one (2*t)))
  -- then (8/3)(cos t - 1) + (4/3)(cos 2t - 1) >= -4 t^2 from cos t >= 1 - t^2/2 and
  -- cos 2t >= 1 - 2 t^2, exactly what is needed
  linarith [one_sub_sq_div_two_le_cos (x:=t),one_sub_sq_div_two_le_cos (x:=2*t)]

/-- Cell estimate: for `h >= 0`, `2 h g(x) - 4 h^3/3 <= integral of g over [x - h, x + h]`.
Integrate `curve` over `t` in `[0, h]`: the left side gives `2 h g x - 4 h^3/3`, the right side
`integral_0^h (g(x+t) + g(x-t)) dt`, which is the integral over `[x-h, x+h]`. -/
theorem cell (x h : ℝ) (hp : 0 ≤ h) :
    2*h*g x - 4*h^3/3 ≤ ∫ y in x-h..x+h, g y := by
  -- monotonicity of the integral over [0, h] applied to `curve`
  have m := integral_mono_on (μ:=MeasureTheory.volume) hp
    (f:=fun t => 2*g x - 4*t^2) (g:=fun t => g (x+t)+g (x-t))
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; have := cg; fun_prop)
    (fun t _ => curve x t)
  have c := cg
  -- evaluate both sides: integral of a constant, of t^2, and of g(x + t), g(x - t) by shifting
  -- the variable; the two halves [x-h, x] and [x, x+h] are then joined
  rw [integral_sub (by exact continuous_const.intervalIntegrable _ _)
    (by apply Continuous.intervalIntegrable; fun_prop),integral_const,integral_const_mul,integral_pow,
    integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    integral_comp_add_left,integral_comp_sub_left,add_zero,sub_zero,sub_zero,add_comm (∫ t in x..x+h, g t),
    integral_add_adjacent_intervals (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)] at m
  norm_num at m
  linarith

/-- `g` has period `2*pi`, since `cos` does. -/
theorem period : Function.Periodic g (2*π) := by
  intro t; unfold g F; rw [cos_add_two_pi]
/-- Exact integral over one period: `integral_{-pi}^{pi} g = 4*pi/9 + 5*sqrt 3/3`. `g` vanishes on
`[2*pi/3, pi]` (there `cos <= -1/2`, so `b(cos) <= -3/4` and the bracket is `<= 0`), equals the
trigonometric polynomial of `expansion` on `[0, 2*pi/3]` with antiderivative
`x/3 + (4/3) sin x - (1/3) sin 2x`, and is even. -/
theorem integralG : (∫ y in -π..π, g y) = 4*π/9+5*√3/3 := by
  -- the integral over [0, pi]: split at a = 2 pi/3, where cos a = -1/2 and the bracket is 0
  have half : (∫ y in (0 : ℝ)..π, g y) = 2*π/9+5*√3/6 := by
    let a := 2*π/3
    have ha : 0 ≤ a := by unfold a; positivity
    have hp : a ≤ π := by unfold a; linarith [pi_pos]
    have hc : cos a = -1/2 := by
      rw [show a = π-π/3 by unfold a; ring,cos_pi_sub,cos_pi_div_three]; ring
    -- on [a, pi] cos y <= -1/2, so b(cos y) <= -3/4 and 1 + (4/3) b(cos y) <= 0: g is 0
    have hz : (∫ y in a..π, g y) = 0 := by
      have hh : (∫ y in a..π, g y) = ∫ _ in a..π, (0:ℝ) := by
        apply integral_congr
        rw [Set.uIcc_of_le hp]
        intro y hy
        apply max_eq_left
        have hy' := cos_le_cos_of_nonneg_of_le_pi ha hy.2 hy.1
        unfold b; nlinarith
      simpa using hh
    rw [← integral_add_adjacent_intervals (cg.intervalIntegrable 0 a) (cg.intervalIntegrable a π),hz,add_zero]
    -- antiderivative on [0, a], where g equals the trigonometric polynomial
    let H := fun x : ℝ => x/3+4/3*sin x-1/3*sin (2*x)
    have dh : ∀ x ∈ Set.uIcc 0 a, HasDerivAt H (g x) x := by
      rw [Set.uIcc_of_le ha]
      intro x hx
      have hv := cos_le_cos_of_nonneg_of_le_pi hx.1 hp hx.2
      have he : g x = 1+4/3*b (cos x) := by
        apply max_eq_right
        unfold b; nlinarith [cos_le_one x]
      rw [he,expansion]
      have h := (((hasDerivAt_id' x).div_const 3).add ((hasDerivAt_sin x).const_mul (4/3))).sub
        ((((hasDerivAt_id' x).const_mul 2).sin).const_mul (1/3))
      convert h using 1 <;> ring
    -- fundamental theorem of calculus: H(a) - H(0), with sin a = sqrt 3 / 2 and sin 2a = -sqrt 3 / 2
    rw [integral_eq_sub_of_hasDerivAt dh (cg.intervalIntegrable _ _)]
    have hs : sin a = √3/2 := by
      rw [show a = π-π/3 by unfold a; ring, sin_pi_sub,sin_pi_div_three]
    unfold H
    rw [sin_two_mul,hs,hc,mul_zero,sin_zero]
    unfold a; ring
  -- g is even, so the integral over [-pi, 0] equals the integral over [0, pi]
  have e : (∫ y in -π..0, g y) = ∫ y in (0 : ℝ)..π, g y := by
    have h := integral_comp_sub_left (a:=0) (b:=π) g 0
    simp only [zero_sub, sub_zero] at h
    rw [← h]
    simp [g,F,cos_neg]
  rw [← integral_add_adjacent_intervals (cg.intervalIntegrable (-π) 0) (cg.intervalIntegrable 0 π),e,half]
  ring

/-- Large grids. For `q >= 61`, `grid q (4/3) < 0.683877 * q`. Proof: sum `cell` over the `q` cells
of half-width `h = pi/q` centred at the grid angles (they tile one period), use periodicity and
`integralG`, and bound the cubic error `q * 4 h^3/3 = 4 pi h^2/3` using `h <= 0.052`. -/
theorem tail (q : ℕ) (hq : 61 ≤ q) : grid q (4/3) < 0.683877*q := by
  let h := π / q
  have q' : (61:ℝ) ≤ q := by exact_mod_cast hq
  have qp : (0:ℝ) < q := by linarith
  have hp : 0 < h := by unfold h; positivity
  have hq' : q * h = π := by unfold h; field_simp
  have hb : h ≤ 0.052 := by unfold h; rw [div_le_iff₀ qp]; linarith [pi_lt_d20]
  -- cell i is [a i, a (i+1)], centred at the grid angle i * step q, with step q = 2 h
  let a := fun i : ℕ => i * step q - h
  have st : step q = 2*h := by unfold step h; ring
  have m (i : ℕ) : 2*h*g (i*step q) - 4*h^3/3 ≤ ∫ y in a i..a (i+1), g y := by
    rw [show a (i+1) = i*step q+h by unfold a; push_cast; rw [st]; ring]
    exact cell _ _ hp.le
  -- add over i < q: the cells tile [-h, 2 pi - h], one full period of g, whose integral is
  -- 4 pi/9 + 5 sqrt 3 / 3 by periodicity and `integralG`
  have z := sum_le_sum (s:=range q) (fun i _ => m i)
  rw [sum_integral_adjacent_intervals (a:=a) (f:=g) (fun i _ => cg.intervalIntegrable _ _),
    show a 0 = -h by simp [a],show a q = -h+2*π by unfold a; rw [st]; linarith,
    period.intervalIntegral_add_eq (-h) (-π),show -π+2*π = π by ring,integralG,
    sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at z
  change 2*h*grid q (4/3) - q*(4*h^3/3) ≤ _ at z
  -- compare squares: 1.732051^2 > 3, and both numbers are nonnegative
  have sq : √3 ≤ (1.732051:ℝ) := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  -- q h = pi, so the total cubic error is 4 pi h^2 / 3 <= 4 pi 0.052^2 / 3
  have e : (q:ℝ)*(4*h^3/3) ≤ 4*π*0.052^2/3 := by
    rw [show (q:ℝ)*(4*h^3/3)=4*(q*h)*h^2/3 by ring,hq']
    gcongr
  -- multiply the goal by 2h > 0 and use q h = pi: the lower bound on pi and the upper bound on
  -- sqrt 3 show the integral plus the error allowance is strictly below 2 * 0.683877 * pi
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*h by positivity)
  linarith [pi_gt_d20]
end Kur
