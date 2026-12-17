import Kur.Exclude

/-!
Kur.Log: the grid-state density bound `exclusion` when the phase errors have the form
`freq * log x` for a positive number `x` per oscillator.

What is proved.
- `logMove`: for `x > 0`, the chord length `displacement (freq * log x)` of the angle
  `freq * log x` is at most `|sqrt x - 1| / sqrt (sqrt x)`.
- `logExclusion`: if `n > 0`, all weights lie in [0,1], every row sum is at least `mu * n`, and at a
  local minimum `theta` the phases satisfy `theta i - o - center (z i) = freq * log (x i)` with
  `x i > 0` for every `i`, then
  `mu < 0.683877 + (imbalance z / n)^2 + 24 * ((sum_i |sqrt (x i) - 1| / sqrt (sqrt (x i))) / n)`.
  Here `z` labels each oscillator by one of `q >= 2`, `q /= 4` equally spaced grid points.

Idea. `freq` is the constant `pi / log (2^16)` of GKLogMetric. In the coordinate `y = log x` the
cosine is `cos (freq * y)`, periodic in `y`; the estimate is useful for small phase errors, that is
when `x` is close to 1. The lemma `cos_envelope` of that file says
`sqrt x * (1 - cos (freq * log x)) <= (sqrt x - 1)^2 / 2`. Since the chord length squared is
`2 (1 - cos)`, this gives `displacement^2 <= (sqrt x - 1)^2 / sqrt x`, and taking square roots is
`logMove`. Then `logExclusion` is `exclusion` (Kur.Exclude) with its chord cost bounded term by
term by `logMove`.

Elementary trigonometry combined with `cos_envelope`; we did not look for a published source for
the statements here. The comparison of `exclusion` with the literature is in the header of
Kur.Exclude.
-/
open Real Finset
namespace Kur
open GK.LogMetric
/-- Chord length of a log-periodic phase. For `x > 0`:
`displacement (freq * log x) <= |sqrt x - 1| / sqrt (sqrt x)`. Proof: the square of the chord is
`2 (1 - cos (freq * log x))`, and `cos_envelope` bounds `sqrt x * (1 - cos (freq * log x))` by
`(sqrt x - 1)^2 / 2`; compare squares of both sides. -/
theorem logMove {x : ℝ} (hx : 0 < x) :
    displacement (freq*log x) ≤ |√x-1| / √(√x) := by
  have f := cos_envelope hx
  -- chord^2 = 4 sin^2 (theta/2) = 2 (1 - cos theta), by the half-angle identity
  have d : displacement (freq*log x)^2 = 2*(1-cos (freq*log x)) := by
    rw [displacement,mul_pow,sq_abs,sin_sq_eq_half_sub,
      show 2*(freq*log x/2) = freq*log x by ring];ring
  -- move the denominator over: chord * sqrt (sqrt x) <= |sqrt x - 1|
  rw [le_div_iff₀ (by positivity : 0 < √(√x))]
  -- both sides are nonnegative, so it is enough to compare squares
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [mul_pow,d,sq_abs,sq_sqrt (sqrt_nonneg _)]
  -- 2 (1 - cos) * sqrt x <= (sqrt x - 1)^2 = x - 2 sqrt x + 1, which is `f` times 2 (using
  -- (sqrt x)^2 = x)
  linarith [sq_sqrt hx.le]

/-- Density bound for log-periodic phase errors. Let `A` have weights in [0,1] and row sums at least
`mu * n` (`Dense A mu`), `theta` a local minimum of `energy A`, `z` a labelling of the `n > 0`
oscillators by `q` grid points (`q >= 2`, `q /= 4`), `o` a rotation, and `x i > 0` with
`theta i - o - center (z i) = freq * log (x i)` for every `i`. Then
`mu < 0.683877 + (imbalance z / n)^2 + 24 * ((sum_i |sqrt (x i) - 1| / sqrt (sqrt (x i))) / n)`.
It is `exclusion` with the cost replaced by its bound from `logMove`. -/
theorem logExclusion {n q : ℕ} {A : Mat n} {θ : Vec n} {μ : ℝ} (hn : 0 < n) (ha : UnitBox A)
    (hd : Dense A μ) (h : IsLocalMin (energy A) θ) (z : Fin n → Fin q)
    (o : ℝ) (hq : 2 ≤ q) (ne : q ≠ 4) (x : Vec n) (hx : ∀ i, 0 < x i)
    (e : ∀ i, θ i-o-center (z i) = freq*log (x i)) :
    μ < 0.683877 + (imbalance z/n)^2 + 24*((∑ i, |√(x i)-1| / √(√(x i)))/n) := by
  -- start from `exclusion`, whose right side has the chord cost `cost`
  apply (exclusion hn ha hd h z o hq ne).trans_le
  unfold cost
  -- compare the two sums term by term
  gcongr with i
  -- each chord displacement is that of freq * log (x i), bounded by `logMove`
  rw [e]; exact logMove (hx i)
end Kur
