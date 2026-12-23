import Bridge.Probes
import Discovery.Uniform
import Observations.Flux

/-! A finite entropy calculation for the right side of the proposed product
inequality. No arithmetic object or filtered lattice is assumed or constructed.
Prices are arbitrary and the estimate works for weights with structural zeros.

What this file proves, in plain words. There is a table of nonnegative weights
`w j i` (rows `j`, columns `i`) and a table of reference numbers `v j i`
("priors"). Each row has total weight `1 - u j`, each column has total `c i`.
Given "prices" `x i` per column and positive row normalisers `s j` for which the
tilted priors `v j i * exp (x i) / s j` also add up to `1 - u j` in each row, the
file proves a one-sided bound (`certificate`):

  (entropy terms + reward terms) + (a sum of squares) <= (a budget that depends
  only on `u`, `s`, `c`, `x`),

provided the weights and priors are nonnegative and a zero prior forces a zero weight
(without that support condition the bound fails).

The sum of squares, `penalty`, is nonnegative, so dropping it gives
`objective <= budget`. `eliminate` turns this into a statement with no weights in
it: if SOME admissible weight table satisfies `A <= max 0 (objective)`, then
`A <= max 0 (budget)`; the witness table need not be constructed.

Idea of the argument. One pointwise inequality, `entry`, is the whole content:
for numbers `v, w >= 0`, `s > 0`, a price `x`, and zero weight wherever the prior is
zero, a reward-plus-price term plus the square `(sqrt w - sqrt q)^2`, with
`q = v * exp x / s`, is at most `w log s + q - w`. For `w > 0` it follows from
`log y <= y - 1` applied to `y = sqrt q / sqrt w`, which gives
`w (log q - log w) <= 2 sqrt (w q) - 2 w`. Rearranged, `entry` says
`w log (w / q) - w + q >= (sqrt w - sqrt q)^2`: a relative-entropy term dominates
the squared difference of square roots. The
rest sums this over a row (`row`), then over rows using the column totals
(`certificate`). This is a weak-duality bound: any feasible table is bounded by
a price-dependent budget. In `budget - objective >= penalty >= 0`, the penalty is the
sum of the residuals `(sqrt w - sqrt q)^2`.

Comparison with the literature. For probability vectors `w` and `q` with `w` supported
where `q` is positive, summing `entry` in its rearranged form gives the KL-Hellinger bound
`D(w || q) >= 2 H^2(w,q)`. Here `D` is relative entropy with natural logarithms and `H^2`
is half the sum of squared differences of square roots. See [SasonVerdu2016], (16), p. 3,
and the convention following (53), p. 10. For the pointwise comparison, their Theorem 9,
(176) and (179), pp. 26-27, specializes at order 1/2 to the ratio of `t log t - t + 1`
to `(sqrt t - 1)^2` for positive `t` different from one. Its lower bound is one. Taking
`t = w/q` and multiplying by `q` recovers the scalar estimate for positive entries.
Equal entries and `w = 0` give equality directly.

The calibrated table in `certificate` allows row masses other than one. The terms `q - w`
cancel by row calibration, and the column totals absorb the prices. The source comparison
covers the divergence inequality only.

[SasonVerdu2016] I. Sason and S. Verdu, "f-Divergence Inequalities",
IEEE Transactions on Information Theory 62 (2016), 5973-6006, doi:10.1109/TIT.2016.2603151.
Equation and page numbers refer to arXiv:1508.00335v7. -/
noncomputable section
namespace Bridge.Entropy
open Finset Real GK GK.EntropyMixing

/-- The entropy term `-x log x` (zero at `x = 0`, since Lean defines `log 0 = 0`). -/
def eta (x : ℝ) := -x*log x

/-- The reward of putting weight `w` on a position with prior `v`:
`w log v + eta w = w (log v - log w)`. For probability vectors, supported where the prior is
positive, summing it over the positions gives minus the relative entropy of `w` against `v`. -/
def reward (v w : ℝ) := w * log v + eta w

/-- The model value `v * exp x / s`: the prior tilted by the price `x` and divided by the
normaliser `s`. The calibration hypotheses of the theorems below fix its total mass. -/
def model (v x s : ℝ) := v * exp x / s

/-- The squared distance of square roots, `(sqrt w - sqrt q)^2`, a nonnegative measure of
how far the weight `w` is from the model value `q`. -/
def residual (w q : ℝ) := (√w - √q)^2

/-- The pointwise inequality. For `v, w >= 0`, `s > 0`, a price `x`, and the support
condition `v = 0 -> w = 0` (needed: without it the claim fails, e.g. `v = 0`, `w = s = 1`,
`x = 0`), the reward, plus the price term `w x`, plus the residual
against the model `v exp x / s` is at most `w log s + model - w`. If `w = 0` both sides
equal the model value. If `w > 0` then `v > 0`,
and the bound follows from `log y <= y - 1` at `y = sqrt q / sqrt w`, multiplied by `w`. -/
theorem entry {v w s : ℝ} (x : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : 0 < s)
    (mask : v = 0 → w = 0) :
    reward v w + w*x + residual w (model v x s) ≤ w*log s + model v x s - w := by
  have nq : 0 ≤ model v x s := by unfold model; positivity
  rcases hw.eq_or_lt with z|p
  -- the case w = 0: every term with a factor w vanishes and the residual is the model value
  · rw [← z]
    simp [reward,eta,residual,sq_sqrt nq]
  -- the case w > 0: the support condition forces v > 0, so the model is positive
  have vp : 0 < v := hv.lt_of_ne (fun e => p.ne' (mask e.symm))
  have qp : 0 < model v x s := by unfold model; positivity
  -- the logarithm of the model splits as `log v + x - log s`
  have logq : log (model v x s) = log v + x - log s := by
    rw [model,log_div (by positivity) hs.ne',log_mul vp.ne' (exp_pos x).ne',log_exp]
  -- the tangent-line inequality `log y <= y - 1` at `y = sqrt q / sqrt w`, rewritten
  -- with `log (sqrt a) = (log a) / 2`: it reads `(log q - log w) / 2 <= sqrt q / sqrt w - 1`
  have r := log_le_sub_one_of_pos (div_pos (sqrt_pos.mpr qp) (sqrt_pos.mpr p))
  rw [log_div (by positivity) (by positivity), log_sqrt qp.le,log_sqrt hw,logq] at r
  -- multiply by w > 0 (so `w (log q - log w) / 2 <= sqrt w sqrt q - w`), simplifying
  -- `w * (sqrt q / sqrt w) = sqrt w * sqrt q`
  have t := mul_le_mul_of_nonneg_left r hw
  have k : w * (√(model v x s) / √w) = √w * √(model v x s) := by
    rw [← mul_div_assoc, div_eq_iff (sqrt_pos.mpr p).ne']
    linear_combination -(√(model v x s))*sq_sqrt hw
  rw [mul_sub w (_ / _) 1,k] at t
  -- expand `residual = w - 2 sqrt w sqrt q + q` using `(sqrt a)^2 = a` and combine with
  -- the multiplied tangent inequality; the cross term `sqrt w sqrt q` cancels
  unfold residual reward eta
  linarith only [t, sq_sqrt hw, sq_sqrt nq]

variable {I J : Type*} [Fintype I]

/-- A finite row of total m. s is the normalizer making the model mass m.

Summing `entry` over the positions `i` of one row: suppose `s > 0`, the priors and weights
are nonnegative, and zero prior forces zero weight. If the weights add up to `m` and the
model values `v i exp (x i) / s` also add up to `m`, the two mass terms cancel and reward
plus price plus residual is at most `m log s`. -/
theorem row (v w x : I → ℝ) {s m : ℝ} (hs : 0 < s)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (mask : ∀ i, v i = 0 → w i = 0)
    (mass : ∑ i, w i = m) (cal : ∑ i, model (v i) (x i) s = m) :
    (∑ i, reward (v i) (w i)) + (∑ i, w i * x i) +
    (∑ i, residual (w i) (model (v i) (x i) s)) ≤ m * log s := by
  -- add the pointwise inequality `entry` over the positions
  have b := sum_le_sum (s := (univ : Finset I))
    (fun i _ => entry (x i) (hv i) (hw i) hs (mask i))
  -- the right sides add up to `m log s + m - m`, by the mass and calibration hypotheses
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,mass,cal] at b
  linarith

variable [Fintype J]

/-- The total reward of a table `w` against priors `v`, plus the row entropy terms
`eta (u j)`. In `certificate`, `u j` is `1` minus the total weight of row `j`. -/
def objective (u : J → ℝ) (v w : J → I → ℝ) :=
  (∑ j, eta (u j)) + ∑ j, ∑ i, reward (v j i) (w j i)

/-- The budget: `sum eta (u j) + sum (1 - u j) log (s j) - sum c i * x i`. It depends on the
tables only through the row parameters `u`, the row normalisers `s`, the column totals `c`
and the column prices `x`. -/
def budget (u s : J → ℝ) (c x : I → ℝ) :=
  (∑ j, eta (u j)) + (∑ j, (1-u j)*log (s j)) - ∑ i, c i * x i

/-- The total residual: the sum of `residual` over all rows and columns. Nonnegative, as a
sum of squares. -/
def penalty (v w : J → I → ℝ) (x : I → ℝ) (s : J → ℝ) :=
  ∑ j, ∑ i, residual (w j i) (model (v j i) (x i) (s j))

/-- The certificate. Suppose the priors and weights are nonnegative, the row normalisers are
positive, and zero prior forces zero weight. If row `j` of `w` has total `1 - u j`, column `i` has
total `c i`, and the tilted priors in
each row also add up to `1 - u j`, then `objective + penalty <= budget`. Sum `row` over the
rows, and exchange the order of summation to turn `sum_j sum_i w j i * x i` into
`sum_i c i * x i`. -/
theorem certificate (u s : J → ℝ) (v w : J → I → ℝ) (c x : I → ℝ)
    (hs : ∀ j, 0 < s j) (hv : ∀ j i, 0 ≤ v j i) (hw : ∀ j i, 0 ≤ w j i)
    (mask : ∀ j i, v j i = 0 → w j i = 0)
    (mass : ∀ j, ∑ i, w j i = 1-u j) (cols : ∀ i, ∑ j, w j i = c i)
    (cal : ∀ j, ∑ i, model (v j i) (x i) (s j) = 1-u j) :
    objective u v w + penalty v w x s ≤ budget u s c x := by
  -- apply the row bound with total `1 - u j` to every row and add up over the rows
  have b := sum_le_sum (s := (univ : Finset J))
    (fun j _ => row (v j) (w j) x (hs j) (hv j) (hw j) (mask j) (mass j) (cal j))
  -- the price terms: swap the order of summation, then use the column totals
  have z : (∑ j, ∑ i, w j i*x i) = ∑ i, c i*x i := by
    rw [sum_comm]
    simp only [← sum_mul,cols]
  simp only [sum_add_distrib,z] at b
  -- rearrange: add the `eta (u j)` terms to both sides and compare with the definitions
  unfold budget objective penalty
  linarith only [b]

/-- An existential witness may be removed. The positive-part convention is
preserved. This uses the calibration and sign hypotheses below and the existence of
an admissible table satisfying the stated finite inequality.

Suppose the priors are nonnegative, the normalisers positive and calibrated. If some
admissible weight table `w` has `A <= max 0 (objective u v w)`, then
`A <= max 0 (budget u s c x)`. No such `w` has to be exhibited when using the conclusion.
The reason: the penalty is nonnegative, so `certificate` gives `objective <= budget`, and
`max 0` is monotone. -/
theorem eliminate (u s : J → ℝ) (v : J → I → ℝ) (c x : I → ℝ) (A : ℝ)
    (hs : ∀ j, 0 < s j) (hv : ∀ j i, 0 ≤ v j i)
    (cal : ∀ j, ∑ i, model (v j i) (x i) (s j) = 1-u j)
    (witness : ∃ w : J → I → ℝ, (∀ j i, 0 ≤ w j i) ∧
      (∀ j i, v j i = 0 → w j i = 0) ∧ (∀ j, ∑ i, w j i = 1-u j) ∧
      (∀ i, ∑ j, w j i = c i) ∧ A ≤ max 0 (objective u v w)) :
    A ≤ max 0 (budget u s c x) := by
  obtain ⟨w,hw,mask,mass,cols,upper⟩ := witness
  have b := certificate u s v w c x hs hv hw mask mass cols cal
  -- the penalty is a sum of squares, hence nonnegative
  have k : 0 ≤ penalty v w x s := by
    unfold penalty residual
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  -- objective <= budget, so max 0 objective <= max 0 budget
  exact upper.trans (max_le_max le_rfl (by linarith only [b,k]))

end Bridge.Entropy
