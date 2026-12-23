import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Track 1B, item 1.7: endpoint work under a variation budget

The project's private notes discuss a continuous estimate. Sufficient
hypotheses are `a < b`, an absolutely continuous real path f on `[a,b]` and
square-integrable force v and velocity f' there. Define work W as the
integral of v f'. Write vbar and ubar for the interval means of v and f'.
Absolute continuity gives integral f' = f(b) - f(a), so ubar is
`(f(b) - f(a)) / (b - a)`. Centering and applying Cauchy-Schwarz gives

  |W - vbar (f(b)-f(a))|^2 <= (int_a^b (v-vbar)^2 dt)(int_a^b (f'-ubar)^2 dt).

Proportional centered signals give equality. This continuous calculation is
background to the finite-sum theorems.

Finite-sum form. For a nonempty finite index set, the positive weights `w i`,
force samples `v i` and velocity samples `x i` define discrete displacement
(`sum w x`), work (`sum w v x`) and means (`mean w v`, `mean w x`).
If a quadrature rule converges for the chosen representatives of f', v
and v f', its sums approximate displacement, integrated force and work,
respectively. The integral bound and quadrature convergence are outside
this formalization.

The source states only the "if" half of the equality case. The exact
equality case also includes constant v (then both sides are zero); the
`iff` below includes it.

Idea of the argument. Three steps. (1) Centering: the work minus mean force times displacement
equals the weighted sum of the products of centered force and centered velocity
(`endpoint_identity`); centering the velocity changes nothing because the centered force has
weighted sum zero. (2) A
weighted Cauchy-Schwarz inequality for those centered samples, proved from a Lagrange-type
identity: for `A = sum w a^2`, `B = sum w b^2`, `C = sum w a b`, the weighted sum of squares
`sum w (A b - C a)^2` equals `A (A B - C^2)` (`remainder`), so it is nonnegative. If `A > 0`,
dividing by `A` gives `C^2 <= A B`; if `A = 0`, every `a i`
is zero because the weights are positive, so `C = 0` and equality holds. (3) The equality case:
when `A > 0` the sum `sum w (A b - C a)^2` vanishes exactly when `b = (C / A) a` entry by entry,
because all weights are positive.

Comparison with published work. Statement: the Cauchy-Schwarz inequality and its equality
case (proportional vectors) are standard. The Lagrange identity writes the gap as a sum of
squares of 2 x 2 minors [WikiLagrange2026] (unweighted form read); equality holds exactly when
all minors vanish, i.e. `a = 0` or `b` is a multiple of `a` (our reading of the identity, not
stated on the page; if `a_i` is nonzero, `b_j = (b_i / a_i) a_j`). Bounding a covariance by
Cauchy-Schwarz on centered variables is standard (no
source consulted here); the weights play the role of the measure.
[Steele2004] has a chapter titled "Lagrange's Identity
and Minkowski's Conjecture" (catalogue entry only; its text was not read). Route, for the
inequality: variant. The published
Lagrange identity gives a sum of pairwise squares. Applying it to `sqrt(w i) * a i` and
`sqrt(w i) * b i` gives the weighted gap as `sum_(i<j) w i * w j * (a i * b j - a j * b i)^2`.
The Lean proof uses a different sum of squares: when `A > 0`, it subtracts the weighted
projection `(C/A) a` from `b` and scales the difference by `A`. The equality argument can be
derived from either identity; we derived ours ourselves and read no published proof of the
weighted residual form. The centered endpoint argument applies the weighted result after
subtracting means.

References and reading scope of each source.

* [Steele2004] J. M. Steele, "The Cauchy-Schwarz Master Class: An Introduction to the Art
  of Mathematical Inequalities", Cambridge University Press, 2004,
  doi:10.1017/CBO9780511817106 (catalogue entry only: Chapter 1 "Starting with Cauchy" and
  Chapter 3 "Lagrange's Identity and Minkowski's Conjecture"; no theorem is claimed).
* [WikiLagrange2026] Wikipedia contributors, "Lagrange's identity", Wikipedia, 2026,
  en.wikipedia.org/wiki/Lagrange%27s_identity (the sum form: the product of the sums of squares
  minus the squared dot product equals the sum over pairs `i < j` of `(a_i b_j - a_j b_i)^2`;
  it says this implies Cauchy's inequality).
-/

namespace Connections.Track1B.Endpoint

open Finset

variable {I : Type*} [Fintype I]

/-- Weighted mean of `g`: `(sum w g) / (sum w)`, the weighted sum divided by the total weight.
Lean defines division by zero to return `0`. `centered_sum` and `endpoint_identity` assume a
nonzero total weight; the endpoint bound and equality theorem get it from positive weights on a
nonempty index set. -/
noncomputable def mean (w g : I -> Real) : Real :=
  (univ.sum fun i => w i * g i) / univ.sum w

/-- Centered samples have weighted sum zero: `sum w (g - mean g) = sum w g - mean g * sum w
= 0`, when the total weight is nonzero. -/
theorem centered_sum (w g : I -> Real) (hW : Not (univ.sum w = 0)) :
    (univ.sum fun i => w i * (g i - mean w g)) = 0 := by
  -- Split the sum into `sum w g` and `mean g * sum w`, unfold the mean, and cancel `sum w`.
  simp only [mul_sub, sum_sub_distrib, <- sum_mul, mean]
  field_simp
  ring

/-- Discrete work minus the mean force times the discrete displacement is
the weighted sum of centered products of force and velocity. Write `W = sum w`. The identity
holds for real weights when `W` is nonzero. If every `w i / W` is nonnegative, these form a
probability distribution and dividing by `W` gives the covariance identity
`E[v x] - E[v] E[x] = E[(v - E v)(x - E x)]`. -/
theorem endpoint_identity (w v x : I -> Real) (hW : Not (univ.sum w = 0)) :
    (univ.sum fun i => w i * v i * x i) - mean w v * (univ.sum fun i => w i * x i) =
      univ.sum fun i => w i * (v i - mean w v) * (x i - mean w x) := by
  -- Expand one term of the right side: `w (v - mv)(x - mx) = w v x - mv (w x) - mx (w (v - mv))`.
  have e : forall i, w i * (v i - mean w v) * (x i - mean w x) =
      w i * v i * x i - mean w v * (w i * x i) - mean w x * (w i * (v i - mean w v)) := by
    intro i
    ring
  -- Sum the expansion over `i`; the last piece is a constant times `sum w (v - mv)`, which
  -- vanishes by `centered_sum`, leaving exactly the left side.
  simp only [e, sum_sub_distrib, <- mul_sum, centered_sum w v hW]
  ring

/-- This polynomial identity supplies the sum of squares used to prove weighted Cauchy-Schwarz
and characterize equality. With `A = sum w a^2`, `B = sum w b^2`, `C = sum w a b`:
`sum w (A b - C a)^2 = A (A B - C^2)`. No hypothesis on the weights is needed; it is a
polynomial identity. -/
private theorem remainder (w a b : I -> Real) :
    (univ.sum fun i => w i * ((univ.sum fun j => w j * a j ^ 2) * b i -
        (univ.sum fun j => w j * a j * b j) * a i) ^ 2) =
      (univ.sum fun j => w j * a j ^ 2) *
        ((univ.sum fun j => w j * a j ^ 2) * (univ.sum fun j => w j * b j ^ 2) -
          (univ.sum fun j => w j * a j * b j) ^ 2) := by
  set A := univ.sum fun j => w j * a j ^ 2
  set B := univ.sum fun j => w j * b j ^ 2
  set C := univ.sum fun j => w j * a j * b j
  -- Expand the square termwise: `A^2 (w b^2) - 2 A C (w a b) + C^2 (w a^2)`.
  have e : forall i, w i * (A * b i - C * a i) ^ 2 =
      A ^ 2 * (w i * b i ^ 2) - 2 * A * C * (w i * a i * b i) + C ^ 2 * (w i * a i ^ 2) := by
    intro i
    ring
  -- Summing gives `A^2 B - 2 A C^2 + C^2 A = A (A B - C^2)`; `ring` does the final algebra.
  simp only [e, sum_add_distrib, sum_sub_distrib, <- mul_sum]
  ring

/-- Weighted Cauchy-Schwarz: `(sum w a b)^2 <= (sum w a^2)(sum w b^2)` for positive weights.
Proof: by `remainder` the weighted sum of squares `sum w (A b - C a)^2` is `A (A B - C^2)`,
and it is `>= 0`; if `A > 0` divide by `A`. If `A = 0`, every `a i` is zero (positive weights
times squares summing to zero), so `C = 0` and both sides are `0`. -/
theorem cauchy_schwarz (w a b : I -> Real) (hw : forall i, 0 < w i) :
    (univ.sum fun i => w i * a i * b i) ^ 2 <=
      (univ.sum fun i => w i * a i ^ 2) * (univ.sum fun i => w i * b i ^ 2) := by
  have r := remainder w a b
  -- `A >= 0` and the remainder sum is `>= 0`: sums of nonnegative terms.
  have hA : 0 <= univ.sum fun j => w j * a j ^ 2 :=
    sum_nonneg fun j _ => mul_nonneg (hw j).le (sq_nonneg _)
  have hR : 0 <= univ.sum fun i => w i * ((univ.sum fun j => w j * a j ^ 2) * b i -
      (univ.sum fun j => w j * a j * b j) * a i) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  rcases hA.lt_or_eq with hA | hA
  -- Case `A > 0`: `0 <= A (A B - C^2)` forces `A B - C^2 >= 0`; `nlinarith` multiplies out
  -- the contrapositive (if `A B - C^2 < 0` then `A (A B - C^2) < 0`).
  . nlinarith
  -- Case `A = 0`: a sum of nonnegative terms `w a^2` is zero, so each term is zero; as `w > 0`,
  -- each `a i = 0`, and then `C = 0` too (`simp [a0]`).
  . have a0 : forall i, a i = 0 := by
      intro i
      have := (sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hw j).le (sq_nonneg (a j)))).mp hA.symm i (mem_univ i)
      have := (mul_eq_zero.mp this).resolve_left (hw i).ne'
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    simp [a0]

/-- Equality case of weighted Cauchy-Schwarz, for positive weights: `C^2 = A B` exactly when
`a` is identically zero or `b = c a` for some real `c`. The direction left to right uses
`remainder`: if `A = 0`, positivity of the weights forces every `a i` to be zero. If `A > 0`,
equality makes `sum w (A b - C a)^2 = 0`, so each residual `A b i - C a i` is zero and
`b = (C / A) a`. Conversely, `a = 0` gives `A = C = 0`, and `b = c a` gives `C = c A` and
`B = c^2 A`, so `C^2 = A B` in both cases. -/
theorem cauchy_schwarz_eq_iff (w a b : I -> Real) (hw : forall i, 0 < w i) :
    (univ.sum fun i => w i * a i * b i) ^ 2 =
        (univ.sum fun i => w i * a i ^ 2) * (univ.sum fun i => w i * b i ^ 2) <->
      (forall i, a i = 0) \/ exists c : Real, forall i, b i = c * a i := by
  have r := remainder w a b
  set A := univ.sum fun j => w j * a j ^ 2 with hAdef
  set B := univ.sum fun j => w j * b j ^ 2 with hBdef
  set C := univ.sum fun j => w j * a j * b j with hCdef
  have hA : 0 <= A := sum_nonneg fun j _ => mul_nonneg (hw j).le (sq_nonneg _)
  constructor
  . intro h
    rcases hA.lt_or_eq with hA | hA
    . right
      refine Exists.intro (C / A) (fun i => ?_)
      have z : (univ.sum fun i => w i * (A * b i - C * a i) ^ 2) = 0 := by
        rw [r, h]
        ring
      -- Use `sum_eq_zero_iff_of_nonneg` to isolate the term at `i`. Since `w i > 0`, that term
      -- can vanish only if the squared residual vanishes.
      have := (sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hw j).le (sq_nonneg (A * b j - C * a j)))).mp z i (mem_univ i)
      have := (mul_eq_zero.mp this).resolve_left (hw i).ne'
      have := pow_eq_zero_iff (two_ne_zero) |>.mp this
      -- Since `A > 0`, clear the denominator in `b i = (C / A) a i` and use the residual
      -- equality `A b i = C a i` already proved.
      field_simp
      linarith
    -- `A = 0`: as in `cauchy_schwarz`, every `a i` is zero.
    . left
      intro i
      have := (sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hw j).le (sq_nonneg (a j)))).mp hA.symm i (mem_univ i)
      have := (mul_eq_zero.mp this).resolve_left (hw i).ne'
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  -- Backward direction. If `a = 0` then `A = C = 0`, so `C^2 = A B` for any `B`.
  . intro h
    rcases h with a0 | hc
    . simp [hAdef, hCdef, a0]
    -- If `b = c a`: `C = c A` and `B = c^2 A`, so `C^2 = c^2 A^2 = A B`.
    . cases hc with
      | intro c hb =>
        have hC : C = c * A := by
          rw [hCdef, hAdef, mul_sum]
          exact sum_congr rfl fun i _ => by rw [hb i]; ring
        have hB : B = c ^ 2 * A := by
          rw [hBdef, hAdef, mul_sum]
          exact sum_congr rfl fun i _ => by rw [hb i]; ring
        rw [hC, hB]
        ring

/-- The source's bound in finite-sum form: the squared gap between the work
and (mean force) x (displacement) is at most the product of the weighted sums of squared
deviations of force and of velocity from their respective means. Hypotheses: positive weights and a
nonempty index set (so the total weight is
positive and can be canceled in the centering identity). Proof: rewrite the left side by
`endpoint_identity`, then
apply weighted Cauchy-Schwarz to the centered samples. -/
theorem endpoint_bound [Nonempty I] (w v x : I -> Real) (hw : forall i, 0 < w i) :
    ((univ.sum fun i => w i * v i * x i) - mean w v * (univ.sum fun i => w i * x i)) ^ 2 <=
      (univ.sum fun i => w i * (v i - mean w v) ^ 2) *
        (univ.sum fun i => w i * (x i - mean w x) ^ 2) := by
  have hW : Not (univ.sum w = 0) := (sum_pos (fun i _ => hw i) univ_nonempty).ne'
  rw [endpoint_identity w v x hW]
  exact cauchy_schwarz w (fun i => v i - mean w v) (fun i => x i - mean w x) hw

/-- Exact equality case: either the force is constant, or the centered
velocity is a multiple of the centered force. Same hypotheses as `endpoint_bound`. Proof: rewrite
by `endpoint_identity`, apply `cauchy_schwarz_eq_iff` to the centered samples, and read
"centered force is zero" as "force equals its mean". -/
theorem endpoint_eq_iff [Nonempty I] (w v x : I -> Real) (hw : forall i, 0 < w i) :
    ((univ.sum fun i => w i * v i * x i) - mean w v * (univ.sum fun i => w i * x i)) ^ 2 =
        (univ.sum fun i => w i * (v i - mean w v) ^ 2) *
          (univ.sum fun i => w i * (x i - mean w x) ^ 2) <->
      (forall i, v i = mean w v) \/
        exists c : Real, forall i, x i - mean w x = c * (v i - mean w v) := by
  have hW : Not (univ.sum w = 0) := (sum_pos (fun i _ => hw i) univ_nonempty).ne'
  rw [endpoint_identity w v x hW,
    cauchy_schwarz_eq_iff w (fun i => v i - mean w v) (fun i => x i - mean w x) hw]
  simp only [sub_eq_zero]

end Connections.Track1B.Endpoint
