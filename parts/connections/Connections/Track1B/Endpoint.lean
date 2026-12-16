import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Track 1B, item 1.7: endpoint work under a variation budget

Sources:
- C:\Users\17175\Downloads\math\GKResearchMap.md:173 "Put
  $\bar v=(\int_a^b v(t)\,dt)/(b-a)$ and $\bar u=(f(b)-f(a))/(b-a)$. Subtract
  the means and apply Cauchy-Schwarz to obtain" (display at lines 175-179:
  $|W-\bar v(f(b)-f(a))|^2 \le (\int_a^b (v-\bar v)^2\,dt)(\int_a^b(f'-\bar u)^2\,dt)$),
  and :181 "Equality holds when $f'-\bar u$ is proportional to $v-\bar v$."
- C:\Users\17175\Downloads\math\GKOpportunityMap.md:292 "bound
  $\lvert W-\bar v\Delta f\rvert\le\|v-\bar v\|_2\|f'-\overline{f'}\|_2$.
  Equality uses proportional centered signals."

Finite-sum form. Index set `i`, positive weights `w i`, force samples
`v i`, path-velocity samples `x i`. The weighted sums define discrete
displacement (`sum w x`), work (`sum w v x`), and means (`mean w v`,
`mean w x`). When the weights are quadrature weights, these sums approximate
the corresponding continuous quantities. The integral bound and quadrature
convergence are outside this formalization.

The source states only the "if" half of the equality case. The exact
equality case also includes constant v (then both sides are zero); the
`iff` below includes it.

References (checked 2026-12-16 at the publisher page).

* The Cauchy-Schwarz inequality with its equality case is classical; see
  J. M. Steele, "The Cauchy-Schwarz Master Class: An Introduction to the Art
  of Mathematical Inequalities", Cambridge University Press, 2004,
  doi:10.1017/CBO9780511817106. The centered form here is the same
  inequality applied to mean-subtracted samples.
-/

namespace Connections.Track1B.Endpoint

open Finset

variable {I : Type*} [Fintype I]

/-- Weighted mean. -/
noncomputable def mean (w g : I -> Real) : Real :=
  (univ.sum fun i => w i * g i) / univ.sum w

theorem centered_sum (w g : I -> Real) (hW : Not (univ.sum w = 0)) :
    (univ.sum fun i => w i * (g i - mean w g)) = 0 := by
  simp only [mul_sub, sum_sub_distrib, <- sum_mul, mean]
  field_simp
  ring

/-- Discrete work minus the mean force times the discrete displacement is
the weighted sum of centered products of force and velocity. -/
theorem endpoint_identity (w v x : I -> Real) (hW : Not (univ.sum w = 0)) :
    (univ.sum fun i => w i * v i * x i) - mean w v * (univ.sum fun i => w i * x i) =
      univ.sum fun i => w i * (v i - mean w v) * (x i - mean w x) := by
  have e : forall i, w i * (v i - mean w v) * (x i - mean w x) =
      w i * v i * x i - mean w v * (w i * x i) - mean w x * (w i * (v i - mean w v)) := by
    intro i
    ring
  simp only [e, sum_sub_distrib, <- mul_sum, centered_sum w v hW]
  ring

/-- Weighted Cauchy-Schwarz with the Lagrange-type remainder used for both
the bound and the equality case. -/
private theorem remainder (w a b : I -> Real) :
    (univ.sum fun i => w i * ((univ.sum fun j => w j * a j ^ 2) * b i -
        (univ.sum fun j => w j * a j * b j) * a i) ^ 2) =
      (univ.sum fun j => w j * a j ^ 2) *
        ((univ.sum fun j => w j * a j ^ 2) * (univ.sum fun j => w j * b j ^ 2) -
          (univ.sum fun j => w j * a j * b j) ^ 2) := by
  set A := univ.sum fun j => w j * a j ^ 2
  set B := univ.sum fun j => w j * b j ^ 2
  set C := univ.sum fun j => w j * a j * b j
  have e : forall i, w i * (A * b i - C * a i) ^ 2 =
      A ^ 2 * (w i * b i ^ 2) - 2 * A * C * (w i * a i * b i) + C ^ 2 * (w i * a i ^ 2) := by
    intro i
    ring
  simp only [e, sum_add_distrib, sum_sub_distrib, <- mul_sum]
  ring

theorem cauchy_schwarz (w a b : I -> Real) (hw : forall i, 0 < w i) :
    (univ.sum fun i => w i * a i * b i) ^ 2 <=
      (univ.sum fun i => w i * a i ^ 2) * (univ.sum fun i => w i * b i ^ 2) := by
  have r := remainder w a b
  have hA : 0 <= univ.sum fun j => w j * a j ^ 2 :=
    sum_nonneg fun j _ => mul_nonneg (hw j).le (sq_nonneg _)
  have hR : 0 <= univ.sum fun i => w i * ((univ.sum fun j => w j * a j ^ 2) * b i -
      (univ.sum fun j => w j * a j * b j) * a i) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  rcases hA.lt_or_eq with hA | hA
  . nlinarith
  . have a0 : forall i, a i = 0 := by
      intro i
      have := (sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hw j).le (sq_nonneg (a j)))).mp hA.symm i (mem_univ i)
      have := (mul_eq_zero.mp this).resolve_left (hw i).ne'
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    simp [a0]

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
      have := (sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hw j).le (sq_nonneg (A * b j - C * a j)))).mp z i (mem_univ i)
      have := (mul_eq_zero.mp this).resolve_left (hw i).ne'
      have := pow_eq_zero_iff (two_ne_zero) |>.mp this
      field_simp
      linarith
    . left
      intro i
      have := (sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hw j).le (sq_nonneg (a j)))).mp hA.symm i (mem_univ i)
      have := (mul_eq_zero.mp this).resolve_left (hw i).ne'
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  . intro h
    rcases h with a0 | hc
    . simp [hAdef, hCdef, a0]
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
and (mean force) x (displacement) is at most the product of the two centered
energies. -/
theorem endpoint_bound [Nonempty I] (w v x : I -> Real) (hw : forall i, 0 < w i) :
    ((univ.sum fun i => w i * v i * x i) - mean w v * (univ.sum fun i => w i * x i)) ^ 2 <=
      (univ.sum fun i => w i * (v i - mean w v) ^ 2) *
        (univ.sum fun i => w i * (x i - mean w x) ^ 2) := by
  have hW : Not (univ.sum w = 0) := (sum_pos (fun i _ => hw i) univ_nonempty).ne'
  rw [endpoint_identity w v x hW]
  exact cauchy_schwarz w (fun i => v i - mean w v) (fun i => x i - mean w x) hw

/-- Exact equality case: either the force is constant, or the centered
velocity is a multiple of the centered force. -/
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
