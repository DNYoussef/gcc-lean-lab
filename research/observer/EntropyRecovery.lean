import Sufficiency
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A finite Pinsker estimate for the reference posterior, with natural logs. -/
set_option autoImplicit false
noncomputable section
namespace Observer.EntropyRecovery
open Translation DualReading ModularGap Real
variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z]

private theorem poly_pos (t : Real) : 0 < 1 + t + t^2/3 := by
  linarith [sq_nonneg (2*t+3)]

private theorem log_poly (t : Real) : t - t^2/6 <= log (1 + t + t^2/3) := by
  let g := fun x : Real => log (1 + x + x^2/3) - x + x^2/6
  have dg (x : Real) : HasDerivAt g (x^3 / (9 * (1 + x + x^2/3))) x := by
    have u := hasDerivAt_id' x
    have v := u.pow 2
    have a := poly_pos x
    have h := (((((u.const_add 1).add (v.div_const 3)).log a.ne').sub u).add
      (v.div_const 6))
    convert h using 1
    norm_num
    generalize hy : 1 + x + x^2/3 = y at *
    field_simp
    rw [<- hy]
    ring
  have diff : Differentiable Real g := fun x => (dg x).differentiableAt
  have h : g 0 <= g t := by
    rcases le_total 0 t with ht|ht
    . apply monotoneOn_of_deriv_nonneg (convex_Ici 0) diff.continuous.continuousOn
        diff.differentiableOn _ (Set.self_mem_Ici) ht ht
      intro x hx
      have hx' : 0 <= x := interior_subset hx
      rw [(dg x).deriv]
      exact div_nonneg (pow_nonneg hx' _) (mul_pos (by norm_num) (poly_pos x)).le
    . apply antitoneOn_of_deriv_nonpos (convex_Iic 0) diff.continuous.continuousOn
        diff.differentiableOn _ ht (Set.self_mem_Iic) ht
      intro x hx
      have hx' : x <= 0 := Set.mem_Iic.mp (interior_subset hx)
      rw [(dg x).deriv, pow_succ]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (sq_nonneg _) hx') (mul_pos (by norm_num) (poly_pos x)).le
  norm_num [g] at h
  linarith

private theorem dual {p q : Real} (hp : 0 <= p) (hq : 0 <= q)
    (hs : 0 < p -> 0 < q) (t : Real) :
    (p-q)*t - (p+2*q)*t^2/6 <= q-p + p*(log p-log q) := by
  rcases hp.eq_or_lt with h|h
  . rw [<- h]
    linarith only [mul_nonneg hq (poly_pos t).le]
  have a := mul_pos (hs h) (poly_pos t)
  have b := log_le_sub_one_of_pos (div_pos a h)
  rw [log_div a.ne' h.ne', log_mul (hs h).ne' (poly_pos t).ne'] at b
  have c := mul_le_mul_of_nonneg_left b hp
  rw [mul_sub p (_ / _) 1, mul_div_assoc', mul_comm p (_ * _), mul_div_assoc, div_self h.ne'] at c
  linarith only [c, mul_le_mul_of_nonneg_left (log_poly t) hp]

/-- Pinsker's inequality in the test convention used by Simulates. -/
theorem pinsker (p q : Law X) (hs : supported p q) (f : X -> Prob) :
    2 * (mean p f - mean q f)^2 <= rel p q := by
  let d := mean p f - mean q f
  have point (x : X) :
      4*d*(p.mass x*(f x).val - q.mass x*(f x).val) - 2*d*(p.mass x-q.mass x)
      - (p.mass x+2*q.mass x)*(4*d^2)/6 <=
      q.mass x-p.mass x + p.mass x*(log (p.mass x)-log (q.mass x)) := by
    have small : (4*d*((f x).val-1/2))^2 <= 4*d^2 := by
      rw [mul_pow]
      have h : ((f x).val-1/2)^2 <= 1/4 := by
        linarith [mul_nonneg (f x).property.1 (sub_nonneg.mpr (f x).property.2)]
      linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (4*d))]
    have w : 0 <= p.mass x + 2*q.mass x := by linarith [p.pos x, q.pos x]
    linarith only [dual (p.pos x) (q.pos x) (hs x) (4*d*((f x).val-1/2)),
      mul_le_mul_of_nonneg_left small w]
  have k := Finset.sum_le_sum (s := Finset.univ) fun x _ => point x
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, <- Finset.mul_sum,
    <- Finset.sum_div, <- Finset.sum_mul, p.total, q.total] at k
  unfold rel mean
  dsimp [d, mean] at k
  linarith only [k]

/-- The same reference posterior controls the expectation error of every test. -/
theorem posterior (p q : Law X) (K : X -> Law Y)
    (hq : forall y, 0 < (send q K).mass y) (hs : supported p q) (f : X -> Prob) :
    2 * (mean (send p K) (pull (reverse q K hq) f) - mean p f)^2 <=
      rel p q - rel (send p K) (send q K) := by
  cases joint_tests p K (reverse q K hq) f
  rename_i a b
  have k := pinsker _ _ (reconstruct_support p q K hq hs) (fun i => f i.1)
  rw [a,b,<- deficit p q K hq hs] at k
  linarith only [k]

theorem simulate (P : S -> Law X) (q : Law X) (K : X -> Law Y)
    (hq : forall y, 0 < (send q K).mass y) (hs : forall s, supported (P s) q)
    {e : Real} (he : 0 <= e)
    (loss : forall s, rel (P s) q - rel (send (P s) K) (send q K) <= 2*e^2) :
    Simulates (fun s => send (P s) K) P e := by
  refine Exists.intro (reverse q K hq) (fun s f => ?_)
  have h := (posterior (P s) q K hq (hs s) f).trans (loss s)
  exact (sq_le_sq.mp (le_of_mul_le_mul_left h (by norm_num))).trans_eq (abs_of_nonneg he)

private theorem send_chain (p : Law X) (K : X -> Law Y) (J : Y -> Law Z) :
    send p (chain K J) = send (send p K) J := by
  have eq : (send p (chain K J)).mass = (send (send p K) J).mass := by
    funext z
    simp only [send, chain, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  generalize send p (chain K J) = a at *
  generalize send (send p K) J = b at *
  cases a
  cases b
  congr

/-- A common reference across two stages allows squared error budgets
to add. Only the final output needs full reference support. -/
theorem two_stage (P : S -> Law X) (q : Law X) (K : X -> Law Y) (J : Y -> Law Z)
    (hq : forall z, 0 < (send (send q K) J).mass z)
    (hs : forall s, supported (P s) q) {a b : Real}
    (first : forall s, rel (P s) q - rel (send (P s) K) (send q K) <= 2*a^2)
    (second : forall s, rel (send (P s) K) (send q K) -
      rel (send (send (P s) K) J) (send (send q K) J) <= 2*b^2) :
    Simulates (fun s => send (send (P s) K) J) P (sqrt (a^2 + b^2)) := by
  simp_rw [<- send_chain]
  apply simulate P q (chain K J) (by rw [send_chain]; exact hq) hs (sqrt_nonneg _)
  intro s
  rw [send_chain, send_chain, sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  linarith only [first s, second s]

open Sufficiency

/-- At the low endpoint the midpoint posterior gives the alarm probability
1/22 instead of zero. This quantifies the loss at a specified hypothesis. -/
theorem clock_lower :
    1/242 <= rel (full clock lo) (full clock FlagFisher.midpoint) -
      rel (bit clock lo) (bit clock FlagFisher.midpoint) := by
  have hq : forall y, 0 < (send (full clock FlagFisher.midpoint) merge).mass y := by
    rw [compressed]
    intro y
    cases y <;> norm_num [bit, u, ClockFilter.mix, clock, FlagFisher.midpoint]
  have hs : supported (full clock lo) (full clock FlagFisher.midpoint) := by
    intro x _
    fin_cases x <;> norm_num [full, triple, clock, FlagFisher.midpoint, u, ClockFilter.mix]
  have h := posterior _ _ merge hq hs alarm
  have error : mean (send (full clock lo) merge)
      (pull (reverse (full clock FlagFisher.midpoint) merge hq) alarm) -
      mean (full clock lo) alarm = 1/22 := by
    simp only [reverse, pull, mean, compressed]
    norm_num [alarm, merge, binaryLaw, lo, hi, Fin.sum_univ_succ, bit, full, triple,
      clock, FlagFisher.midpoint, u, ClockFilter.mix]
  rw [error, compressed, compressed] at h
  exact le_trans (by norm_num) h

end Observer.EntropyRecovery
