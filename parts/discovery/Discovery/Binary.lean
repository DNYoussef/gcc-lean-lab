import GKResearchLab.EntropyMixing
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination

/-! A strict binary entropy bound via one derivative in the upper endpoint.
The weights are fixed. All logarithms are natural. -/
noncomputable section
namespace Discovery.Entropy
open Real Set

def phi (x : ℝ) : ℝ := x * log x

theorem dphi {f : ℝ → ℝ} {x y : ℝ} (h : HasDerivAt f y x) (hp : 0 < f x) :
    HasDerivAt (fun z => phi (f z)) ((log (f x) + 1)*y) x :=
  (Real.hasDerivAt_mul_log hp.ne').comp x h

/-- An upper bound on a logarithmic increment from the strict sinh inequality. -/
theorem log_step {t m : ℝ} (ht : 0 < t) (hm : 0 < m) (h : m < t^2) :
    √m * t * (log (t^2) - log m) < t^2 - m := by
  have hr := sqrt_pos.mpr hm
  have hs : √m < t := (sqrt_lt_sqrt hm.le h).trans_eq (sqrt_sq ht.le)
  have g := Real.self_lt_sinh_iff.mpr (Real.log_pos ((one_lt_div hr).mpr hs))
  rw [Real.sinh_eq,Real.exp_neg,Real.exp_log (div_pos ht hr),inv_div,
    Real.log_div ht.ne' hr.ne',Real.log_sqrt hm.le] at g
  have d := mul_lt_mul_of_pos_left g (mul_pos hr ht)
  rw [show √m * t * ((t/√m - √m/t)/2) = (t^2-m)/2 by
    have hh := sq_sqrt hm.le
    field_simp
    nlinarith] at d
  rw [Real.log_pow]
  norm_num
  linarith

/-- Two elementary weighted squares supply the sharp derivative constant. -/
private theorem moment_bound {p q t a : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : p+q=1) :
    2*p*q*(t+a) ≤ √(p*t^2 + q*a^2) := by
  have h1 : 4*p*q ≤ 1 := by nlinarith [sq_nonneg (p-q),congrArg (fun r : ℝ => r^2) hs]
  have h2 : (2*p*q*(t+a))^2 ≤ p*t^2 + q*a^2 := by
    calc
      _ = (4*p*q)*(p*q*(t+a)^2) := by ring
      _ ≤ 1*(p*q*(t+a)^2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ p*t^2 + q*a^2 := by
        have a1 := congrArg (fun x : ℝ => x * (p*t^2+q*a^2)) hs
        dsimp only at a1
        nlinarith only [sq_nonneg (p*t-q*a),a1]
  exact (le_abs_self _).trans (abs_le_sqrt h2)

private theorem step {p q t a : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : p+q=1)
    (ha : 0 < a) (hat : a < t) :
    2*p*t*(log (t^2) - log (p*t^2 + q*a^2)) < t-a := by
  have ht := ha.trans hat
  have eq : t^2 - (p*t^2+q*a^2) = q*(t+a)*(t-a) := by
    have m : p = 1-q := by linarith
    rw [m]
    ring
  have lt : p*t^2+q*a^2 < t^2 := sub_pos.mp (eq.symm ▸
    (show 0 < q*(t+a)*(t-a) by have : 0 < t-a := sub_pos.mpr hat; positivity))
  have hm : 0 < p*t^2+q*a^2 := by positivity
  have d := log_step ht hm lt
  have z := mul_lt_mul_of_pos_left d (show 0 < 2*p by positivity)
  have v := mul_le_mul_of_nonneg_right (moment_bound (t := t) (a := a) hp hq hs)
    (sub_nonneg.mpr hat.le)
  apply lt_of_mul_lt_mul_left _ (sqrt_nonneg (p*t^2+q*a^2))
  rw [eq] at z
  linarith only [z,v]

theorem binary_strict {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q=1)
    (ha : 0 < a) (hab : a < b) :
    2*(p*phi (b^2) + q*phi (a^2) - phi (p*b^2+q*a^2)) < (b-a)^2 := by
  have gap := sq_pos_of_pos (sub_pos.mpr hab)
  rcases hp.eq_or_lt with u|hp
  · rw [← u] at hs ⊢
    simp only [zero_add] at hs
    simpa [hs] using gap
  rcases hq.eq_or_lt with u|hq
  · rw [← u] at hs ⊢
    simp only [add_zero] at hs
    simpa [hs] using gap
  let F (t : ℝ) := (t-a)^2 - 2*(p*phi (t^2) + q*phi (a^2) - phi (p*t^2+q*a^2))
  have hd (t : ℝ) (ht : a ≤ t) : HasDerivAt F
      (2*((t-a) - 2*p*t*(log (t^2)-log (p*t^2+q*a^2)))) t := by
    have tp := ha.trans_le ht
    have g := (hasDerivAt_id' t).fun_pow 2
    have l := dphi g (by positivity)
    have r := dphi ((g.const_mul p).add_const (q*a^2)) (by positivity)
    apply (((((hasDerivAt_id' t).sub_const a).fun_pow 2).sub
      ((((l.const_mul p).add_const (q*phi (a^2))).sub r).const_mul 2))).congr_deriv
    dsimp
    ring
  have mono : StrictMonoOn F (Ici a) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    intro x hx
    rw [interior_Ici,mem_Ioi] at hx
    rw [(hd x hx.le).deriv]
    exact mul_pos (by norm_num) (sub_pos.mpr (step hp hq hs ha hx))
  have z : F a = 0 := by
    dsimp [F]
    rw [← add_mul,hs,one_mul,← add_mul,hs]
    ring
  have g := mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hab.le) hab
  rw [z] at g
  exact sub_pos.mp g
end Discovery.Entropy
