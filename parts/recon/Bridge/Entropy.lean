import Bridge.Probes
import Discovery.Uniform
import Observations.Flux

/-! A finite entropy calculation for the right side of the proposed product
inequality. No arithmetic object or filtered lattice is assumed or constructed.
Prices are arbitrary and the estimate works for weights with structural zeros. -/
noncomputable section
namespace Bridge.Entropy
open Finset Real GK GK.EntropyMixing

def eta (x : ℝ) := -x*log x
def reward (v w : ℝ) := w * log v + eta w
def model (v x s : ℝ) := v * exp x / s
def residual (w q : ℝ) := (√w - √q)^2

theorem entry {v w s : ℝ} (x : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : 0 < s)
    (mask : v = 0 → w = 0) :
    reward v w + w*x + residual w (model v x s) ≤ w*log s + model v x s - w := by
  have nq : 0 ≤ model v x s := by unfold model; positivity
  rcases hw.eq_or_lt with z|p
  · rw [← z]
    simp [reward,eta,residual,sq_sqrt nq]
  have vp : 0 < v := hv.lt_of_ne (fun e => p.ne' (mask e.symm))
  have qp : 0 < model v x s := by unfold model; positivity
  have logq : log (model v x s) = log v + x - log s := by
    rw [model,log_div (by positivity) hs.ne',log_mul vp.ne' (exp_pos x).ne',log_exp]
  have r := log_le_sub_one_of_pos (div_pos (sqrt_pos.mpr qp) (sqrt_pos.mpr p))
  rw [log_div (by positivity) (by positivity), log_sqrt qp.le,log_sqrt hw,logq] at r
  have t := mul_le_mul_of_nonneg_left r hw
  have k : w * (√(model v x s) / √w) = √w * √(model v x s) := by
    rw [← mul_div_assoc, div_eq_iff (sqrt_pos.mpr p).ne']
    linear_combination -(√(model v x s))*sq_sqrt hw
  rw [mul_sub w (_ / _) 1,k] at t
  unfold residual reward eta
  linarith only [t, sq_sqrt hw, sq_sqrt nq]

variable {I J : Type*} [Fintype I]

/-- A finite row of total m. s is the normalizer making the model mass m. -/
theorem row (v w x : I → ℝ) {s m : ℝ} (hs : 0 < s)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (mask : ∀ i, v i = 0 → w i = 0)
    (mass : ∑ i, w i = m) (cal : ∑ i, model (v i) (x i) s = m) :
    (∑ i, reward (v i) (w i)) + (∑ i, w i * x i) +
    (∑ i, residual (w i) (model (v i) (x i) s)) ≤ m * log s := by
  have b := sum_le_sum (s := (univ : Finset I))
    (fun i _ => entry (x i) (hv i) (hw i) hs (mask i))
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,mass,cal] at b
  linarith

variable [Fintype J]

def objective (u : J → ℝ) (v w : J → I → ℝ) :=
  (∑ j, eta (u j)) + ∑ j, ∑ i, reward (v j i) (w j i)

def budget (u s : J → ℝ) (c x : I → ℝ) :=
  (∑ j, eta (u j)) + (∑ j, (1-u j)*log (s j)) - ∑ i, c i * x i

def penalty (v w : J → I → ℝ) (x : I → ℝ) (s : J → ℝ) :=
  ∑ j, ∑ i, residual (w j i) (model (v j i) (x i) (s j))

theorem certificate (u s : J → ℝ) (v w : J → I → ℝ) (c x : I → ℝ)
    (hs : ∀ j, 0 < s j) (hv : ∀ j i, 0 ≤ v j i) (hw : ∀ j i, 0 ≤ w j i)
    (mask : ∀ j i, v j i = 0 → w j i = 0)
    (mass : ∀ j, ∑ i, w j i = 1-u j) (cols : ∀ i, ∑ j, w j i = c i)
    (cal : ∀ j, ∑ i, model (v j i) (x i) (s j) = 1-u j) :
    objective u v w + penalty v w x s ≤ budget u s c x := by
  have b := sum_le_sum (s := (univ : Finset J))
    (fun j _ => row (v j) (w j) x (hs j) (hv j) (hw j) (mask j) (mass j) (cal j))
  have z : (∑ j, ∑ i, w j i*x i) = ∑ i, c i*x i := by
    rw [sum_comm]
    simp only [← sum_mul,cols]
  simp only [sum_add_distrib,z] at b
  unfold budget objective penalty
  linarith only [b]

/-- An existential witness may be removed. The positive-part convention is
preserved. This is conditional only on the stated finite inequality. -/
theorem eliminate (u s : J → ℝ) (v : J → I → ℝ) (c x : I → ℝ) (A : ℝ)
    (hs : ∀ j, 0 < s j) (hv : ∀ j i, 0 ≤ v j i)
    (cal : ∀ j, ∑ i, model (v j i) (x i) (s j) = 1-u j)
    (witness : ∃ w : J → I → ℝ, (∀ j i, 0 ≤ w j i) ∧
      (∀ j i, v j i = 0 → w j i = 0) ∧ (∀ j, ∑ i, w j i = 1-u j) ∧
      (∀ i, ∑ j, w j i = c i) ∧ A ≤ max 0 (objective u v w)) :
    A ≤ max 0 (budget u s c x) := by
  obtain ⟨w,hw,mask,mass,cols,upper⟩ := witness
  have b := certificate u s v w c x hs hv hw mask mass cols cal
  have k : 0 ≤ penalty v w x s := by
    unfold penalty residual
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  exact upper.trans (max_le_max le_rfl (by linarith only [b,k]))

end Bridge.Entropy
