import Observations.Moments
import GKLogMetric

/-!
# A finite barrier to fitting the oscillating normalized gap integral

This concerns the actual sequence of deterministic integrals. Its probabilistic
application still needs the spacing law and the persistence identification.
-/
noncomputable section
namespace Observations.Phase
open CrossMath GK.LogMetric Observations.Noise Observations.Moments
variable {ι : Type*}

/-- The simplest moment inequality is enough to reject a large central peak. -/
theorem midpoint (s : Finset ι) (w z : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    2*seq s w z 1 ≤ seq s w z 0 + seq s w z 2 := by
  have h := necessary s w z hw 1 (-1) 0
  unfold form at h
  linarith

theorem error_floor {a b c u v w r : ℝ} (hr : 0 ≤ r)
    (ha : a ≤ 1/2) (hb : 3/4 ≤ b) (hc : c ≤ 1/2)
    (hu : fits 0 r u a) (hv : fits 0 r v b) (hw : fits 0 r w c)
    (h : 2*v ≤ u+w) : 1/5 ≤ r := by
  by_contra! lt
  have aa : (1-r)*u ≤ 1/2 := by linarith [(abs_le.mp hu).1]
  have bb : 3/4 ≤ (1+r)*v := by linarith [(abs_le.mp hv).2]
  have cc : (1-r)*w ≤ 1/2 := by linarith [(abs_le.mp hw).1]
  have s : (1-r)*v ≤ 1/2 := by
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 1-r by linarith)]
  linarith [mul_le_mul_of_nonneg_left s (show 0 ≤ 1+r by linarith),
    mul_le_mul_of_nonneg_left bb (show 0 ≤ 1-r by linarith)]

private theorem big (j : ℕ) (hj : 1 ≤ j) : 100 ≤ B^j := by
  have h : 1 ≤ B := le_trans (by decide : 1 ≤ 100) B_large
  exact B_large.trans (by simpa using (pow_le_pow_right₀ h hj))

/-- Three successive geometric scales, starting at any odd power, force an
error of at least 20 percent for every nonnegative finite mixture. -/
theorem phase_barrier (s : Finset ι) (w z : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (k : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (fit : ∀ i ≤ 2, fits 0 r (seq s w z i) (expected (B^(2*k+1+i)))) :
    1/5 ≤ r := by
  apply error_floor hr _ _ _ (fit 0 (by decide)) (fit 1 (by decide))
    (fit 2 (by decide)) (midpoint s w z hw)
  · exact expected_low (big _ (by omega)) k rfl
  · exact expected_high (big _ (by omega)) (k+1) (by congr 1)
  · exact expected_low (big _ (by omega)) (k+1) (by congr 1)

/-- Arbitrary offsets, log spacings and real exponents. -/
theorem power_barrier (s : Finset ι) (c p : ι → ℝ) (t d : ℝ)
    (k : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (fit : ∀ i : ℕ, i ≤ 2 → fits 0 r (Response.total s c p (t+i*d))
      (expected (B^(2*k+1+i)))) : 1/5 ≤ r := by
  simp_rw [grid] at fit
  exact phase_barrier s _ _ (fun _ _ => (Real.exp_pos _).le) k hr fit

end Observations.Phase
