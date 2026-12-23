import Observations.Moments
import GKLogMetric

/-!
# A finite barrier to fitting the oscillating normalized gap integral

This concerns the actual sequence of deterministic integrals. Its probabilistic
application still needs the spacing law and the persistence identification.

How well can a positive mixture fit a low, high, low triple? Apply the
square-integral calculation in [CurtoEtAl2006, p. 2, before (1.3)] to the
polynomial one minus the node. The first three moments then obey a midpoint
inequality. The nodes may be any real numbers.
Exponential sums sampled at equal steps have such a moment representation,
as in the real positive case of [BertiEtAl2007, (3.2)-(3.5)].

The fit uses zero absolute allowance. On positive inputs it shares the
reference convention of [Numpy2017, Notes], with the proposed mixture
as reference. In `error_floor` the two outside observations are at most
one half and the middle one is at least three quarters. The midpoint
constraint then forces at least twenty percent relative error.

For `phase_barrier` the three values are deterministic integrals from
GKLogMetric at successive powers of 65536, beginning with an odd exponent.
Counterexample 4 of [Schweinhart2020] concerns random samples and a different
measure. No spacing law or identification with a persistent homology statistic
is proved here. The bound need not be sharp for the actual integrals.

References
[CurtoEtAl2006] R. E. Curto, L. A. Fialkow and H. M. Moller, The Extremal Truncated Moment
Problem, preprint v1, 2006, arXiv:math/0610882v1.
[BertiEtAl2007] E. Berti, V. Cardoso, J. A. Gonzalez and U. Sperhake, Mining information from
binary black hole mergers: a comparison of estimation methods for complex exponentials in noise,
preprint v2, 2007, arXiv:gr-qc/0701086v2.
[Numpy2017] NumPy developers, numpy.isclose, NumPy 1.13 Manual, 2017.
[Schweinhart2020] B. Schweinhart, Fractal Dimension and the Persistent Homology of Random
Geometric Complexes, preprint v6, 2020, arXiv:1808.02196v6.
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

/-- A midpoint constraint on the proposed values and the stated three observation bounds force
relative tolerance at least one fifth. -/
theorem error_floor {a b c u v w r : ℝ} (hr : 0 ≤ r)
    (ha : a ≤ 1/2) (hb : 3/4 ≤ b) (hc : c ≤ 1/2)
    (hu : fits 0 r u a) (hv : fits 0 r v b) (hw : fits 0 r w c)
    (h : 2*v ≤ u+w) : 1/5 ≤ r := by
  by_contra! lt
  -- Below one fifth both error multipliers are positive, so the inequalities can be combined
  -- without reversing their direction.
  have aa : (1-r)*u ≤ 1/2 := by linarith [(abs_le.mp hu).1]
  have bb : 3/4 ≤ (1+r)*v := by linarith [(abs_le.mp hv).2]
  have cc : (1-r)*w ≤ 1/2 := by linarith [(abs_le.mp hw).1]
  have s : (1-r)*v ≤ 1/2 := by
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 1-r by linarith)]
  linarith [mul_le_mul_of_nonneg_left s (show 0 ≤ 1+r by linarith),
    mul_le_mul_of_nonneg_left bb (show 0 ≤ 1-r by linarith)]

/-- Every positive power of the integer scale base is large enough for both integral estimates. -/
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
  -- The exponents alternate odd, even and odd. Each is positive, including the first when k is
  -- zero.
  · exact expected_low (big _ (by omega)) k rfl
  · exact expected_high (big _ (by omega)) (k+1) (by congr 1)
  · exact expected_low (big _ (by omega)) (k+1) (by congr 1)

/-- Arbitrary offsets, log spacings and real exponents. -/
theorem power_barrier (s : Finset ι) (c p : ι → ℝ) (t d : ℝ)
    (k : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (fit : ∀ i : ℕ, i ≤ 2 → fits 0 r (Response.total s c p (t+i*d))
      (expected (B^(2*k+1+i)))) : 1/5 ≤ r := by
  -- Equal log steps convert exponential terms into powers of fixed positive nodes.
  simp_rw [grid] at fit
  exact phase_barrier s _ _ (fun _ _ => (Real.exp_pos _).le) k hr fit

end Observations.Phase
