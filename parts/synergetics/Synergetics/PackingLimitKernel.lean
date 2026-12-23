import Synergetics.PackingLimit

/-!
# Positive-type test functions for Euclidean sphere packing

A Hilbert-space Gram representation is a certificate of positive type.
The norm-square argument underlying the finite Fourier bound now uses
a continuous background integral as well as a finite sum of points.
The normalization is ∫ K = 1. The construction of a sharp test function
is a separate problem.

The linear programming bound goes back to [CohnElkies2003],
Theorem 3.1. The closer proof here is [CohnZhao2013], Theorem
3.3, which tests a signed combination of point masses and
volume on a larger ball.

Here `PackingKernel` includes a continuous feature map whose
inner products give the kernel on differences. Its integral
over the ball represents the background. The kernel has total
integral one, is positive at zero and is nonpositive from twice
the packing radius onward. For separated sites with that same
margin inside the ball, `sample_bound` estimates the count by
a squared norm. The bound is finite and uses a complete target
space for the integral.

References
[CohnZhao2013] Henry Cohn and Yufei Zhao.
Sphere packing bounds via spherical codes.
Preprint, version 2, 2013. arxiv:1212.5966

[CohnElkies2003] Henry Cohn and Noam Elkies.
New upper bounds on sphere packings I.
Author version 3, 2003. arxiv:math/0110009
-/
set_option autoImplicit false
noncomputable section
namespace Synergetics.Packing
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace

variable {n : ℕ} {r : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A normalized positive-type kernel, supplied with a Gram representation.
No lattice, density, or count estimate appears in the hypotheses. -/
structure PackingKernel (n : ℕ) (r : ℝ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  K : Space n → ℝ
  F : Space n → H
  continuous : Continuous F
  gram : ∀ x y, ⟪F x,F y⟫ = K (y-x)
  integrable : Integrable K
  unit_mass : (∫ x, K x) = 1
  positive : 0 < K 0
  outside : ∀ y, 2*r ≤ ‖y‖ → K y ≤ 0

namespace PackingKernel
variable (P : PackingKernel n r H)

/-- Integrate the kernel over a ball of the given radius about zero. -/
def partialMass (d : ℝ) := ∫ y in ball (0 : Space n) d, P.K y
/-- Integrate the absolute value of the kernel over all space. -/
def absoluteMass := ∫ y, ‖P.K y‖
/-- Integrate the feature map over the chosen ball. -/
def background (o : Space n) (T : ℝ) := ∫ y in ball o T, P.F y

/-- Exhausting space by larger balls recovers the normalized total integral. -/
theorem partialMass_tendsto : Tendsto P.partialMass atTop (𝓝 1) := by
  have hu : (⋃ d : ℝ, ball (0 : Space n) d) = univ :=
    eq_univ_of_forall (fun x => mem_iUnion.mpr ⟨dist x 0 + 1,mem_ball.mpr (by linarith)⟩)
  have e := tendsto_setIntegral_of_monotone (s := fun d : ℝ => ball (0 : Space n) d)
    (fun _ => measurableSet_ball) (fun _ _ h => ball_subset_ball h) P.integrable.integrableOn
  rw [hu,setIntegral_univ,P.unit_mass] at e
  exact e

/-- Translating both the ball and kernel leaves the partial integral unchanged. -/
private theorem partial_shift (x : Space n) (d : ℝ) :
    (∫ y in ball x d, P.K (y-x)) = P.partialMass d := by
  rw [partialMass,← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball]
  rw [← integral_sub_right_eq_self ((ball (0 : Space n) d).indicator P.K) x]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [indicator,mem_ball,dist_zero_right,dist_eq_norm,sub_zero]

/-- If the ball contains the full region of possible positivity, omitting a nonpositive tail leaves at
least unit mass. -/
private theorem translated_large {x o : Space n} {T : ℝ}
    (h : dist x o + 2*r ≤ T) :
    1 ≤ ∫ y in ball o T, P.K (y-x) := by
  have e := integral_add_compl (s := ball o T) measurableSet_ball
    (P.integrable.comp_sub_right x)
  rw [integral_sub_right_eq_self (μ := volume) P.K x,P.unit_mass] at e
  -- Points outside the sample ball are too far from the site to contribute positively.
  have ne : (∫ y in (ball o T)ᶜ, P.K (y-x)) ≤ 0 := by
    apply setIntegral_nonpos measurableSet_ball.compl
    intro y hy
    apply P.outside
    rw [← dist_eq_norm]
    have d : T ≤ dist y o := not_lt.mp (fun a => hy (mem_ball.mpr a))
    linarith [dist_triangle y x o]
  linarith only [e,ne]

/-- If a radius at least twice the packing radius fits, extra points can only reduce the translated
integral. -/
private theorem translated_small {x o : Space n} {T d : ℝ}
    (hd : 2*r ≤ d) (h : dist x o + d ≤ T) :
    (∫ y in ball o T, P.K (y-x)) ≤ P.partialMass d := by
  -- The smaller translated ball lies inside the sample and the difference contributes at most zero.
  have s : ball x d ⊆ ball o T := by
    intro y hy
    rw [mem_ball]
    linarith [mem_ball.mp hy,dist_triangle y x o]
  rw [← P.partial_shift x d,← sub_nonpos,← integral_diff measurableSet_ball
    (P.integrable.comp_sub_right x).integrableOn s]
  apply setIntegral_nonpos (measurableSet_ball.diff measurableSet_ball)
  intro y hy
  apply P.outside
  rw [← dist_eq_norm]
  exact hd.trans (not_lt.mp (fun a => hy.2 (mem_ball.mpr a)))

/-- The absolute mass bounds every translated ball integral from above. -/
private theorem translated_bound (x o : Space n) (T : ℝ) :
    (∫ y in ball o T, P.K (y-x)) ≤ P.absoluteMass := by
  have a := norm_integral_le_integral_norm (μ := volume.restrict (ball o T))
    (fun y => P.K (y-x))
  have b := setIntegral_le_integral (s := ball o T) (P.integrable.comp_sub_right x).norm
    (Eventually.of_forall (fun _ => norm_nonneg _))
  have c := integral_sub_right_eq_self (μ := volume) (fun y => ‖P.K y‖) x
  rw [Real.norm_eq_abs] at a
  exact (le_abs_self _).trans (a.trans (b.trans_eq c))

/-- Continuity on the compact closure gives integrability of the feature map on a ball. -/
private theorem F_integrable (o : Space n) (T : ℝ) :
    IntegrableOn P.F (ball o T) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall o T) P.continuous.continuousOn).mono_set
    ball_subset_closedBall

/-- A fixed inner product passes through the background integral in a complete space. -/
private theorem inner_integral [CompleteSpace H] (v : H) (o : Space n) (T : ℝ) :
    ⟪v,P.background o T⟫ = ∫ y in ball o T, ⟪v,P.F y⟫ :=
  ((innerSL ℝ v).integral_comp_comm (P.F_integrable o T)).symm

/-- Pairing a site with the background integrates its translated kernel. -/
theorem point_background [CompleteSpace H] (o x : Space n) (T : ℝ) :
    ⟪P.F x,P.background o T⟫ = ∫ y in ball o T, P.K (y-x) := by
  simp only [P.inner_integral,P.gram]

/-- On the inner ball one may truncate the kernel at radius d. On the
remaining shell the integral of the absolute value is sufficient. -/
theorem background_energy [CompleteSpace H] (o : Space n) (T : ℝ)
    {d : ℝ} (hd : 2*r ≤ d) (hd₀ : 0 ≤ d) :
    ⟪P.background o T,P.background o T⟫ ≤
      volume.real (ball o (T-d)) * P.partialMass d +
      (volume.real (ball o T) - volume.real (ball o (T-d))) * P.absoluteMass := by
  let B := ball o T
  let A := ball o (T-d)
  let g := fun x => ⟪P.background o T,P.F x⟫
  have mA : MeasurableSet A := measurableSet_ball
  have mB : MeasurableSet B := measurableSet_ball
  have s : A ⊆ B := ball_subset_ball (by linarith)
  have hf : IntegrableOn g B :=
    (innerSL ℝ (P.background o T)).integrable_comp (P.F_integrable o T)
  have e (x : Space n) : g x = ∫ y in ball o T, P.K (y-x) :=
    (real_inner_comm _ _).trans (P.point_background o x T)
  -- Use the partial mass estimate in the interior where a smaller ball fits.
  have low : (∫ x in A, g x) ≤ ∫ _x in A, P.partialMass d := by
    refine setIntegral_mono_on (hf.mono_set s)
      (integrableOn_const measure_ball_lt_top.ne) mA ?_
    intro x hx
    rw [e]
    exact P.translated_small hd (by linarith [mem_ball.mp hx])
  -- Near the boundary keep only the absolute mass bound.
  have high : (∫ x in B \ A, g x) ≤ ∫ _x in B \ A, P.absoluteMass := by
    refine setIntegral_mono_on (hf.mono_set diff_subset)
      (integrableOn_const ((measure_mono diff_subset).trans_lt measure_ball_lt_top).ne)
      (mB.diff mA) ?_
    intro x _
    rw [e]
    exact P.translated_bound x o T
  rw [setIntegral_const,smul_eq_mul] at low
  rw [integral_diff mA hf s,setIntegral_const,smul_eq_mul,
    measureReal_diff s mA measure_ball_lt_top.ne] at high
  -- Combine the two integrals to bound the squared norm.
  rw [P.inner_integral]
  change (∫ x in B, g x) ≤ volume.real A * P.partialMass d +
    (volume.real B - volume.real A) * P.absoluteMass
  linarith only [low,high]


variable {ι : Type*} (x : ι → Space n)
  (sep : ∀ i j, i ≠ j → 2*r ≤ dist (x i) (x j))
include sep

/-- For separated sites every off-diagonal kernel value is nonpositive, leaving only the diagonal as an
upper bound. -/
theorem discrete_energy (S : Finset ι) :
    ⟪∑ i ∈ S, P.F (x i),∑ i ∈ S, P.F (x i)⟫ ≤ S.card * P.K 0 := by
  classical
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, P.K (x j-x i) := by
      rw [sum_inner]
      simp only [inner_sum,P.gram]
    -- Preserve the diagonal and discard nonpositive contributions from all other sites.
    _ ≤ ∑ _i ∈ S, P.K 0 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.add_sum_erase _ _ hi,sub_self]
      apply add_le_of_nonpos_right
      apply Finset.sum_nonpos
      intro j hj
      apply P.outside
      rw [← dist_eq_norm]
      exact sep j i (Finset.mem_erase.mp hj).1
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

/-- From the discrete sum in the Gram space subtract the continuous background
multiplied by the kernel value at zero. The squared norm of the difference is
nonnegative, giving a bound on the sample size. -/
theorem sample_bound [CompleteSpace H] (S : Finset ι) (o : Space n) {T : ℝ}
    (hS : ∀ i ∈ S, dist (x i) o + 2*r ≤ T) :
    (S.card : ℝ) ≤ P.K 0 * ⟪P.background o T,P.background o T⟫ := by
  let u := ∑ i ∈ S, P.F (x i)
  let v := P.background o T
  have a : ⟪u,u⟫ ≤ S.card * P.K 0 := P.discrete_energy x sep S
  -- The margin gives at least one unit of pairing per sampled site.
  have b : (S.card : ℝ) ≤ ⟪u,v⟫ := by
    unfold u v
    rw [sum_inner]
    calc
      _ = ∑ _i ∈ S, (1:ℝ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [P.point_background]
        exact P.translated_large (hS i hi)
  -- Subtract the background scaled by the kernel value at zero and expand the squared norm.
  have c := real_inner_self_nonneg (x := u - P.K 0 • v)
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm u v] at c
  apply le_of_mul_le_mul_left _ P.positive
  change P.K 0 * (S.card:ℝ) ≤ P.K 0 * (P.K 0 * ⟪v,v⟫)
  linarith only [a,c,mul_le_mul_of_nonneg_left b P.positive.le]

end PackingKernel
end Synergetics.Packing
end
