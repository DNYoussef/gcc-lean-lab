import Synergetics.PackingLimitUpper
import Mathlib.MeasureTheory.Function.L2Space

/-!
# A Fourier cosine criterion for the packing bound

For an integrable nonnegative spectral density w, the cosine transform
has a continuous Gram representation in real L². The two coordinates
are the sine and cosine modes, weighted by √w. This is the integral
version of the sum-of-squares calculation for finite Fourier modes.

Start with a pointwise nonnegative integrable weight. The pair
of sine and cosine modes, scaled by its square root, defines a
vector in a real space of square-integrable functions. Then
`gram` gives the cosine transform of the displacement exactly.
Compare [RahimiRecht2007], equation (2) and the real features
below it. The construction here integrates all frequencies.

For positive dimension, ball radius and spectral mass,
`density_bound` also requires the transform to be integrable,
of integral one and nonpositive at distances from twice the
radius onwards. Compare [CohnZhao2013], Theorem 3.3.
`spectral_bound` assumes unit mass for the weight as well.
[Viazovska2017], Theorem 1, gives the unconditional result for
dimension eight.

References
[RahimiRecht2007] Ali Rahimi and Benjamin Recht.
Random Features for Large-Scale Kernel Machines.
Advances in Neural Information Processing Systems 20, 2007.

[CohnZhao2013] Henry Cohn and Yufei Zhao.
Sphere packing bounds via spherical codes.
Preprint, version 2, 2013. arxiv:1212.5966

[Viazovska2017] Maryna S. Viazovska.
The sphere packing problem in dimension 8.
Annals of Mathematics 185, 991-1015, 2017. doi:10.4007/annals.2017.185.3.7
-/
set_option autoImplicit false
noncomputable section
namespace Synergetics.Packing
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace

variable {n : ℕ} {r : ℝ} {ι : Type*}

/-- The real part of the Fourier transform in the 2π convention. -/
def cosineTransform (w : Space n → ℝ) (x : Space n) : ℝ :=
  ∫ t, w t * Real.cos (2*Real.pi * ⟪t,x⟫)

/-- At zero displacement the cosine transform equals the integral of the weight. -/
theorem cosineTransform_zero (w : Space n → ℝ) :
    cosineTransform w 0 = ∫ t, w t := by simp [cosineTransform]

namespace Spectral
variable {w : Space n → ℝ}

/-- Domination by the absolute weight gives continuity in the displacement. -/
theorem continuous_transform (hw : Integrable w) : Continuous (cosineTransform w) := by
  -- Each phase is continuous and the absolute integrand is bounded by the absolute weight.
  apply continuous_of_dominated (F := fun x t => w t * Real.cos (2*Real.pi * ⟪t,x⟫))
    (bound := fun t => ‖w t‖) _ _ hw.norm
  · exact Eventually.of_forall fun t => continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_const.inner continuous_id)))
  · intro x
    exact hw.aestronglyMeasurable.mul
      (Real.continuous_cos.comp (continuous_const.mul
        (continuous_id.inner continuous_const))).aestronglyMeasurable
  · intro x
    apply Eventually.of_forall
    intro t
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- A point on the unit circle at the specified phase. -/
private def circle (u : ℝ) : Space 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos u,Real.sin u]

/-- The sine and cosine components vary continuously with phase. -/
private theorem continuous_circle : Continuous circle := by
  have a : Continuous (fun u : ℝ => ![Real.cos u,Real.sin u]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp a

/-- The inner product of two unit modes equals the cosine of the phase difference. -/
private theorem circle_pair (u v : ℝ) :
    ⟪circle u,circle v⟫ = Real.cos (v-u) := by
  rw [PiLp.inner_apply,Fin.sum_univ_two,Real.cos_sub]
  rfl

/-- At each frequency scale the unit mode by the square root of its weight. -/
private def modes (w : Space n → ℝ) (x t : Space n) :=
  Real.sqrt (w t) • circle (2*Real.pi * ⟪t,x⟫)

/-- The product of the square roots recovers the weight in the two-mode identity. -/
private theorem modes_pair (hw₀ : ∀ t, 0 ≤ w t) (x y t : Space n) :
    ⟪modes w x t,modes w y t⟫ = w t * Real.cos (2*Real.pi * ⟪t,y-x⟫) := by
  rw [modes,modes,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    ← pow_two,Real.sq_sqrt (hw₀ _),circle_pair,inner_sub_right,mul_sub]

/-- The squared norm of a mode integrates to the finite mass of the weight. -/
private theorem modes_mem (hw : Integrable w) (hw₀ : ∀ t, 0 ≤ w t) (x : Space n) :
    MemLp (modes w x) 2 volume := by
  -- Establish measurability before evaluating the squared norm.
  have h : AEStronglyMeasurable (modes w x) volume :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hw.aestronglyMeasurable).smul
      (continuous_circle.comp (continuous_const.mul
        (continuous_id.inner continuous_const))).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm h]
  simpa only [← real_inner_self_eq_norm_sq,modes_pair hw₀,sub_self,inner_zero_right,mul_zero,
    Real.cos_zero,mul_one] using hw

/-- The real Hilbert space of square-integrable pairs on frequency space. -/
abbrev Gram (n : ℕ) := Lp (Space 2) 2 (volume : Measure (Space n))

/-- Pass from pointwise modes to their class modulo almost everywhere equality. -/
def feature (hw : Integrable w) (hw₀ : ∀ t, 0 ≤ w t) (x : Space n) : Gram n :=
  (modes_mem hw hw₀ x).toLp _

/-- The inner product of feature vectors gives the cosine transform of the second point minus the first.
-/
theorem gram (hw : Integrable w) (hw₀ : ∀ t, 0 ≤ w t) (x y : Space n) :
    ⟪feature hw hw₀ x,feature hw hw₀ y⟫ = cosineTransform w (y-x) := by
  -- Replace the two function classes by their pointwise representatives almost everywhere.
  rw [L2.inner_def,cosineTransform]
  apply integral_congr_ae
  filter_upwards [(modes_mem hw hw₀ x).coeFn_toLp,(modes_mem hw hw₀ y).coeFn_toLp] with t hx hy
  unfold feature
  rw [hx,hy,modes_pair hw₀]

/-- The Gram identity turns continuity at zero displacement into norm continuity of the feature map. -/
theorem feature_continuous (hw : Integrable w) (hw₀ : ∀ t, 0 ≤ w t) :
    Continuous (feature hw hw₀) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  -- Express the squared distance through the two diagonal terms and the cross term.
  have e (y : Space n) : dist (feature hw hw₀ y) (feature hw hw₀ x) =
      Real.sqrt (cosineTransform w 0 - 2*cosineTransform w (x-y) + cosineTransform w 0) := by
    rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg _),norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,gram,gram,gram,sub_self,sub_self]
  simp only [e]
  -- Continuity of the transform makes this distance tend to zero.
  have c : Continuous (fun y => Real.sqrt
      (cosineTransform w 0 - 2*cosineTransform w (x-y) + cosineTransform w 0)) :=
    Real.continuous_sqrt.comp ((continuous_const.sub (continuous_const.mul
      ((continuous_transform hw).comp (continuous_const.sub continuous_id)))).add continuous_const)
  have a := c.tendsto x
  rw [sub_self,show cosineTransform w 0 - 2*cosineTransform w 0 + cosineTransform w 0 = 0
    by ring,Real.sqrt_zero] at a
  exact a


/-- Package the feature representation with the supplied normalization and sign hypotheses. -/
def kernel (hw : Integrable w) (hw₀ : ∀ t, 0 ≤ w t) (hw_pos : 0 < ∫ t, w t)
    (hk : Integrable (cosineTransform w)) (hk₀ : (∫ x, cosineTransform w x) = 1)
    (sign : ∀ x, 2*r ≤ ‖x‖ → cosineTransform w x ≤ 0) : PackingKernel n r (Gram n) where
  K := cosineTransform w
  F := feature hw hw₀
  continuous := feature_continuous hw hw₀
  gram := gram hw hw₀
  integrable := hk
  unit_mass := hk₀
  positive := by rw [cosineTransform_zero]; exact hw_pos
  outside := sign

/-- A normalized Cohn–Elkies bound for Euclidean sphere packings, from
a nonnegative integrable cosine spectrum. No periodicity is required. -/
theorem density_bound [NeZero n] (hw : Integrable w) (hw₀ : ∀ t, 0 ≤ w t)
    (hw_pos : 0 < ∫ t, w t) (hk : Integrable (cosineTransform w))
    (hk₀ : (∫ x, cosineTransform w x) = 1)
    (sign : ∀ x, 2*r ≤ ‖x‖ → cosineTransform w x ≤ 0)
    (x : ι → Space n) (hr : 0 < r) (sep : ∀ i j, i ≠ j → 2*r ≤ dist (x i) (x j))
    (o : ℝ → Space n) :
    limsup (fun R => coveredFraction x r (o R) R) atTop ≤
      (∫ t, w t) * volume.real (ball (0 : Space n) r) := by
  rw [← cosineTransform_zero]
  exact (kernel hw hw₀ hw_pos hk hk₀ sign).density_limsup x hr sep o

end Spectral

namespace E8

/-- The analytic obligation here is a function w satisfying the listed
integrability, normalization and sign conditions. The geometric passage
to the sharp upper bound is independent of how w is constructed. -/
theorem spectral_bound {w : Space 8 → ℝ} (hw : Integrable w) (hw₀ : ∀ t, 0 ≤ w t)
    (hw₁ : (∫ t, w t) = 1) (hk : Integrable (cosineTransform w))
    (hk₁ : (∫ x, cosineTransform w x) = 1)
    (sign : ∀ x, Real.sqrt 2 ≤ ‖x‖ → cosineTransform w x ≤ 0)
    (x : ι → Space 8) (sep : ∀ i j, i ≠ j → Real.sqrt 2 ≤ dist (x i) (x j))
    (o : ℝ → Space 8) :
    limsup (fun R => coveredFraction x radius (o R) R) atTop ≤ Real.pi^4 / 384 := by
  -- Match the separation threshold to the diameter of the chosen balls.
  have e : 2*radius = Real.sqrt 2 := by unfold radius; ring
  have h := Spectral.density_bound (r := radius) hw hw₀ (by rw [hw₁]; norm_num) hk hk₁
    (by rw [e]; exact sign) x radius_pos (by rw [e]; exact sep) o
  rw [hw₁,one_mul,ball_volume] at h
  exact h

end E8
end Synergetics.Packing
end
