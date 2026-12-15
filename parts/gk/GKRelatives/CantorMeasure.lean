import GKRelatives.Cantor
import GKRelatives.CantorDimension

/-!
# The Cantor staircase is the cumulative critical Hausdorff measure

The measure here is Mathlib's Hausdorff measure restricted to the ternary
Cantor set. The scale exponent and the total mass are proved. A contraction
argument identifies every left cumulative mass with the staircase.
-/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
open MeasureTheory MeasureTheory.Measure Filter Set
namespace GK.Fractal

theorem cantor_dimension : dimH cantorSet = ENNReal.ofReal (Real.log 2 / Real.log 3) :=
  triadicDim_log stair stair_surjective stair_modulus

theorem cantor_critical_mass : μH[triadicExponent] cantorSet = 1 :=
  triadicMeasure_one stair stair_surjective stair_mono split_cantor stair_L stair_R

theorem sharp_holder : HolderOnWith 1 triadicExponent stair cantorSet :=
  triadicSharpHolder stair stair_surjective stair_mono split_cantor stair_L stair_R

theorem cantor_null : volume cantorSet = 0 := by
  have hd : dimH cantorSet < ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [triadicDim stair stair_surjective stair_modulus, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      triadicExponent_coe, NNReal.coe_one, div_lt_one (Real.log_pos (by norm_num : (1:ℝ) < 3))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  simpa using hausdorffMeasure_of_dimH_lt hd

/-- Ordinary differentiation sees a zero derivative almost everywhere. -/
theorem flat_ae : ∀ᵐ x : ℝ, HasDerivAt stair 0 x := by
  have h : ∀ᵐ x : ℝ, x ∉ cantorSet := by
    rw [ae_iff]
    simpa using cantor_null
  filter_upwards [h] with x hx
  exact (hasDerivAt_const x (stair x)).congr_of_eventuallyEq (plateau hx).2

abbrev critical : Measure ℝ := (μH[triadicExponent] : Measure ℝ)
def cantorMeasure := critical.restrict cantorSet

instance : IsProbabilityMeasure cantorMeasure :=
  ⟨by rw [cantorMeasure, Measure.restrict_apply_univ]; exact cantor_critical_mass⟩

private def cut (x : ℝ) := cantorSet ∩ Iic x
private def mass (x : ℝ) := (critical (cut x)).toReal

private theorem cut_compact (x : ℝ) : IsCompact (cut x) :=
  isCompact_cantorSet.inter_right isClosed_Iic

private theorem cut_finite (x : ℝ) : critical (cut x) ≠ ∞ :=
  ((measure_mono (show cut x ⊆ cantorSet from inter_subset_left)).trans_lt triadicMeasure_lt_top).ne

private theorem scale_mass (c : ℝ) (s : Set ℝ) :
    (critical ((fun t => (t+2*c)/3) '' s)).toReal = (critical s).toReal / 2 := by
  have he : (fun t : ℝ => (t+2*c)/3) = AffineMap.homothety c ((1:ℝ)/3) := by
    funext t
    rw [AffineMap.homothety_apply]
    change _ = (1:ℝ)/3 * (t-c) + c
    ring
  rw [he, critical, hausdorffMeasure_homothety_image triadicExponent.coe_nonneg _
    (by norm_num : (1:ℝ)/3 ≠ 0), ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_rpow, coe_nnnorm, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/3)]
  have ht : ((1:ℝ)/3)^(triadicExponent:ℝ) = 1/2 := by simpa only [pow_one] using triadicCost 1
  rw [ht]
  ring

private theorem mass_refinement (x : ℝ) : mass x = (mass (3*x) + mass (3*x-2))/2 := by
  let L := fun t : ℝ => (t + 2*0)/3
  let R := fun t : ℝ => (t + 2*1)/3
  have he : cut x = (L '' cut (3*x)) ∪ (R '' cut (3*x-2)) := by
    ext z
    constructor
    · rintro ⟨hz,hz'⟩
      change z ≤ x at hz'
      rcases split_cantor hz with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
      · exact Or.inl ⟨t,⟨ht,show t ≤ 3*x by linarith⟩,by dsimp [L]; ring⟩
      · exact Or.inr ⟨t,⟨ht,show t ≤ 3*x-2 by linarith⟩,by dsimp [R]; ring⟩
    · rintro (⟨t,⟨ht,ht'⟩,rfl⟩|⟨t,⟨ht,ht'⟩,rfl⟩)
      · have hm : L t = t/3 := by dsimp [L]; ring
        rw [hm]
        exact ⟨left_mem ht,show t/3 ≤ x by linarith [show t ≤ 3*x from ht']⟩
      · have hm : R t = (2+t)/3 := by dsimp [R]; ring
        rw [hm]
        exact ⟨right_mem ht,show (2+t)/3 ≤ x by linarith [show t ≤ 3*x-2 from ht']⟩
  have hd : Disjoint (L '' cut (3*x)) (R '' cut (3*x-2)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,heq⟩
    dsimp [L,R] at heq
    linarith [(cantorSet_subset_unitInterval hu.1).2, (cantorSet_subset_unitInterval hv.1).1]
  have hr : IsCompact (R '' cut (3*x-2)) := (cut_compact _).image (by unfold R; fun_prop)
  have hf := cut_finite x
  rw [he, measure_union hd hr.measurableSet] at hf
  rw [ENNReal.add_ne_top] at hf
  unfold mass
  rw [he, measure_union hd hr.measurableSet, ENNReal.toReal_add hf.1 hf.2,
    scale_mass 0, scale_mass 1, add_div]

private theorem mass_left {x : ℝ} (h : x < 0) : mass x = 0 := by
  have he : cut x = ∅ := by
    ext t
    exact ⟨fun hy => ((not_le.mpr h) ((cantorSet_subset_unitInterval hy.1).1.trans hy.2)).elim,
       fun hy => False.elim hy⟩
  simp [mass,he]

private theorem mass_right {x : ℝ} (h : 1 ≤ x) : mass x = 1 := by
  have he : cut x = cantorSet := inter_eq_self_of_subset_left
    (fun _ hy => (cantorSet_subset_unitInterval hy).2.trans h)
  rw [mass, he, cantor_critical_mass, ENNReal.toReal_one]

private theorem mass_error (n : ℕ) (x : ℝ) : |mass x - stair x| ≤ (1/2:ℝ)^n := by
  induction n generalizing x with
  | zero =>
    have hl : 0 ≤ mass x := ENNReal.toReal_nonneg
    have hu : mass x ≤ 1 := by
      have H := ENNReal.toReal_mono triadicMeasure_lt_top.ne
        (measure_mono (show cut x ⊆ cantorSet from inter_subset_left))
      rwa [cantor_critical_mass, ENNReal.toReal_one] at H
    rw [pow_zero,abs_le]
    constructor <;> linarith [(stair_range x).1,(stair_range x).2]
  | succ n ih =>
    rw [mass_refinement, refinement, pow_succ]
    rcases le_total x (1/2) with h|h
    · have h0 : 3*x-2 < 0 := by linarith
      rw [mass_left h0,stair_le_zero h0.le,add_zero,add_zero,← sub_div,abs_div,
        abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [ih (3*x)]
    · have h1 : 1 ≤ 3*x := by linarith
      rw [mass_right h1,stair_ge_one h1,← sub_div,add_sub_add_left_eq_sub,abs_div,
        abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [ih (3*x-2)]

theorem cumulative (x : ℝ) : cantorMeasure (Iic x) = ENNReal.ofReal (stair x) := by
  have he : mass x = stair x := by
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    exact le_antisymm (ge_of_tendsto
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
      (Eventually.of_forall (fun n => mass_error n x))) (abs_nonneg _)
  rw [cantorMeasure, Measure.restrict_apply measurableSet_Iic, inter_comm, ← he,
    mass, ENNReal.ofReal_toReal (cut_finite _)]
  rfl

end GK.Fractal
