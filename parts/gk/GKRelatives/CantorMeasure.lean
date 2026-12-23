import GKRelatives.Cantor
import GKRelatives.CantorDimension

/-!
# The Cantor staircase is the cumulative critical Hausdorff measure

The measure here is Mathlib's Hausdorff measure restricted to the ternary
Cantor set. The scale exponent and the total mass are proved. A contraction
argument identifies every left cumulative mass with the staircase.

Write C for the middle-thirds Cantor set. Its critical dimension d is log 2 / log 3.
A set can have length zero and still have positive d-dimensional measure. Here the
two smaller copies of C each have half its critical measure, since (1/3)^d = 1/2.
This gives a probability measure whose distribution function is `stair`. Although
the function rises from zero to one, its ordinary derivative vanishes almost
everywhere with respect to length. CantorCalculus uses the measure as a clock.

Why do the two constructions agree? Compare the mass up to x with the value of
the independently constructed staircase at x. Both functions take values in [0,1]
and obey the same averaging rule at 3x and 3x - 2. At least one argument is below zero
or above one, so its contribution is already known.
Thus each refinement halves a uniform error bound. Starting at one
and repeating n times gives the bound 2^(-n) for every x.

Proposition 3.10 of [Rossini2023] states the dimension and exact critical measure.
Here we supply the staircase hypotheses of CantorDimension. The notes [CMU2014]
define the Cantor function on [0,1] by dividing the mass of C in [0,x] by that
of C. The denominator here is one. We prove that this description agrees on
[0,1] with the staircase constructed by iteration, and use left half-lines to
state the result on all of the real line.

References
* [Rossini2023] T. Rossini, "An Introduction to Hausdorff and Box Counting Dimension",
  University of Chicago REU (2023), Proposition 3.10.
* [CMU2014] Carnegie Mellon University, "21-720 Measure and Integration, Fall 2014",
  notes typeset by Adam Gutter, PDF p. 18.
-/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
open MeasureTheory MeasureTheory.Measure Filter Set
namespace GK.Fractal

/-- The staircase maps C onto the unit interval with the discrete modulus
required by the dimension formula. This identifies the Hausdorff dimension of C. -/
theorem cantor_dimension : dimH cantorSet = ENNReal.ofReal (Real.log 2 / Real.log 3) :=
  triadicDim_log stair stair_surjective stair_modulus

/-- Splitting and the two scaling laws give the monotone staircase Holder constant one.
Its image of C is [0,1], so critical mass is at least one. The covering upper bound gives equality. -/
theorem cantor_critical_mass : μH[triadicExponent] cantorSet = 1 :=
  triadicMeasure_one stair stair_surjective stair_mono split_cantor stair_L stair_R

/-- On C the difference of staircase values is bounded by the distance
raised to the critical exponent, with constant one. -/
theorem sharp_holder : HolderOnWith 1 triadicExponent stair cantorSet :=
  triadicSharpHolder stair stair_surjective stair_mono split_cantor stair_L stair_R

/-- The Cantor set has zero length because its Hausdorff dimension is below one. -/
theorem cantor_null : volume cantorSet = 0 := by
  -- Since log 3 is positive, the dimension comparison reduces to log 2 < log 3.
  have hd : dimH cantorSet < ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [triadicDim stair stair_surjective stair_modulus, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      triadicExponent_coe, NNReal.coe_one, div_lt_one (Real.log_pos (by norm_num : (1:ℝ) < 3))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  -- Above the dimension the Hausdorff measure vanishes. At exponent one this is length.
  simpa using hausdorffMeasure_of_dimH_lt hd

/-- Ordinary differentiation sees a zero derivative almost everywhere. -/
theorem flat_ae : ∀ᵐ x : ℝ, HasDerivAt stair 0 x := by
  -- Almost every point for Lebesgue measure lies off C.
  have h : ∀ᵐ x : ℝ, x ∉ cantorSet := by
    rw [ae_iff]
    simpa using cantor_null
  -- There the staircase agrees with a constant throughout a neighborhood of the point.
  filter_upwards [h] with x hx
  exact (hasDerivAt_const x (stair x)).congr_of_eventuallyEq (plateau hx).2

/-- Hausdorff measure at the Cantor exponent, still on the whole real line. -/
abbrev critical : Measure ℝ := (μH[triadicExponent] : Measure ℝ)
/-- Restrict the critical measure to C so only Cantor points carry mass. -/
def cantorMeasure := critical.restrict cantorSet

-- The total restricted mass is the critical measure of C, already computed as one.
instance : IsProbabilityMeasure cantorMeasure :=
  ⟨by rw [cantorMeasure, Measure.restrict_apply_univ]; exact cantor_critical_mass⟩

/-- The part of C at or to the left of x. -/
private def cut (x : ℝ) := cantorSet ∩ Iic x
/-- The real value of the cumulative mass. Finiteness below justifies the conversion. -/
private def mass (x : ℝ) := (critical (cut x)).toReal

/-- Intersecting compact C with a closed half-line leaves a compact set.
This gives measurability of its continuous images in the splitting argument. -/
private theorem cut_compact (x : ℝ) : IsCompact (cut x) :=
  isCompact_cantorSet.inter_right isClosed_Iic

/-- Each cut lies in C, so its measure is bounded by the finite total on C. -/
private theorem cut_finite (x : ℝ) : critical (cut x) ≠ ∞ :=
  ((measure_mono (show cut x ⊆ cantorSet from inter_subset_left)).trans_lt triadicMeasure_lt_top).ne

/-- Scaling by one third about c halves the real-valued critical measure.
The identity uses `toReal` on both sides, so an infinite measure is represented
by zero. We will apply it to finite cuts. -/
private theorem scale_mass (c : ℝ) (s : Set ℝ) :
    (critical ((fun t => (t+2*c)/3) '' s)).toReal = (critical s).toReal / 2 := by
  -- The affine formula is the dilation with centre c and ratio 1/3.
  have he : (fun t : ℝ => (t+2*c)/3) = AffineMap.homothety c ((1:ℝ)/3) := by
    funext t
    rw [AffineMap.homothety_apply]
    change _ = (1:ℝ)/3 * (t-c) + c
    ring
  -- Hausdorff measure in dimension d scales by the d-th power of the length ratio.
  rw [he, critical, hausdorffMeasure_homothety_image triadicExponent.coe_nonneg _
    (by norm_num : (1:ℝ)/3 ≠ 0), ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_rpow, coe_nnnorm, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/3)]
  -- At the critical exponent, raising the length ratio 1/3 to that exponent gives 1/2.
  have ht : ((1:ℝ)/3)^(triadicExponent:ℝ) = 1/2 := by simpa only [pow_one] using triadicCost 1
  rw [ht]
  ring

/-- The mass satisfies the staircase recursion. Each branch contributes half
the mass up to its own inverse image of the threshold. -/
private theorem mass_refinement (x : ℝ) : mass x = (mass (3*x) + mass (3*x-2))/2 := by
  -- Use centres zero and one for the two embeddings into the outer thirds.
  let L := fun t : ℝ => (t + 2*0)/3
  let R := fun t : ℝ => (t + 2*1)/3
  -- Pull the upper bound x through each embedding. For the left copy the original
  -- point is at most 3x. For the right copy it is at most 3x - 2.
  have he : cut x = (L '' cut (3*x)) ∪ (R '' cut (3*x-2)) := by
    ext z
    constructor
    · rintro ⟨hz,hz'⟩
      change z ≤ x at hz'
      rcases split_cantor hz with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
      · exact Or.inl ⟨t,⟨ht,show t ≤ 3*x by linarith⟩,by dsimp [L]; ring⟩
      · exact Or.inr ⟨t,⟨ht,show t ≤ 3*x-2 by linarith⟩,by dsimp [R]; ring⟩
    -- Conversely, either of these bounds places the corresponding image in the cut.
    · rintro (⟨t,⟨ht,ht'⟩,rfl⟩|⟨t,⟨ht,ht'⟩,rfl⟩)
      · have hm : L t = t/3 := by dsimp [L]; ring
        rw [hm]
        exact ⟨left_mem ht,show t/3 ≤ x by linarith [show t ≤ 3*x from ht']⟩
      · have hm : R t = (2+t)/3 := by dsimp [R]; ring
        rw [hm]
        exact ⟨right_mem ht,show (2+t)/3 ≤ x by linarith [show t ≤ 3*x-2 from ht']⟩
  -- The left image ends at or before 1/3 and the right starts at or after 2/3.
  have hd : Disjoint (L '' cut (3*x)) (R '' cut (3*x-2)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,heq⟩
    dsimp [L,R] at heq
    linarith [(cantorSet_subset_unitInterval hu.1).2, (cantorSet_subset_unitInterval hv.1).1]
  -- One measurable summand suffices for additivity over this disjoint union.
  -- Finiteness of the cut then implies finiteness of both summands.
  have hr : IsCompact (R '' cut (3*x-2)) := (cut_compact _).image (by unfold R; fun_prop)
  have hf := cut_finite x
  rw [he, measure_union hd hr.measurableSet] at hf
  rw [ENNReal.add_ne_top] at hf
  -- Convert the sum to real numbers before applying the two half-mass identities.
  unfold mass
  rw [he, measure_union hd hr.measurableSet, ENNReal.toReal_add hf.1 hf.2,
    scale_mass 0, scale_mass 1, add_div]

/-- A threshold below zero excludes every Cantor point, so the cut has zero mass. -/
private theorem mass_left {x : ℝ} (h : x < 0) : mass x = 0 := by
  -- Membership would force a nonnegative point to be below zero.
  have he : cut x = ∅ := by
    ext t
    exact ⟨fun hy => ((not_le.mpr h) ((cantorSet_subset_unitInterval hy.1).1.trans hy.2)).elim,
       fun hy => False.elim hy⟩
  simp [mass,he]

/-- From one onwards the cut contains all of C, so its mass is one. -/
private theorem mass_right {x : ℝ} (h : 1 ≤ x) : mass x = 1 := by
  have he : cut x = cantorSet := inter_eq_self_of_subset_left
    (fun _ hy => (cantorSet_subset_unitInterval hy).2.trans h)
  rw [mass, he, cantor_critical_mass, ENNReal.toReal_one]

/-- The discrepancy at every real x is at most 2^(-n) for each natural n.
Keeping the bound uniform in x lets the induction use either rescaled argument. -/
private theorem mass_error (n : ℕ) (x : ℝ) : |mass x - stair x| ≤ (1/2:ℝ)^n := by
  induction n generalizing x with
  | zero =>
    -- Both functions take values in [0,1]. For mass use monotonicity and the finite
    -- critical measure of C to pass the upper bound through the real conversion.
    have hl : 0 ≤ mass x := ENNReal.toReal_nonneg
    have hu : mass x ≤ 1 := by
      have H := ENNReal.toReal_mono triadicMeasure_lt_top.ne
        (measure_mono (show cut x ⊆ cantorSet from inter_subset_left))
      rwa [cantor_critical_mass, ENNReal.toReal_one] at H
    rw [pow_zero,abs_le]
    constructor <;> linarith [(stair_range x).1,(stair_range x).2]
  | succ n ih =>
    -- At x <= 1/2 the right argument is negative. Otherwise the left argument
    -- is at least one. The corresponding terms cancel in the average.
    rw [mass_refinement, refinement, pow_succ]
    rcases le_total x (1/2) with h|h
    · have h0 : 3*x-2 < 0 := by linarith
      rw [mass_left h0,stair_le_zero h0.le,add_zero,add_zero,← sub_div,abs_div,
        abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [ih (3*x)]
    -- The left argument is now in the region where both functions are one.
    · have h1 : 1 ≤ 3*x := by linarith
      rw [mass_right h1,stair_ge_one h1,← sub_div,add_sub_add_left_eq_sub,abs_div,
        abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [ih (3*x-2)]

/-- The probability of the closed left half-line ending at x is the staircase
value there, expressed as an extended nonnegative real number. -/
theorem cumulative (x : ℝ) : cantorMeasure (Iic x) = ENNReal.ofReal (stair x) := by
  -- A fixed nonnegative error bounded by every term of a sequence tending to zero is zero.
  have he : mass x = stair x := by
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    exact le_antisymm (ge_of_tendsto
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
      (Eventually.of_forall (fun n => mass_error n x))) (abs_nonneg _)
  -- Restriction turns the half-line into its cut. Since the cut has finite measure,
  -- converting to a real number and back recovers its original measure.
  rw [cantorMeasure, Measure.restrict_apply measurableSet_Iic, inter_comm, ← he,
    mass, ENNReal.ofReal_toReal (cut_finite _)]
  rfl

end GK.Fractal
