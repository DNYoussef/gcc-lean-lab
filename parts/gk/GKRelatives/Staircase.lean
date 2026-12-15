import GrossmanKatz
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Calculus in a continuous nondecreasing coordinate

A clock S can have flat intervals. Its Stieltjes measure gives zero mass to
those intervals. The derivative uses points of C approaching x with distinct
S-values. The nontriviality of this filter is explicit in uniqueness results.
-/

noncomputable section
open Set Filter Topology MeasureTheory

namespace GK.Staircase

/-- A continuous nondecreasing coordinate. It may be singular or constant on gaps. -/
structure Clock where
  toFun : ℝ → ℝ
  mono : Monotone toFun
  cont : Continuous toFun

instance : CoeFun Clock (fun _ => ℝ → ℝ) := ⟨Clock.toFun⟩

def Clock.stieltjes (S : Clock) : StieltjesFunction ℝ :=
  ⟨S, S.mono, fun _ => S.cont.continuousAt.continuousWithinAt⟩

def Clock.measure (S : Clock) : Measure ℝ := S.stieltjes.measure

instance (S : Clock) : IsLocallyFiniteMeasure S.measure := by
  unfold Clock.measure
  infer_instance

@[simp] theorem Clock.measure_Ioc (S : Clock) (a b : ℝ) :
    S.measure (Ioc a b) = ENNReal.ofReal (S b - S a) := S.stieltjes.measure_Ioc _ _

instance (S : Clock) : NoAtoms S.measure where
  measure_singleton x := by
    change S.stieltjes.measure {x} = 0
    rw [StieltjesFunction.measure_singleton,
      S.stieltjes.mono.continuousWithinAt_Iio_iff_leftLim_eq.mp
        (show ContinuousWithinAt S.stieltjes (Iio x) x from
          S.cont.continuousAt.continuousWithinAt), sub_self, ENNReal.ofReal_zero]

/-- The relative punctured filter excludes the entire level set through x. -/
def varying (S : Clock) (C : Set ℝ) (x : ℝ) : Filter ℝ :=
  𝓝[C ∩ {y | S y ≠ S x}] x

/-- Relative differentiation in staircase coordinates. -/
def HasD (S : Clock) (C : Set ℝ) (f : ℝ → ℝ) (d x : ℝ) : Prop :=
  Tendsto (fun y => (f y - f x) / (S y - S x)) (varying S C x) (𝓝 d)

/-- Total limit operator. Use `HasD.value` with a nontrivial filter to
certify the result. The value has no intended meaning in a flat neighborhood. -/
def D (S : Clock) (C : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  limUnder (varying S C x) (fun y => (f y - f x) / (S y - S x))

/-- Oriented integration against the Stieltjes measure of S. -/
def integral (S : Clock) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, f t ∂S.measure

variable {S : Clock} {C D : Set ℝ} {x a b d e : ℝ} {f g : ℝ → ℝ}

theorem varying_le : varying S C x ≤ 𝓝[C \ {x}] x := by
  apply nhdsWithin_mono
  intro y hy
  refine ⟨hy.1, ?_⟩
  rintro (rfl : y = x)
  exact hy.2 rfl

theorem varying_eq (h : ∀ᶠ y in 𝓝[C \ {x}] x, S y ≠ S x) :
    varying S C x = 𝓝[C \ {x}] x := by
  apply le_antisymm varying_le
  unfold varying
  apply le_inf
  · exact nhdsWithin_le_nhds
  apply le_principal_iff.mpr
  filter_upwards [self_mem_nhdsWithin, h] with y hy hv
  exact ⟨hy.1,hv⟩

theorem eventually_ne (S : Clock) (C : Set ℝ) (x : ℝ) :
    ∀ᶠ y in varying S C x, S y ≠ S x := by
  unfold varying
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact hy.2

theorem HasD.unique (hf : HasD S C f d x) (hg : HasD S C f e x)
    (h : (varying S C x).NeBot) : d = e :=
  tendsto_nhds_unique hf hg

theorem HasD.value (hf : HasD S C f d x) (h : (varying S C x).NeBot) :
    GK.Staircase.D S C f x = d :=
  Tendsto.limUnder_eq hf

theorem not_neBot_of_locally_constant (C : Set ℝ) (h : ∀ᶠ y in 𝓝 x, S y = S x) :
    ¬(varying S C x).NeBot := by
  intro hn
  obtain ⟨y,hy,hsy⟩ := ((eventually_ne S C x).and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact hy hsy

/-- The derivative on C ignores values outside C. -/
theorem HasD.congr (hf : HasD S C f d x) (hx : x ∈ C) (h : EqOn f g C) :
    HasD S C g d x := by
  apply Tendsto.congr' _ hf
  unfold varying
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [h hx, h hy.1]

theorem HasD.mono (hf : HasD S C f d x) (h : D ⊆ C) : HasD S D f d x :=
  Tendsto.mono_left hf (nhdsWithin_mono x (inter_subset_inter_left _ h))

theorem hasD_const (S : Clock) (C : Set ℝ) (x c : ℝ) : HasD S C (fun _ => c) 0 x := by
  simp only [HasD, sub_self, zero_div]
  exact tendsto_const_nhds

/-- Every ordinary derivative pulls back along S, without injectivity assumptions. -/
theorem hasD_comp (S : Clock) (C : Set ℝ) {x : ℝ} (hg : HasDerivAt g d (S x)) :
    HasD S C (g ∘ S) d x := by
  have h : Tendsto S (varying S C x) (𝓝[≠] S x) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨S.cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, eventually_ne S C x⟩
  simpa only [HasD, Function.comp_def, slope_def_field] using
    (hasDerivAt_iff_tendsto_slope.mp hg).comp h

theorem hasD_self (S : Clock) (C : Set ℝ) (x : ℝ) : HasD S C S 1 x :=
  hasD_comp S C (hasDerivAt_id' (S x))

theorem HasD.add (hf : HasD S C f d x) (hg : HasD S C g e x) :
    HasD S C (fun y => f y + g y) (d+e) x := by
  apply (Tendsto.add hf hg).congr'
  exact Eventually.of_forall (fun _ => by ring)

theorem HasD.sub (hf : HasD S C f d x) (hg : HasD S C g e x) :
    HasD S C (fun y => f y - g y) (d-e) x := by
  apply (Tendsto.sub hf hg).congr'
  exact Eventually.of_forall (fun _ => by ring)

theorem HasD.tendsto (hf : HasD S C f d x) :
    Tendsto f (varying S C x) (𝓝 (f x)) := by
  have hs : Tendsto (fun y => S y - S x) (varying S C x) (𝓝 0) := by
    simpa using (S.cont.continuousAt.tendsto.mono_left
      (show varying S C x ≤ 𝓝 x from nhdsWithin_le_nhds)).sub
        (tendsto_const_nhds (x := S x))
  have h := (Tendsto.mul hf hs).add (tendsto_const_nhds (x := f x))
  rw [mul_zero, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ne S C x] with y hy
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hy), sub_add_cancel]

/-- Chain rule for an ordinary outer function. The extended slope also
handles points where the inner function is locally constant. -/
theorem HasD.comp (hf : HasD S C f d x) (hg : HasDerivAt g e (f x)) :
    HasD S C (g ∘ f) (e * d) x := by
  have h := (continuousAt_dslope_same.mpr hg.differentiableAt).tendsto.comp hf.tendsto
  rw [dslope_same, hg.deriv] at h
  apply (h.mul hf).congr'
  refine Eventually.of_forall fun y => ?_
  have hs := sub_smul_dslope g (f x) (f y)
  rw [smul_eq_mul] at hs
  simp only [Function.comp_apply, ← hs]
  ring

theorem HasD.mul (hf : HasD S C f d x) (hg : HasD S C g e x) :
    HasD S C (fun y => f y * g y) (d * g x + f x * e) x := by
  apply ((Tendsto.mul hf hg.tendsto).add ((tendsto_const_nhds (x := f x)).mul hg)).congr'
  exact Eventually.of_forall (fun _ => by ring)

theorem HasD.div (hf : HasD S C f d x) (hg : HasD S C g e x) (h : g x ≠ 0) :
    HasD S C (fun y => f y / g y) ((d * g x - f x * e) / (g x)^2) x := by
  have hk := (Tendsto.mul hf (tendsto_const_nhds (x := g x))).sub
    ((tendsto_const_nhds (x := f x)).mul hg)
  rw [pow_two]
  apply (hk.div (hg.tendsto.mul (tendsto_const_nhds (x := g x))) (mul_ne_zero h h)).congr'
  filter_upwards [hg.tendsto.eventually_ne h, eventually_ne S C x] with y hy hv
  have hn := sub_ne_zero.mpr hv
  simp only [Pi.div_apply]
  field_simp <;> ring

@[simp] theorem integral_const (S : Clock) (a b c : ℝ) :
    integral S (fun _ => c) a b = (S b - S a) * c := by
  simp only [integral, intervalIntegral.integral_const', measureReal_def, Clock.measure_Ioc,
    ENNReal.toReal_ofReal', ← neg_sub (S b), max_zero_sub_eq_self, smul_eq_mul]

theorem integral_symm (S : Clock) (f : ℝ → ℝ) (a b : ℝ) :
    integral S f a b = -integral S f b a :=
  intervalIntegral.integral_symm _ _

/-- Local constancy off C implies that dS is carried by C.
A countable subfamily of flat open intervals covers the complement. -/
theorem ae_mem_of_locally_constant (h : ∀ x ∉ C, ∀ᶠ y in 𝓝 x, S y = S x) :
    ∀ᵐ x ∂S.measure, x ∈ C := by
  have hU : ∀ x : ↥(Cᶜ), ∃ U : Set ℝ, IsOpen U ∧ x.val ∈ U ∧ S.measure U = 0 := by
    intro x
    obtain ⟨u,v,hx,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h x.val x.property)
    obtain ⟨a,hua,hax⟩ := exists_between hx.1
    obtain ⟨b,hxb,hbv⟩ := exists_between hx.2
    have ha : S a = S x.val := hsub ⟨hua,hax.trans hx.2⟩
    have hb : S b = S x.val := hsub ⟨hx.1.trans hxb,hbv⟩
    refine ⟨Ioo a b, isOpen_Ioo, ⟨hax,hxb⟩, measure_mono_null Ioo_subset_Ioc_self ?_⟩
    simp [ha,hb]
  choose U ho hm hz using hU
  obtain ⟨T,hT,he⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  rw [ae_iff]
  have hsub : {x | x ∉ C} ⊆ ⋃ i, U i :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hm _⟩
  apply measure_mono_null hsub
  rw [← he]
  exact (measure_biUnion_null_iff hT).mpr (fun i _ => hz i)

/-- Only the values of the integrand on the carrying set matter. -/
theorem integral_congr_on (hμ : ∀ᵐ t ∂S.measure, t ∈ C) (he : EqOn f g C) (a b : ℝ) :
    integral S f a b = integral S g a b := by
  have he' : f =ᵐ[S.measure] g := hμ.mono (fun _ ht => he ht)
  exact congrArg₂ (· - ·) (integral_congr_ae (ae_restrict_of_ae he'))
    (integral_congr_ae (ae_restrict_of_ae he'))

theorem intervalIntegrable_on (hC : IsClosed C) (hμ : ∀ᵐ t ∂S.measure, t ∈ C)
    (hf : ContinuousOn f C) (a b : ℝ) : IntervalIntegrable f S.measure a b := by
  apply intervalIntegrable_iff.mpr
  have hc : ContinuousOn f (uIcc a b ∩ C) := hf.mono inter_subset_right
  apply (hc.integrableOn_compact (isCompact_uIcc.inter_right hC)).mono_set_ae
  filter_upwards [hμ] with t ht hu
  exact ⟨uIoc_subset_uIcc hu,ht⟩

theorem abs_integral_le {M : ℝ} (S : Clock) (hM : 0 ≤ M)
    (h : ∀ᵐ t ∂S.measure, t ∈ uIcc a b → |f t| ≤ M) :
    |integral S f a b| ≤ |S b - S a| * M := by
  have hb : IntervalIntegrable (fun _ => M) S.measure a b := intervalIntegrable_const
  have he : ∀ᵐ t ∂S.measure.restrict (uIoc a b), ‖f t‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae h] with t ht hh
    rw [Real.norm_eq_abs]
    exact hh (uIoc_subset_uIcc ht)
  have h' := intervalIntegral.norm_integral_le_abs_of_norm_le he hb
  rw [Real.norm_eq_abs] at h'
  change |integral S f a b| ≤ |integral S (fun _ => M) a b| at h'
  rwa [integral_const, abs_mul, abs_of_nonneg hM] at h'

/-- No mass is accumulated across an entire level interval, even at its ends. -/
theorem integral_flat (h : S a = S b) (f : ℝ → ℝ) :
    integral S f a b = 0 := by
  have hab : S.measure (Ioc a b) = 0 := by simp [h]
  have hba : S.measure (Ioc b a) = 0 := by simp [h]
  simp only [integral, intervalIntegral, Measure.restrict_eq_zero.mpr hab,
    Measure.restrict_eq_zero.mpr hba, integral_zero_measure, sub_self]

/-- If f stays within ε of c on the interval, so does its average in S. -/
theorem average_estimate (hne : S b ≠ S a) (hf : IntervalIntegrable f S.measure a b)
    {c ε : ℝ} (hε : 0 ≤ ε) (h : ∀ᵐ t ∂S.measure, t ∈ uIcc a b → |f t - c| ≤ ε) :
    |integral S f a b / (S b - S a) - c| ≤ ε := by
  have h' := abs_integral_le (a := a) (b := b) (f := fun t => f t - c) S hε h
  have he : integral S (fun t => f t - c) a b = integral S f a b - (S b - S a)*c := by
    rw [← integral_const]
    exact intervalIntegral.integral_sub hf intervalIntegrable_const
  rw [he, mul_comm |S b - S a|] at h'
  rw [div_sub' (sub_ne_zero.mpr hne), abs_div,
    div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
  exact h'

/-- The derivative of an indefinite Stieltjes integral recovers its integrand
along the varying part of C. Uniqueness requires a nontrivial varying filter. -/
theorem firstFTC_at (S : Clock) (C : Set ℝ) (a x : ℝ) {K : Set ℝ}
    (hμ : ∀ᵐ t ∂S.measure, t ∈ K) (hf : ContinuousWithinAt f K x)
    (hi : ∀ t, IntervalIntegrable f S.measure a t) :
    HasD S C (integral S f a) (f x) x := by
  rw [HasD, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf.tendsto (ε/2) (half_pos hε)
  have hδ' : ∀ᶠ y in varying S C x, dist y x < δ :=
    (show varying S C x ≤ 𝓝 x from nhdsWithin_le_nhds) (Metric.ball_mem_nhds x hδ)
  filter_upwards [hδ', eventually_ne S C x] with y hy hv
  have he : integral S f a y - integral S f a x = integral S f x y :=
    intervalIntegral.integral_interval_sub_left (hi y) (hi x)
  rw [Real.dist_eq, he]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply average_estimate hv ((hi x).symm.trans (hi y)) (half_pos hε).le
  filter_upwards [hμ] with t hm ht
  rw [← Real.dist_eq]
  apply le_of_lt
  apply h hm
  rw [Real.dist_eq, abs_lt] at hy ⊢
  rcases mem_uIcc.mp ht with ht|ht <;> constructor <;> linarith [ht.1,ht.2]

theorem firstFTC (S : Clock) (C : Set ℝ) (a x : ℝ) (hf : Continuous f) :
    HasD S C (integral S f a) (f x) x :=
  firstFTC_at S C a x (K := univ) (ae_of_all _ (fun _ => mem_univ _))
    hf.continuousAt.continuousWithinAt (hf.intervalIntegrable a)

/-- For closed C carrying dS, continuity only on C suffices. -/
theorem firstFTC_on (S : Clock) (C : Set ℝ) (a x : ℝ) (hC : IsClosed C)
    (hμ : ∀ᵐ t ∂S.measure, t ∈ C) (hf : ContinuousOn f C) (hx : x ∈ C) :
    HasD S C (integral S f a) (f x) x :=
  firstFTC_at S C a x hμ (hf x hx) (intervalIntegrable_on hC hμ hf a)

/-- The distribution of the staircase coordinate with respect to dS on any
bounded interval is Lebesgue measure on the interval of coordinate values.
For an intermediate level t use its last preimage in [a,b]. -/
theorem Clock.map_restrict (S : Clock) (a b : ℝ) :
    Measure.map S (S.measure.restrict (Ioc a b)) =
      volume.restrict (Ioc (S a) (S b)) := by
  symm
  apply Measure.ext_of_Iic
  intro t
  symm
  rw [Measure.map_apply S.cont.measurable measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage S.cont.measurable),
    Measure.restrict_apply measurableSet_Iic, inter_comm (Iic t), Ioc_inter_Iic, Real.volume_Ioc]
  by_cases h₁ : t < S a
  · have he : S ⁻¹' Iic t ∩ Ioc a b = ∅ := by
      refine Subset.antisymm ?_ (empty_subset _)
      intro y hy
      exact False.elim ((not_le.mpr h₁) ((S.mono hy.2.1.le).trans hy.1))
    rw [he, measure_empty, ENNReal.ofReal_of_nonpos
      (sub_nonpos.mpr ((inf_le_right : S b ⊓ t ≤ t).trans h₁.le))]
  by_cases h₂ : S b ≤ t
  · have he : S ⁻¹' Iic t ∩ Ioc a b = Ioc a b :=
      inter_eq_right.mpr (fun y hy => (S.mono hy.2).trans h₂)
    rw [he, S.measure_Ioc, inf_eq_left.mpr h₂]
  have hab : a ≤ b := le_of_not_gt fun h => h₂ ((S.mono h.le).trans (le_of_not_gt h₁))
  obtain ⟨y,hy,hyt⟩ := intermediate_value_Icc hab S.cont.continuousOn
    (show t ∈ Icc (S a) (S b) from ⟨le_of_not_gt h₁, (lt_of_not_ge h₂).le⟩)
  have hc : IsCompact (Icc a b ∩ S ⁻¹' Iic t) :=
    isCompact_Icc.inter_right (isClosed_Iic.preimage S.cont)
  obtain ⟨z,hz⟩ := hc.exists_isGreatest ⟨y,hy,hyt.le⟩
  have hz' : S z = t := le_antisymm hz.1.2
    (hyt.ge.trans (S.mono (hz.2 (show y ∈ Icc a b ∩ S ⁻¹' Iic t from ⟨hy,hyt.le⟩))))
  have he : S ⁻¹' Iic t ∩ Ioc a b = Ioc a z := by
    ext u
    exact ⟨fun hu => ⟨hu.2.1, hz.2 ⟨⟨hu.2.1.le, hu.2.2⟩,hu.1⟩⟩,
      fun hu => ⟨(S.mono hu.2).trans hz'.le, hu.1, hu.2.trans hz.1.1.2⟩⟩
  rw [he, S.measure_Ioc, hz', inf_eq_right.mpr (lt_of_not_ge h₂).le]

theorem intervalIntegrable_comp_iff (S : Clock) (g : ℝ → ℝ) (a b : ℝ) (hg : Measurable g) :
    IntervalIntegrable (g ∘ S) S.measure a b ↔ IntervalIntegrable g volume (S a) (S b) := by
  have h (a b : ℝ) : IntegrableOn (g ∘ S) (Ioc a b) S.measure ↔
      IntegrableOn g (Ioc (S a) (S b)) volume := by
    rw [IntegrableOn, IntegrableOn, ← S.map_restrict]
    exact (integrable_map_measure hg.aestronglyMeasurable S.cont.measurable.aemeasurable).symm
  exact and_congr (h _ _) (h _ _)

theorem integral_comp (S : Clock) (g : ℝ → ℝ) (a b : ℝ) (hg : Measurable g) :
    integral S (g ∘ S) a b = ∫ t in S a..S b, g t := by
  have h (a b : ℝ) : (∫ x in Ioc a b, (g ∘ S) x ∂S.measure) =
      ∫ t in Ioc (S a) (S b), g t := by
    rw [← S.map_restrict, integral_map_of_stronglyMeasurable S.cont.measurable
      hg.stronglyMeasurable]
    rfl
  exact congrArg₂ (· - ·) (h a b) (h b a)

/-- Second fundamental theorem for functions of the staircase coordinate. -/
theorem secondFTC (S : Clock) (a b : ℝ) (hg : Continuous g)
    (hf : ∀ t ∈ uIcc (S a) (S b), HasDerivAt f (g t) t) :
    integral S (g ∘ S) a b = f (S b) - f (S a) := by
  rw [integral_comp _ _ _ _ hg.measurable]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hf (hg.intervalIntegrable _ _)

section Generated

/-- Whenever a generator has a continuous nondecreasing inverse, that inverse is
a staircase. A staircase with a genuine gap cannot arise this way. -/
def ofScale (α : Scale ℝ) (hm : Monotone α.symm) (hc : Continuous α.symm) : Clock :=
  ⟨α.symm,hm,hc⟩

/-- Agreement with the generated derivative in the invertible case. -/
theorem hasD_ofScale_iff (α : Scale ℝ) (hm : Monotone α.symm) (hc : Continuous α.symm)
    (hα : Continuous α) :
    HasD (ofScale α hm hc) univ f d x ↔ GK.HasD α classical f d x := by
  constructor
  · intro hf
    have ht : Tendsto α (𝓝[≠] α.symm x) (varying (ofScale α hm hc) univ x) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa using (hα.continuousAt (x := α.symm x)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := {α.symm x}ᶜ))
      · filter_upwards [self_mem_nhdsWithin] with y hy
        refine ⟨mem_univ _, ?_⟩
        change α.symm (α y) ≠ α.symm x
        rwa [Equiv.symm_apply_apply]
    change HasDerivAt (f ∘ α) d (α.symm x)
    rw [hasDerivAt_iff_tendsto_slope]
    change Tendsto (fun y => slope (f ∘ α) (α.symm x) y) (𝓝[≠] α.symm x) (𝓝 d)
    simpa only [Function.comp_def, slope_def_field, ofScale, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply] using (Tendsto.comp hf ht)
  · intro hf
    change HasDerivAt (f ∘ α) d (α.symm x) at hf
    have hh := hasD_comp (ofScale α hm hc) univ (x := x) hf
    simpa [Function.comp_def, ofScale] using hh

/-- In the same case the Stieltjes primitive is Grossman–Katz integration
with the given domain scale and ordinary range arithmetic. -/
theorem integral_ofScale (α : Scale ℝ) (hm : Monotone α.symm) (hc : Continuous α.symm)
    (hα : Continuous α) (hf : Measurable f) (a b : ℝ) :
    integral (ofScale α hm hc) f a b = GK.integral α classical f a b := by
  have h := integral_comp (ofScale α hm hc) (f ∘ α) a b (hf.comp hα.measurable)
  simpa [Function.comp_def, ofScale, GK.integral, coord] using h

end Generated
end GK.Staircase
