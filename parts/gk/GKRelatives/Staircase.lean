import GrossmanKatz
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Calculus in a continuous nondecreasing coordinate

A clock S can have flat intervals. Its Stieltjes measure gives zero mass to
those intervals. The derivative uses points of C approaching x with distinct
S-values. The nontriviality of this filter is explicit in uniqueness results.

What if the clock stops? A difference quotient across a flat part
would divide by zero. We discard points with no change of clock.
Where that leaves no nearby points, every proposed limit passes the
test. [FernandezEtAl2025], Definition 2.1, instead moves to the right
edge of a flat interval. Our derivative is relative to a chosen set.

The integral charges each interval for elapsed clock time. A short
average then gives a pointwise derivative at continuous data on a
carrying set. Compare [Maia2025], Theorems 2.3 and 2.4, for almost
everywhere differentiation of integrable data and the corresponding
absolute continuity criterion. We do not prove that criterion.

For substitution, [FalknerTeschl2012], equation (2), takes a continuous
increasing coordinate and a bounded Borel test function. In the case
where the outer integrator is the identity we compare measures on
half-lines directly. A flat level needs its last point. No inverse
clock is needed. Integrability is tested separately, since Lean's
integral can also return zero on a nonintegrable input.

References
* [FernandezEtAl2025] Francisco J. Fernandez, Ignacio Marquez Albes, F. Adrian F. Tojo, Carlos
  Villanueva Mariz, "On the kernel of the Stieltjes derivative and the space of bounded
  Stieltjes-differentiable functions", arXiv, 2025, arXiv:2503.23962.
* [Maia2025] Lamiae Maia, F. Adrian F. Tojo, "The Fundamental Theorem of Calculus for Lebesgue-Stieltjes
  integrals involving non-monotonic derivators", arXiv, 2025, arXiv:2509.05247.
* [FalknerTeschl2012] Neil Falkner and Gerald Teschl, "On the substitution rule for Lebesgue-Stieltjes
  integrals", Expo. Math. 30, 412-418, 2012, doi:10.1016/j.exmath.2012.09.002.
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

/-- Continuity supplies the right continuity required to use the clock as a Stieltjes function. -/
def Clock.stieltjes (S : Clock) : StieltjesFunction ℝ :=
  ⟨S, S.mono, fun _ => S.cont.continuousAt.continuousWithinAt⟩

/-- Use the measure whose increments are read from the clock. -/
def Clock.measure (S : Clock) : Measure ℝ := S.stieltjes.measure

instance (S : Clock) : IsLocallyFiniteMeasure S.measure := by
  unfold Clock.measure
  infer_instance

/-- A half-open interval has mass equal to the clock increment, truncated to zero if reversed. -/
@[simp] theorem Clock.measure_Ioc (S : Clock) (a b : ℝ) :
    S.measure (Ioc a b) = ENNReal.ofReal (S b - S a) := S.stieltjes.measure_Ioc _ _

instance (S : Clock) : NoAtoms S.measure where
  measure_singleton x := by
    change S.stieltjes.measure {x} = 0
    -- The mass of one point is the jump from the left limit. Continuity rules out such jumps.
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

/-- Changing the reading forces a change of point. The resulting limit tests fewer approaches. -/
theorem varying_le : varying S C x ≤ 𝓝[C \ {x}] x := by
  apply nhdsWithin_mono
  -- A point equal to x would have the excluded reading.
  intro y hy
  refine ⟨hy.1, ?_⟩
  rintro (rfl : y = x)
  exact hy.2 rfl

/-- If all nearby punctured points of C already change the reading, the two filters agree. -/
theorem varying_eq (h : ∀ᶠ y in 𝓝[C \ {x}] x, S y ≠ S x) :
    varying S C x = 𝓝[C \ {x}] x := by
  -- Only the reverse inclusion is left. Ordinary convergence gives the neighborhood part.
  apply le_antisymm varying_le
  unfold varying
  apply le_inf
  · exact nhdsWithin_le_nhds
  -- The hypothesis supplies the extra restriction on clock readings.
  apply le_principal_iff.mpr
  filter_upwards [self_mem_nhdsWithin, h] with y hy hv
  exact ⟨hy.1,hv⟩

/-- The defining restriction ensures a nonzero denominator eventually. -/
theorem eventually_ne (S : Clock) (C : Set ℝ) (x : ℝ) :
    ∀ᶠ y in varying S C x, S y ≠ S x := by
  unfold varying
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact hy.2

/-- The limit is determined when points with differing readings approach within C. -/
theorem HasD.unique (hf : HasD S C f d x) (hg : HasD S C f e x)
    (h : (varying S C x).NeBot) : d = e :=
  tendsto_nhds_unique hf hg

/-- Under the same nontriviality assumption the total limit operator returns the proved derivative. -/
theorem HasD.value (hf : HasD S C f d x) (h : (varying S C x).NeBot) :
    GK.Staircase.D S C f x = d :=
  Tendsto.limUnder_eq hf

/-- Inside a flat neighborhood no relative set can approach with a different reading. -/
theorem not_neBot_of_locally_constant (C : Set ℝ) (h : ∀ᶠ y in 𝓝 x, S y = S x) :
    ¬(varying S C x).NeBot := by
  intro hn
  -- A nontrivial filter would contain a witness both changing and preserving the reading.
  obtain ⟨y,hy,hsy⟩ := ((eventually_ne S C x).and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact hy hsy

/-- The derivative on C ignores values outside C. -/
theorem HasD.congr (hf : HasD S C f d x) (hx : x ∈ C) (h : EqOn f g C) :
    HasD S C g d x := by
  -- The numerator uses the base value as well as nearby ones, hence the assumption that x belongs to C.
  apply Tendsto.congr' _ hf
  unfold varying
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [h hx, h hy.1]

/-- Restricting the test points preserves convergence, even if the smaller filter degenerates. -/
theorem HasD.mono (hf : HasD S C f d x) (h : D ⊆ C) : HasD S D f d x :=
  Tendsto.mono_left hf (nhdsWithin_mono x (inter_subset_inter_left _ h))

/-- A constant has zero numerator at every point. -/
theorem hasD_const (S : Clock) (C : Set ℝ) (x c : ℝ) : HasD S C (fun _ => c) 0 x := by
  simp only [HasD, sub_self, zero_div]
  exact tendsto_const_nhds

/-- Every ordinary derivative pulls back along S, without injectivity assumptions. -/
theorem hasD_comp (S : Clock) (C : Set ℝ) {x : ℝ} (hg : HasDerivAt g d (S x)) :
    HasD S C (g ∘ S) d x := by
  -- Clock continuity brings readings near the base reading, and the filter keeps them distinct from it.
  have h : Tendsto S (varying S C x) (𝓝[≠] S x) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨S.cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, eventually_ne S C x⟩
  -- Take the ordinary slope limit along these readings.
  simpa only [HasD, Function.comp_def, slope_def_field] using
    (hasDerivAt_iff_tendsto_slope.mp hg).comp h

/-- Using the identity as outer function makes the clock its own unit of differentiation. -/
theorem hasD_self (S : Clock) (C : Set ℝ) (x : ℝ) : HasD S C S 1 x :=
  hasD_comp S C (hasDerivAt_id' (S x))

/-- Adding numerators adds the two limits over the common clock increment. -/
theorem HasD.add (hf : HasD S C f d x) (hg : HasD S C g e x) :
    HasD S C (fun y => f y + g y) (d+e) x := by
  apply (Tendsto.add hf hg).congr'
  exact Eventually.of_forall (fun _ => by ring)

/-- Subtraction uses the same denominator in both quotients. -/
theorem HasD.sub (hf : HasD S C f d x) (hg : HasD S C g e x) :
    HasD S C (fun y => f y - g y) (d-e) x := by
  apply (Tendsto.sub hf hg).congr'
  exact Eventually.of_forall (fun _ => by ring)

/-- A derivative gives continuity along varying points only. It does not constrain changes inside a
    flat. -/
theorem HasD.tendsto (hf : HasD S C f d x) :
    Tendsto f (varying S C x) (𝓝 (f x)) := by
  -- The clock increment approaches zero by continuity.
  have hs : Tendsto (fun y => S y - S x) (varying S C x) (𝓝 0) := by
    simpa using (S.cont.continuousAt.tendsto.mono_left
      (show varying S C x ≤ 𝓝 x from nhdsWithin_le_nhds)).sub
        (tendsto_const_nhds (x := S x))
  -- Multiply by the increment and add the base value. The product has limit zero.
  have h := (Tendsto.mul hf hs).add (tendsto_const_nhds (x := f x))
  rw [mul_zero, zero_add] at h
  apply h.congr'
  -- The nonzero increment cancels, recovering the nearby function value.
  filter_upwards [eventually_ne S C x] with y hy
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hy), sub_add_cancel]

/-- Chain rule for an ordinary outer function. The extended slope also
handles points where the inner function is locally constant. -/
theorem HasD.comp (hf : HasD S C f d x) (hg : HasDerivAt g e (f x)) :
    HasD S C (g ∘ f) (e * d) x := by
  -- The outer slope extends continuously to equal arguments with value the ordinary derivative.
  have h := (continuousAt_dslope_same.mpr hg.differentiableAt).tendsto.comp hf.tendsto
  rw [dslope_same, hg.deriv] at h
  -- Multiply by the inner quotient. Use the slope times the difference instead of dividing by an inner
  -- change that could vanish.
  apply (h.mul hf).congr'
  refine Eventually.of_forall fun y => ?_
  have hs := sub_smul_dslope g (f x) (f y)
  rw [smul_eq_mul] at hs
  simp only [Function.comp_apply, ← hs]
  ring

/-- Split the product increment at the base value of f. Continuity of g along the filter gives its
    factor. -/
theorem HasD.mul (hf : HasD S C f d x) (hg : HasD S C g e x) :
    HasD S C (fun y => f y * g y) (d * g x + f x * e) x := by
  apply ((Tendsto.mul hf hg.tendsto).add ((tendsto_const_nhds (x := f x)).mul hg)).congr'
  exact Eventually.of_forall (fun _ => by ring)

/-- A nonzero base denominator persists nearby, so the usual quotient rule applies along the filter. -/
theorem HasD.div (hf : HasD S C f d x) (hg : HasD S C g e x) (h : g x ≠ 0) :
    HasD S C (fun y => f y / g y) ((d * g x - f x * e) / (g x)^2) x := by
  -- Subtract cross products with fixed base values to form the numerator.
  have hk := (Tendsto.mul hf (tendsto_const_nhds (x := g x))).sub
    ((tendsto_const_nhds (x := f x)).mul hg)
  rw [pow_two]
  -- The denominator tends to the square of the nonzero base value.
  apply (hk.div (hg.tendsto.mul (tendsto_const_nhds (x := g x))) (mul_ne_zero h h)).congr'
  -- Clear the two values of g and the clock difference only where all three are nonzero.
  filter_upwards [hg.tendsto.eventually_ne h, eventually_ne S C x] with y hy hv
  have hn := sub_ne_zero.mpr hv
  simp only [Pi.div_apply]
  field_simp <;> ring

/-- A constant integrates to its value times the signed clock change. Opposite orientations subtract. -/
@[simp] theorem integral_const (S : Clock) (a b c : ℝ) :
    integral S (fun _ => c) a b = (S b - S a) * c := by
  simp only [integral, intervalIntegral.integral_const', measureReal_def, Clock.measure_Ioc,
    ENNReal.toReal_ofReal', ← neg_sub (S b), max_zero_sub_eq_self, smul_eq_mul]

/-- Reversing the endpoints swaps the positive and negative parts of the oriented integral. -/
theorem integral_symm (S : Clock) (f : ℝ → ℝ) (a b : ℝ) :
    integral S f a b = -integral S f b a :=
  intervalIntegral.integral_symm _ _

/-- Local constancy off C implies that dS is carried by C.
A countable subfamily of flat open intervals covers the complement. -/
theorem ae_mem_of_locally_constant (h : ∀ x ∉ C, ∀ᶠ y in 𝓝 x, S y = S x) :
    ∀ᵐ x ∂S.measure, x ∈ C := by
  -- Around each point outside C find a smaller interval with both endpoints inside a single flat.
  have hU : ∀ x : ↥(Cᶜ), ∃ U : Set ℝ, IsOpen U ∧ x.val ∈ U ∧ S.measure U = 0 := by
    intro x
    obtain ⟨u,v,hx,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h x.val x.property)
    obtain ⟨a,hua,hax⟩ := exists_between hx.1
    obtain ⟨b,hxb,hbv⟩ := exists_between hx.2
    -- Equal endpoint readings imply zero mass on the enclosing half-open interval.
    have ha : S a = S x.val := hsub ⟨hua,hax.trans hx.2⟩
    have hb : S b = S x.val := hsub ⟨hx.1.trans hxb,hbv⟩
    refine ⟨Ioo a b, isOpen_Ioo, ⟨hax,hxb⟩, measure_mono_null Ioo_subset_Ioc_self ?_⟩
    simp [ha,hb]
  -- A countable base for the real line lets a countable subfamily cover the same union.
  choose U ho hm hz using hU
  obtain ⟨T,hT,he⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  rw [ae_iff]
  -- Cover the exceptional points by this union and use countable subadditivity on its null members.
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

/-- Continuity on a closed carrying set gives integrability on bounded intervals, regardless of values
    off it. -/
theorem intervalIntegrable_on (hC : IsClosed C) (hμ : ∀ᵐ t ∂S.measure, t ∈ C)
    (hf : ContinuousOn f C) (a b : ℝ) : IntervalIntegrable f S.measure a b := by
  apply intervalIntegrable_iff.mpr
  -- Intersect the compact interval with the closed set so continuity gives an integrable restriction.
  have hc : ContinuousOn f (uIcc a b ∩ C) := hf.mono inter_subset_right
  apply (hc.integrableOn_compact (isCompact_uIcc.inter_right hC)).mono_set_ae
  -- Almost every point of the integration interval lies in that compact part.
  filter_upwards [hμ] with t ht hu
  exact ⟨uIoc_subset_uIcc hu,ht⟩

/-- An almost everywhere bound on the magnitude gives a bound scaled by elapsed clock time. -/
theorem abs_integral_le {M : ℝ} (S : Clock) (hM : 0 ≤ M)
    (h : ∀ᵐ t ∂S.measure, t ∈ uIcc a b → |f t| ≤ M) :
    |integral S f a b| ≤ |S b - S a| * M := by
  -- Use the constant M as an integrable majorant.
  have hb : IntervalIntegrable (fun _ => M) S.measure a b := intervalIntegrable_const
  have he : ∀ᵐ t ∂S.measure.restrict (uIoc a b), ‖f t‖ ≤ M := by
    -- Restrict to the half-open interval of integration, which lies inside the interval of the bound.
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae h] with t ht hh
    rw [Real.norm_eq_abs]
    exact hh (uIoc_subset_uIcc ht)
  -- The triangle inequality for integrals reduces the estimate to the constant case. Nonnegativity
  -- removes the absolute value of M.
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
  -- Bound the integral of the deviation from c.
  have h' := abs_integral_le (a := a) (b := b) (f := fun t => f t - c) S hε h
  have he : integral S (fun t => f t - c) a b = integral S f a b - (S b - S a)*c := by
    -- Integrability allows the constant part to be split off exactly.
    rw [← integral_const]
    exact intervalIntegral.integral_sub hf intervalIntegrable_const
  rw [he, mul_comm |S b - S a|] at h'
  -- Divide by the positive magnitude of the clock change. Either orientation gives the same error
  -- bound.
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
  -- Ask for half the tolerance to leave room for a strict final inequality.
  obtain ⟨δ,hδ,h⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf.tendsto (ε/2) (half_pos hε)
  have hδ' : ∀ᶠ y in varying S C x, dist y x < δ :=
    (show varying S C x ≤ 𝓝 x from nhdsWithin_le_nhds) (Metric.ball_mem_nhds x hδ)
  -- A nearby point with a new reading gives a well-defined clock average.
  filter_upwards [hδ', eventually_ne S C x] with y hy hv
  -- Subtract primitives to isolate the short interval.
  have he : integral S f a y - integral S f a x = integral S f x y :=
    intervalIntegral.integral_interval_sub_left (hi y) (hi x)
  rw [Real.dist_eq, he]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  -- Its average differs little from the base value if the integrand does so almost everywhere.
  apply average_estimate hv ((hi x).symm.trans (hi y)) (half_pos hε).le
  filter_upwards [hμ] with t hm ht
  rw [← Real.dist_eq]
  apply le_of_lt
  -- A point between the two endpoints cannot be farther from x than y is, in either order.
  apply h hm
  rw [Real.dist_eq, abs_lt] at hy ⊢
  rcases mem_uIcc.mp ht with ht|ht <;> constructor <;> linarith [ht.1,ht.2]

/-- Global continuity supplies both local control and integrability for the derivative test. -/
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
  -- Measures here are determined by their masses up to each cutoff t.
  apply Measure.ext_of_Iic
  intro t
  symm
  -- Pull the half-line back under S. On the target side cap the upper endpoint at t.
  rw [Measure.map_apply S.cont.measurable measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage S.cont.measurable),
    Measure.restrict_apply measurableSet_Iic, inter_comm (Iic t), Ioc_inter_Iic, Real.volume_Ioc]
  -- A cutoff below the starting reading misses the entire interval.
  by_cases h₁ : t < S a
  · have he : S ⁻¹' Iic t ∩ Ioc a b = ∅ := by
      refine Subset.antisymm ?_ (empty_subset _)
      intro y hy
      exact False.elim ((not_le.mpr h₁) ((S.mono hy.2.1.le).trans hy.1))
    rw [he, measure_empty, ENNReal.ofReal_of_nonpos
      (sub_nonpos.mpr ((inf_le_right : S b ⊓ t ≤ t).trans h₁.le))]
  -- A cutoff at or above the final reading includes all of it.
  by_cases h₂ : S b ≤ t
  · have he : S ⁻¹' Iic t ∩ Ioc a b = Ioc a b :=
      inter_eq_right.mpr (fun y hy => (S.mono hy.2).trans h₂)
    rw [he, S.measure_Ioc, inf_eq_left.mpr h₂]
  -- In the remaining case the endpoints are ordered. Continuity supplies an intermediate point at level
  -- t.
  have hab : a ≤ b := le_of_not_gt fun h => h₂ ((S.mono h.le).trans (le_of_not_gt h₁))
  obtain ⟨y,hy,hyt⟩ := intermediate_value_Icc hab S.cont.continuousOn
    (show t ∈ Icc (S a) (S b) from ⟨le_of_not_gt h₁, (lt_of_not_ge h₂).le⟩)
  -- The closed sublevel set in the compact interval has a last point z.
  have hc : IsCompact (Icc a b ∩ S ⁻¹' Iic t) :=
    isCompact_Icc.inter_right (isClosed_Iic.preimage S.cont)
  obtain ⟨z,hz⟩ := hc.exists_isGreatest ⟨y,hy,hyt.le⟩
  -- Monotonicity and the intermediate point force the reading at z to equal t.
  have hz' : S z = t := le_antisymm hz.1.2
    (hyt.ge.trans (S.mono (hz.2 (show y ∈ Icc a b ∩ S ⁻¹' Iic t from ⟨hy,hyt.le⟩))))
  -- The preimage ends at z, so its mass follows from the half-open interval formula.
  have he : S ⁻¹' Iic t ∩ Ioc a b = Ioc a z := by
    ext u
    exact ⟨fun hu => ⟨hu.2.1, hz.2 ⟨⟨hu.2.1.le, hu.2.2⟩,hu.1⟩⟩,
      fun hu => ⟨(S.mono hu.2).trans hz'.le, hu.1, hu.2.trans hz.1.1.2⟩⟩
  rw [he, S.measure_Ioc, hz', inf_eq_right.mpr (lt_of_not_ge h₂).le]

/-- A measurable function is integrable between readings exactly when its pullback is integrable against
    the clock. -/
theorem intervalIntegrable_comp_iff (S : Clock) (g : ℝ → ℝ) (a b : ℝ) (hg : Measurable g) :
    IntervalIntegrable (g ∘ S) S.measure a b ↔ IntervalIntegrable g volume (S a) (S b) := by
  -- Use the pushforward measure on a single half-open interval.
  have h (a b : ℝ) : IntegrableOn (g ∘ S) (Ioc a b) S.measure ↔
      IntegrableOn g (Ioc (S a) (S b)) volume := by
    rw [IntegrableOn, IntegrableOn, ← S.map_restrict]
    exact (integrable_map_measure hg.aestronglyMeasurable S.cont.measurable.aemeasurable).symm
  -- Treat both endpoint orders to cover oriented integration.
  exact and_congr (h _ _) (h _ _)

/-- Substitution by the clock converts an integral of a measurable pullback into an ordinary integral.
-/
theorem integral_comp (S : Clock) (g : ℝ → ℝ) (a b : ℝ) (hg : Measurable g) :
    integral S (g ∘ S) a b = ∫ t in S a..S b, g t := by
  -- Transfer each half-open integral with the pushforward. Equality alone does not certify
  -- integrability.
  have h (a b : ℝ) : (∫ x in Ioc a b, (g ∘ S) x ∂S.measure) =
      ∫ t in Ioc (S a) (S b), g t := by
    rw [← S.map_restrict, integral_map_of_stronglyMeasurable S.cont.measurable
      hg.stronglyMeasurable]
    rfl
  -- Subtract the reverse orientation.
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
  -- For the forward implication take ordinary nearby coordinates back to points via the generator.
  constructor
  · intro hf
    have ht : Tendsto α (𝓝[≠] α.symm x) (varying (ofScale α hm hc) univ x) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      -- Continuity gives the desired base point.
      · simpa using (hα.continuousAt (x := α.symm x)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := {α.symm x}ᶜ))
      -- Invertibility ensures punctured coordinates keep their distinct readings.
      · filter_upwards [self_mem_nhdsWithin] with y hy
        refine ⟨mem_univ _, ?_⟩
        change α.symm (α y) ≠ α.symm x
        rwa [Equiv.symm_apply_apply]
    -- The resulting clock quotient is the ordinary slope after composition with the generator.
    change HasDerivAt (f ∘ α) d (α.symm x)
    rw [hasDerivAt_iff_tendsto_slope]
    change Tendsto (fun y => slope (f ∘ α) (α.symm x) y) (𝓝[≠] α.symm x) (𝓝 d)
    simpa only [Function.comp_def, slope_def_field, ofScale, Equiv.apply_symm_apply,
      Equiv.symm_apply_apply] using (Tendsto.comp hf ht)
  · intro hf
    -- In reverse, pull the derivative back along the inverse generator and cancel the coordinate maps.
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
