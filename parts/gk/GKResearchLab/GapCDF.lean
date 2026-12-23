import GKResearchLab.SortedGaps

/-!
# From a distribution function to the law of each complemented spacing

For positive n the function t^n on the unit interval already specifies the two
tails. At zero there is no mass to its left or at zero, and by one all the
mass has been counted. Equality of the two measures on lower half-lines then
determines them on Borel sets. This connects the volume calculation in
`GapVolume.gap_cdf` to the marginal hypothesis in `sorted_no_ae_limit`.
-/

open MeasureTheory Filter Set
namespace GK.LogMetric

noncomputable section
set_option autoImplicit false

/-- The density of the complemented gap integrates to a power. -/
theorem complementLaw_Iic {n : Nat} (hn : 0 < n) {t : Real} (ht : 0 <= t) (ht1 : t <= 1) :
    complementLaw n (Iic t) = ENNReal.ofReal (t ^ n) := by
  let d := fun s : Real => (n : Real) * s ^ (n - 1)
  have hd : Continuous d := continuous_const.mul (continuous_id.pow _)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : Real => s ^ n) (f' := d)
    (fun s _ => hasDerivAt_pow n s) (hd.intervalIntegrable 0 t)
  simp only [intervalIntegral.integral_of_le ht, zero_pow hn.ne', sub_zero] at eq
  have hnn : Filter.Eventually (fun s => 0 <= d s) (ae (volume.restrict (Ioc 0 t))) := by
    have hmem : Filter.Eventually (fun s => Membership.mem (Ioc 0 t) s)
        (ae (volume.restrict (Ioc 0 t))) := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hmem] with s hs
    have hs0 : 0 < s := hs.1
    unfold d
    positivity
  unfold complementLaw
  rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioc_of_le ht1, eq.symm]
  exact (ofReal_integral_eq_lintegral_ofReal hd.integrableOn_Ioc hnn).symm

/-- For positive n the density integrates to one. -/
theorem complementLaw_prob {n : Nat} (hn : 0 < n) :
    IsProbabilityMeasure (complementLaw n) := by
  constructor
  have h := complementLaw_Iic hn zero_le_one le_rfl
  simp only [one_pow, ENNReal.ofReal_one] at h
  unfold complementLaw at h
  rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioc_of_le le_rfl] at h
  unfold complementLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact h

variable {W : Type*} [MeasurableSpace W] {mu : Measure W} [IsProbabilityMeasure mu]

/-- The two endpoints of the unit interval also control both exterior tails. -/
theorem complementLaw_of_cdf {n : Nat} (hn : 0 < n) (g : W -> Real) (hg : Measurable g)
    (cdf : forall t : Real, 0 <= t -> t <= 1 -> mu {a | 1 - g a <= t} = ENNReal.ofReal (t ^ n)) :
    MeasurePreserving (fun a => 1 - g a) mu (complementLaw n) := by
  have hm : Measurable (fun a => 1 - g a) := measurable_const.sub hg
  let m := Measure.map (fun a => 1 - g a) mu
  haveI : IsProbabilityMeasure m := Measure.isProbabilityMeasure_map hm.aemeasurable
  haveI : IsProbabilityMeasure (complementLaw n) := complementLaw_prob hn
  have h (t : Real) (ht : 0 <= t) (ht1 : t <= 1) : m (Iic t) = ENNReal.ofReal (t ^ n) := by
    unfold m
    rw [Measure.map_apply hm measurableSet_Iic]
    exact cdf t ht ht1
  refine { measurable := hm, map_eq := Measure.ext_of_Iic m _ ?_ }
  intro t
  rcases le_total 0 t with ht | ht
  . rcases le_total t 1 with ht1 | ht1
    . exact (h t ht ht1).trans (complementLaw_Iic hn ht ht1).symm
    . have full (p : Measure Real) [IsProbabilityMeasure p]
          (hp : p (Iic 1) = ENNReal.ofReal ((1 : Real) ^ n)) :
          p (Iic t) = 1 := by
        simp only [one_pow, ENNReal.ofReal_one] at hp
        exact le_antisymm prob_le_one (hp.symm.le.trans (measure_mono (Iic_subset_Iic.mpr ht1)))
      exact (full m (h 1 zero_le_one le_rfl)).trans
        (full _ (complementLaw_Iic hn zero_le_one le_rfl)).symm
  . have empty (p : Measure Real) (hp : p (Iic 0) = ENNReal.ofReal ((0 : Real) ^ n)) :
        p (Iic t) = 0 := by
      simp only [zero_pow hn.ne', ENNReal.ofReal_zero] at hp
      exact measure_mono_null (Iic_subset_Iic.mpr ht) hp
    exact (empty m (h 0 le_rfl zero_le_one)).trans
      (empty _ (complementLaw_Iic hn le_rfl zero_le_one)).symm

/-- For measurable internal gaps it suffices to know their complements' half-line probabilities. -/
theorem sorted_no_ae_limit_of_cdf (x : Nat -> W -> Nat -> Real)
    (sorted : forall n, Filter.Eventually (fun a => OrderedUnitSample n (x n a)) (ae mu))
    (meas : forall n i, Membership.mem (Finset.range (n - 1)) i ->
      Measurable (fun a => spacing (x n a) i))
    (cdf : forall n i, Membership.mem (Finset.range (n - 1)) i ->
      forall t : Real, 0 <= t -> t <= 1 ->
      mu {a | 1 - spacing (x n a) i <= t} = ENNReal.ofReal (t ^ n))
    (L : W -> Real) :
    Not (Filter.Eventually (fun a =>
      Tendsto (fun n => score n (spacing (x n a))) atTop (nhds (L a))) (ae mu)) := by
  apply sorted_no_ae_limit x sorted _ L
  intro n i hi
  have h := Finset.mem_range.mp hi
  exact complementLaw_of_cdf (by omega) _ (meas n i hi) (cdf n i hi)

end
end GK.LogMetric
