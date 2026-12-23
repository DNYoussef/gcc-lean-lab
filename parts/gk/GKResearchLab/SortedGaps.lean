import GKLogMetric

/-!
# What each gap contributes

For a sorted row in the unit interval, the internal gaps have total length
at most one. A single gap contributes a continuous function of its length.
Integrating against the law of its complement therefore gives its expected
contribution. The argument in `sorted_no_ae_limit` needs no product law for
the gaps. See GKResearchLab/GapVolume.lean for the uniform spacing comparison
with DasGupta, Theorem 6.6(b).
-/

open MeasureTheory Filter Set
namespace GK.LogMetric

noncomputable section
set_option autoImplicit false

/-- Only the first n coordinates matter. Repeated points are allowed. -/
def OrderedUnitSample (n : Nat) (x : Nat -> Real) : Prop :=
  And (MonotoneOn x (Iio n)) (MapsTo x (Iio n) (Icc 0 1))

/-- Difference of consecutive entries. For a row of length n use only i + 1 < n. -/
def spacing (x : Nat -> Real) (i : Nat) : Real := x (i + 1) - x i

/-- The internal gaps telescope to the distance between the extreme points. -/
theorem spacing_bounds {n : Nat} {x : Nat -> Real} (hx : OrderedUnitSample n x) :
    And (forall i, Membership.mem (Finset.range (n - 1)) i -> 0 <= spacing x i)
        ((Finset.range (n - 1)).sum (spacing x) <= 1) := by
  constructor
  . intro i hi
    have h := Finset.mem_range.mp hi
    exact sub_nonneg.mpr (hx.1 (mem_Iio.mpr (by omega))
      (mem_Iio.mpr (by omega)) (Nat.le_succ i))
  . cases n with
    | zero => simp
    | succ k =>
      unfold spacing
      rw [Finset.sum_range_sub]
      exact (sub_le_self _ (hx.2 (mem_Iio.mpr (Nat.zero_lt_succ k))).1).trans
        (hx.2 (mem_Iio.mpr (Nat.lt_succ_self k))).2

/-- For n positive this is the Beta(n,1) law of one minus a uniform spacing. -/
def complementLaw (n : Nat) : Measure Real :=
  (volume.restrict (Ioc (0 : Real) 1)).withDensity
    (fun s => ENNReal.ofReal ((n : Real) * s ^ (n - 1)))

variable {W : Type*} [MeasurableSpace W] {mu : Measure W}

/-- Change variables using only the marginal of one complemented gap. -/
theorem spacing_mean (n : Nat) (g : W -> Real)
    (law : MeasurePreserving (fun a => 1 - g a) mu (complementLaw n))
    (f : Real -> Real) (hf : Continuous f) :
    And (Integrable (fun a => f (g a)) mu)
        (MeasureTheory.integral mu (fun a => f (g a)) = gapAverage n f) := by
  let h := fun s : Real => f (1 - s)
  have hc : Continuous h := hf.comp (continuous_const.sub continuous_id)
  let d := fun s : Real => ENNReal.ofReal ((n : Real) * s ^ (n - 1))
  have hd : Measurable d := by unfold d; fun_prop
  let m := volume.restrict (Ioc (0 : Real) 1)
  have hfin : Filter.Eventually (fun s => d s < (Top.top : ENNReal)) (ae m) :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have eq : Filter.EventuallyEq (ae m) (fun s => (d s).toReal * h s)
      (fun s => (n : Real) * (s ^ (n - 1) * f (1 - s))) := by
    have hmem : Filter.Eventually (fun s => Membership.mem (Ioc (0 : Real) 1) s) (ae m) :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [hmem] with s hs
    have hs0 : 0 < s := hs.1
    dsimp [d, h]
    rw [ENNReal.toReal_ofReal (by positivity), mul_assoc]
  have hi : Integrable h (complementLaw n) := by
    apply (integrable_withDensity_iff_integrable_smul' hd hfin).mpr
    simp only [smul_eq_mul]
    apply (integrable_congr eq).mpr
    have hc' : Continuous (fun s : Real => (n : Real) * (s ^ (n - 1) * h s)) :=
      continuous_const.mul ((continuous_id.pow _).mul hc)
    exact hc'.integrableOn_Ioc
  constructor
  . simpa [Function.comp_def, h] using law.integrable_comp_of_integrable hi
  . have hm : AEMeasurable (fun a => 1 - g a) mu := law.measurable.aemeasurable
    have step := integral_map hm hc.aestronglyMeasurable
    rw [law.map_eq] at step
    have avg : MeasureTheory.integral (complementLaw n) h = gapAverage n f := by
      unfold complementLaw
      rw [integral_withDensity_eq_integral_toReal_smul hd hfin]
      simp only [smul_eq_mul]
      rw [integral_congr_ae eq, MeasureTheory.integral_const_mul]
      unfold gapAverage
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : Real) <= 1)]
    simpa [h] using step.symm.trans avg

/-- The only probabilistic input beyond ordered unit samples is the marginal law.
No independence between gaps or between sample sizes is required. -/
theorem sorted_no_ae_limit [IsProbabilityMeasure mu] (x : Nat -> W -> Nat -> Real)
    (sorted : forall n, Filter.Eventually (fun a => OrderedUnitSample n (x n a)) (ae mu))
    (law : forall n i, Membership.mem (Finset.range (n - 1)) i ->
      MeasurePreserving (fun a => 1 - spacing (x n a) i) mu (complementLaw n))
    (L : W -> Real) :
    Not (Filter.Eventually (fun a =>
      Tendsto (fun n => score n (spacing (x n a))) atTop (nhds (L a))) (ae mu)) := by
  have moments := fun n i hi =>
    spacing_mean n (fun a => spacing (x n a) i) (law n i hi) (scaled n) (continuous_scaled n)
  exact no_ae_limit (fun n i a => spacing (x n a) i)
    (fun n i hi => (moments n i hi).1) (fun n i hi => (moments n i hi).2)
    (fun n => (sorted n).mono fun _ hx => spacing_bounds hx) L

end
end GK.LogMetric
