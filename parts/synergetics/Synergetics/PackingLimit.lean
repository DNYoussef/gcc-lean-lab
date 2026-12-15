import Synergetics.PackingVolume
import Mathlib.MeasureTheory.Measure.Real

/-!
# Density of a packing tiled by bounded fundamental cells

The measured set is the intersection of the observation ball with the
actual union of open packing balls. A bounded measurable cell attached
to each center gives a two-sided estimate for every observation center.
Taking the radius to infinity proves the limit even for moving centers.

This computes densities of exhibited packings. An upper bound for every
packing is a different assertion.
-/
set_option autoImplicit false
noncomputable section
namespace Synergetics.Packing

open MeasureTheory Set Filter Topology
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {ι : Type*}

def occupiedSet (x : ι → Space n) (r : ℝ) (o : Space n) (R : ℝ) : Set (Space n) :=
  Metric.ball o R ∩ ⋃ i, Metric.ball (x i) r

def coveredFraction (x : ι → Space n) (r : ℝ) (o : Space n) (R : ℝ) : ℝ :=
  volume.real (occupiedSet x r o R) / volume.real (Metric.ball o R)

/-- The cells are translates of one measurable set and tile exactly.
The cells need not contain the balls or even their own centers. -/
structure CellPacking (ι : Type*) (n : ℕ) where
  x : ι → Space n
  r : ℝ
  r_pos : 0 < r
  disjoint : ∀ i j, i ≠ j → Disjoint (Metric.ball (x i) r) (Metric.ball (x j) r)
  C : Set (Space n)
  measurable : MeasurableSet C
  bounded : Bornology.IsBounded C
  positive : 0 < volume.real C
  tile : ∀ y : Space n, ∃! i, y - x i ∈ C

namespace CellPacking

variable (P : CellPacking ι n)

/-- Centers chosen by their distance to the observation center. -/
def sample (o : Space n) (R : ℝ) := {i : ι // dist (P.x i) o < R}

def cells (o : Space n) (R : ℝ) : Set (Space n) :=
  ⋃ i : P.sample o R, (fun y => y - P.x i.val) ⁻¹' P.C

def balls (o : Space n) (R : ℝ) : Set (Space n) :=
  ⋃ i : P.sample o R, Metric.ball (P.x i.val) P.r

def ratio : ℝ := volume.real (Metric.ball (0 : Space n) P.r) / volume.real P.C

theorem ratio_nonneg : 0 ≤ P.ratio := div_nonneg measureReal_nonneg P.positive.le

/-- Whole cells and whole balls from the same sample have proportional
volumes. Countability and disjointness suffice, without enumerating
lattice points or counting them asymptotically. -/
theorem sample_volume [Countable ι] (o : Space n) (R : ℝ) :
    volume.real (P.balls o R) = P.ratio * volume.real (P.cells o R) := by
  letI : Countable (P.sample o R) := inferInstanceAs (Countable {i : ι // dist (P.x i) o < R})
  have hd : Pairwise (fun i j : P.sample o R =>
      Disjoint (Metric.ball (P.x i.val) P.r) (Metric.ball (P.x j.val) P.r)) :=
    fun i j ne => P.disjoint _ _ (fun h => ne (Subtype.ext h))
  have he : Pairwise (fun i j : P.sample o R =>
      Disjoint ((fun y => y - P.x i.val) ⁻¹' P.C) ((fun y => y - P.x j.val) ⁻¹' P.C)) := by
    intro i j ne
    rw [Set.disjoint_left]
    exact fun y hi hj => ne (Subtype.ext ((P.tile y).unique hi hj))
  have hm (i : P.sample o R) : MeasurableSet ((fun y => y - P.x i.val) ⁻¹' P.C) :=
    P.measurable.preimage (measurable_id.sub measurable_const)
  have hv (i : P.sample o R) :
      volume ((fun y => y - P.x i.val) ⁻¹' P.C) = volume P.C := by
    simp only [sub_eq_add_neg]
    exact measure_preimage_add_right _ _ _
  have hb : volume (P.balls o R) * volume P.C =
      volume (Metric.ball (0 : Space n) P.r) * volume (P.cells o R) := by
    rw [balls,cells,measure_iUnion hd (fun _ => Metric.isOpen_ball.measurableSet),
      measure_iUnion he hm,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro i
    rw [hv,Measure.addHaar_ball_center]
  have hh := congrArg ENNReal.toReal hb
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul] at hh
  rw [ratio,div_mul_eq_mul_div,eq_div_iff P.positive.ne']
  exact hh

theorem cells_outer {w : ℝ} (hw : P.C ⊆ Metric.ball 0 w) (o : Space n) (R : ℝ) :
    P.cells o R ⊆ Metric.ball o (R+w) := by
  intro y hy
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
  have h : dist y (P.x i.val) < w := by
    rw [dist_eq_norm]
    simpa only [Metric.mem_ball,dist_zero_right] using hw hi
  rw [Metric.mem_ball]
  linarith [i.property,dist_triangle y (P.x i.val) o]

theorem cells_inner {w : ℝ} (hw : P.C ⊆ Metric.ball 0 w) (o : Space n) (R : ℝ) :
    Metric.ball o (R-w) ⊆ P.cells o R := by
  intro y hy
  obtain ⟨i,hi,_⟩ := P.tile y
  have h : dist (P.x i) y < w := by
    rw [dist_comm,dist_eq_norm]
    simpa only [Metric.mem_ball,dist_zero_right] using hw hi
  have e : dist (P.x i) o < R := by
    linarith [Metric.mem_ball.mp hy,dist_triangle (P.x i) y o]
  exact Set.mem_iUnion.mpr ⟨⟨i,e⟩,hi⟩

theorem balls_outer (o : Space n) (R : ℝ) :
    P.balls o R ⊆ Metric.ball o (R+P.r) := by
  intro y hy
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
  rw [Metric.mem_ball]
  linarith [i.property,Metric.mem_ball.mp hi,dist_triangle y (P.x i.val) o]

theorem occupied_outer (o : Space n) (R : ℝ) :
    occupiedSet P.x P.r o R ⊆ P.balls o (R+P.r) := by
  rintro y ⟨hy,h⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
  have e : dist (P.x i) o < R+P.r := by
    rw [Metric.mem_ball,dist_comm] at hi
    linarith [Metric.mem_ball.mp hy,dist_triangle (P.x i) y o]
  exact Set.mem_iUnion.mpr ⟨⟨i,e⟩,hi⟩

theorem occupied_inner (o : Space n) (R : ℝ) :
    P.balls o (R-P.r) ⊆ occupiedSet P.x P.r o R := by
  intro y hy
  refine ⟨?_,?_⟩
  · simpa only [sub_add_cancel] using P.balls_outer o (R-P.r) hy
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
  exact Set.mem_iUnion.mpr ⟨i.val,hi⟩


/-- Bounds before division by the volume of the observation ball. -/
theorem occupied_volume [Countable ι] {w : ℝ} (hw : P.C ⊆ Metric.ball 0 w)
    (o : Space n) (R : ℝ) :
    P.ratio * volume.real (Metric.ball o (R + -(P.r+w))) ≤
        volume.real (occupiedSet P.x P.r o R) ∧
    volume.real (occupiedSet P.x P.r o R) ≤
        P.ratio * volume.real (Metric.ball o (R + (P.r+w))) := by
  have cb (t : ℝ) : volume (P.cells o t) ≠ ⊤ :=
    measure_ne_top_of_subset (P.cells_outer hw o t) measure_ball_lt_top.ne
  have bb (t : ℝ) : volume (P.balls o t) ≠ ⊤ :=
    measure_ne_top_of_subset (P.balls_outer o t) measure_ball_lt_top.ne
  constructor
  · have h := measureReal_mono (μ := volume) (P.occupied_inner o R)
      (measure_ne_top_of_subset Set.inter_subset_left measure_ball_lt_top.ne)
    rw [P.sample_volume] at h
    refine le_trans (mul_le_mul_of_nonneg_left ?_ P.ratio_nonneg) h
    rw [show R + -(P.r+w) = R-P.r-w by ring]
    exact measureReal_mono (P.cells_inner hw o _) (cb _)
  · have h := measureReal_mono (P.occupied_outer o R) (bb _)
    rw [P.sample_volume] at h
    refine le_trans h (mul_le_mul_of_nonneg_left ?_ P.ratio_nonneg)
    rw [← add_assoc]
    exact measureReal_mono (P.cells_outer hw o _) measure_ball_lt_top.ne

private theorem volume_scale [NeZero n] (o : Space n) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (Metric.ball o R) =
      R^n * volume.real (Metric.ball (0 : Space n) 1) := by
  unfold Measure.real
  rw [Measure.addHaar_ball volume o hR,finrank_euclideanSpace_fin,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR _)]

theorem scale_shift [NeZero n] (o : Space n) {R d : ℝ} (hR : 0 < R) (hd : 0 ≤ R+d) :
    volume.real (Metric.ball o (R+d)) = (1+d/R)^n * volume.real (Metric.ball o R) := by
  rw [volume_scale o hd,volume_scale o hR.le,← mul_assoc,← mul_pow,
    add_mul,one_mul,div_mul_cancel₀ _ hR.ne']

/-- The error is controlled by two radius shifts, independently of o. -/
theorem fraction_sandwich [Countable ι] [NeZero n] {w R : ℝ}
    (hw : P.C ⊆ Metric.ball 0 w) (hw₀ : 0 ≤ w)
    (hR : P.r+w < R) (o : Space n) :
    P.ratio * (1 + (-(P.r+w))/R)^n ≤ coveredFraction P.x P.r o R ∧
    coveredFraction P.x P.r o R ≤ P.ratio * (1 + (P.r+w)/R)^n := by
  have h : 0 < R := by linarith [P.r_pos]
  have hv : 0 < volume.real (Metric.ball o R) := by
    apply ENNReal.toReal_pos _ measure_ball_lt_top.ne
    exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr h)).ne'
  have t := P.occupied_volume hw o R
  rw [scale_shift o h (d := -(P.r+w)) (by linarith),
    scale_shift o h (d := P.r+w) (by linarith [P.r_pos]),← mul_assoc,← mul_assoc] at t
  exact ⟨(le_div_iff₀ hv).mpr t.1,(div_le_iff₀ hv).mpr t.2⟩

private theorem shift_limit (d : ℝ) :
    Tendsto (fun R : ℝ => P.ratio * (1+d/R)^n) atTop (𝓝 P.ratio) := by
  have t : Tendsto (fun R : ℝ => d/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa using ((t.const_add 1).pow n).const_mul P.ratio

/-- Every choice of observation centers gives the same limit. -/
theorem fraction_tendsto [Countable ι] [NeZero n] (o : ℝ → Space n) :
    Tendsto (fun R => coveredFraction P.x P.r (o R) R) atTop (𝓝 P.ratio) := by
  obtain ⟨w,hw⟩ := P.bounded.subset_ball 0
  have hw' : P.C ⊆ Metric.ball 0 (max 0 w) :=
    hw.trans (Metric.ball_subset_ball (le_max_right _ _))
  have h := (eventually_gt_atTop (P.r + max 0 w)).mono
    (fun R hR => P.fraction_sandwich hw' (le_max_left _ _) hR (o R))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (P.shift_limit (-(P.r + max 0 w))) (P.shift_limit (P.r + max 0 w))
    (h.mono fun _ e => e.1) (h.mono fun _ e => e.2)

end CellPacking
end Synergetics.Packing
end

