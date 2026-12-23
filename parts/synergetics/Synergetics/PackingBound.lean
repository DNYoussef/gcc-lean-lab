import Synergetics.PackingVolume
import Mathlib.MeasureTheory.Measure.Real

/-!
# Local volume certificates and asymptotic packing density

The unit of length here is the raw coordinate unit of Packing. The FCC
cell therefore has volume two. For an arbitrary packing of the same
balls, the proofs below reduce the density inequality to local hypotheses
on disjoint bounded cells and finite-range transfers. Construction of such
certificates for all saturated packings is a separate geometric problem.

Transfers move volume between nearby sites. Interior transfers
cancel in pairs, so only the boundary can distort the total.
The bound at a single site is two units of corrected volume.
The hypotheses in `ScoreCertificate` include this inequality, a
uniform budget per site and a common range for cells and transfers.

[Hales2005], Definition 1.2 and Lemma 1.3, uses corrected Voronoi
volumes in a saturated packing of unit balls. The local calculation
here works with disjoint measurable cells, gives an explicit shell
estimate and takes the upper limit at the origin. Obtaining
`fcc_density_bound` this way requires supplying the certificate.

References
[Hales2005] Thomas C. Hales.
A proof of the Kepler conjecture.
Annals of Mathematics 162, 1065-1185, 2005. doi:10.4007/annals.2005.162.1065
-/
set_option autoImplicit false
noncomputable section
namespace Synergetics.Packing

open MeasureTheory Set Filter Topology

/-- The packing and observation balls lie in three-dimensional Euclidean space. -/
abbrev Ambient := EuclideanSpace ℝ (Fin 3)
variable {ι : Type*}

/-- Every transfer between two sites of the same finite sample cancels. -/
theorem cancel_transfers (S : Finset ι) (f : ι → ι → ℝ)
    (h : ∀ i j, f i j = -f j i) : (∑ i ∈ S, ∑ j ∈ S, f i j) = 0 := by
  have eq : (∑ i ∈ S, ∑ j ∈ S, f i j) = -(∑ i ∈ S, ∑ j ∈ S, f i j) := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ S, -f j i :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_neg_distrib]
  linarith

/-- The only possible gain is paid by the sites just outside the sample. -/
theorem finite_score_bound [DecidableEq ι] (S T : Finset ι) (v : ι → ℝ) (f : ι → ι → ℝ)
    (A : ℝ) (sub : S ⊆ T) (skew : ∀ i j, f i j = -f j i)
    (localBound : ∀ i ∈ S, 2 ≤ v i + ∑ j ∈ T, f i j)
    (budget : ∀ j ∈ T \ S, (∑ i ∈ S, f i j) ≤ A) :
    2 * (S.card : ℝ) ≤ (∑ i ∈ S, v i) + ((T \ S).card : ℝ) * A := by
  have he := Finset.sum_le_sum localBound
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,Finset.sum_comm] at he
  -- Swap the summations so the inner transfers cancel and only the outer sites remain.
  have hc : (∑ j ∈ S, ∑ i ∈ S, f i j) = 0 := by
    rw [Finset.sum_comm]
    exact cancel_transfers S f skew
  have hb := Finset.sum_le_card_nsmul (T \ S) (fun j => ∑ i ∈ S, f i j) A budget
  rw [nsmul_eq_mul,Finset.sum_sdiff_eq_sub sub,hc,sub_zero] at hb
  linarith

/-- Volume of the unit observation ball. -/
def unitVolume : ℝ := volume.real (Metric.ball (0 : Ambient) 1)
/-- Volume of a single open packing ball in the chosen coordinates. -/
def sphereVolume : ℝ := volume.real (Metric.ball (0 : Ambient) radius)

/-- Translation preserves ball volume. At a nonnegative radius r the volume
is r cubed times the volume of the unit ball. -/
theorem ball_volume_scale (x : Ambient) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) = r^3 * unitVolume := by
  unfold Measure.real unitVolume
  rw [Measure.addHaar_ball volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr _)]
  rfl

/-- The open unit ball has positive volume. -/
theorem unitVolume_pos : 0 < unitVolume := by
  apply ENNReal.toReal_pos _ measure_ball_lt_top.ne
  exact (Metric.isOpen_ball.measure_pos volume
    (Metric.nonempty_ball.mpr (by norm_num : (0:ℝ) < 1))).ne'

/-- The real volume of a packing ball is nonnegative. -/
theorem sphereVolume_nonneg : 0 ≤ sphereVolume := ENNReal.toReal_nonneg

/-- Each index is one sphere center. Cells may have their boundaries
assigned by a tie-breaking rule. No assumption on a global density is made.
The local comparison uses finite neighbor lists. -/
structure ScoreCertificate (ι : Type*) where
  x : ι → Ambient
  separated : ∀ i j, i ≠ j → 2*radius ≤ dist (x i) (x j)
  cut : ℝ → Finset ι
  mem_cut : ∀ i R, i ∈ cut R ↔ dist (x i) 0 < R
  C : ι → Set Ambient
  measurable : ∀ i, MeasurableSet (C i)
  separateCells : ∀ i j, i ≠ j → Disjoint (C i) (C j)
  w : ℝ
  width : 0 ≤ w
  bounded : ∀ i, C i ⊆ Metric.ball (x i) w
  neighbors : ι → Finset ι
  near : ∀ i j, j ∈ neighbors i → dist (x j) (x i) ≤ w
  f : ι → ι → ℝ
  support : ∀ i j, j ∉ neighbors i → f i j = 0
  skew : ∀ i j, f i j = -f j i
  A : ℝ
  nonneg : 0 ≤ A
  budget : ∀ j, (∑ i ∈ neighbors j, |f j i|) ≤ A
  compatible : ∀ i, 2 ≤ volume.real (C i) + ∑ j ∈ neighbors i, f i j

namespace ScoreCertificate
variable (P : ScoreCertificate ι)

/-- Include every site whose packing ball could meet the observation ball. -/
def innerSites (R : ℝ) := P.cut (R + radius)
/-- Enlarge the inner cut by one transfer range. -/
def outerSites (R : ℝ) := P.cut (R + radius + P.w)
/-- The full radial allowance includes one range and two packing radii. -/
def widthCost : ℝ := radius + P.w + radius
/-- The part of the observation ball covered by open packing balls. -/
def occupied (R : ℝ) : Set Ambient :=
  (Metric.ball 0 R) ∩ (⋃ i, Metric.ball (P.x i) radius)
/-- Fraction of observation volume occupied by the packing. -/
def density (R : ℝ) : ℝ := volume.real (P.occupied R) / volume.real (Metric.ball (0 : Ambient) R)

/-- A nonnegative transfer range can only enlarge the cut. -/
theorem inner_subset (R : ℝ) : P.innerSites R ⊆ P.outerSites R := by
  intro i hi
  unfold innerSites at hi
  unfold outerSites
  rw [P.mem_cut] at hi ⊢
  linarith [P.width]

/-- A local bound on total absolute transfer controls all sample boundaries. -/
theorem boundary_budget (S : Finset ι) (j : ι) : (∑ i ∈ S, P.f i j) ≤ P.A := by
  classical
  calc
    -- Skew symmetry and the support condition restrict the sum to neighbors of j.
    _ = ∑ i ∈ S ∩ P.neighbors j, P.f i j := by
      symm
      apply Finset.sum_subset (Finset.inter_subset_left)
      intro i hi h
      have hn : i ∉ P.neighbors j := fun hh => h (Finset.mem_inter.mpr ⟨hi,hh⟩)
      rw [P.skew, P.support j i hn, neg_zero]
    _ ≤ ∑ i ∈ S ∩ P.neighbors j, |P.f j i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [P.skew]
      exact neg_le_abs _
    _ ≤ ∑ i ∈ P.neighbors j, |P.f j i| :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => abs_nonneg _)
    _ ≤ P.A := P.budget j

/-- Charge one budget per exterior site to bound the deficit of the inner cells. -/
theorem corrected_volume [DecidableEq ι] (R : ℝ) :
    2 * ((P.innerSites R).card : ℝ) ≤
      (∑ i ∈ P.innerSites R, volume.real (P.C i)) +
        ((P.outerSites R \ P.innerSites R).card : ℝ) * P.A := by
  apply finite_score_bound _ _ _ P.f _ (P.inner_subset R) P.skew _ (fun j _ => P.boundary_budget _ j)
  intro i hi
  -- Every neighbor of an inner site lies within the larger cut.
  have hsub : P.neighbors i ⊆ P.outerSites R := by
    intro j hj
    unfold innerSites at hi
    unfold outerSites
    rw [P.mem_cut] at hi ⊢
    linarith [P.near i j hj,dist_triangle (P.x j) (P.x i) 0]
  rw [← Finset.sum_subset hsub (fun j _ hj => P.support i j hj)]
  exact P.compatible i

/-- Union of the packing balls indexed by a finite set of sites. -/
def balls (S : Finset ι) : Set Ambient := ⋃ i ∈ S, Metric.ball (P.x i) radius

/-- Separation makes the volume of a finite union the site count times one ball volume. -/
theorem balls_volume (S : Finset ι) : volume.real (P.balls S) = (S.card : ℝ) * sphereVolume := by
  have hd : (↑S : Set ι).PairwiseDisjoint (fun i => Metric.ball (P.x i) radius) := by
    intro i _ j _ h
    apply Metric.ball_disjoint_ball
    simpa only [two_mul] using P.separated i j h
  have he (i : ι) : volume.real (Metric.ball (P.x i) radius) = sphereVolume := by
    unfold sphereVolume
    rw [ball_volume_scale _ radius_pos.le, ball_volume_scale _ radius_pos.le]
  unfold balls
  rw [measureReal_biUnion_finset hd (fun _ _ => Metric.isOpen_ball.measurableSet)
    (fun _ _ => measure_ball_lt_top.ne)]
  simp only [he,Finset.sum_const,nsmul_eq_mul]

/-- The inner cells fit disjointly inside the enlarged observation ball. -/
theorem inner_cells (R : ℝ) :
    (∑ i ∈ P.innerSites R, volume.real (P.C i)) ≤
      volume.real (Metric.ball (0 : Ambient) (R+P.widthCost)) := by
  have hd : (↑(P.innerSites R) : Set ι).PairwiseDisjoint P.C :=
    fun i _ j _ hij => P.separateCells i j hij
  -- Each cell has finite measure by the common radius bound.
  have hf (i : ι) : volume (P.C i) ≠ ⊤ :=
    measure_ne_top_of_subset (P.bounded i) measure_ball_lt_top.ne
  rw [← measureReal_biUnion_finset hd (fun i _ => P.measurable i) (fun i _ => hf i)]
  apply measureReal_mono _ measure_ball_lt_top.ne
  intro y hy
  obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp hy
  have hs := (P.mem_cut i (R+radius)).mp hi
  have hc := Metric.mem_ball.mp (P.bounded _ h)
  rw [Metric.mem_ball,widthCost]
  linarith [radius_pos,dist_triangle y (P.x i) 0]

/-- Full packing balls at the inner sites cover the observed portion of the packing. -/
theorem occupied_bound (R : ℝ) :
    volume.real (P.occupied R) ≤ ((P.innerSites R).card : ℝ) * sphereVolume := by
  -- Bound covered volume using whole balls even when they cross the observation boundary.
  have sub : P.occupied R ⊆ P.balls (P.innerSites R) := by
    rintro y ⟨hy,h⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    have hm : i ∈ P.innerSites R := by
      rw [innerSites,P.mem_cut]
      rw [Metric.mem_ball,dist_comm] at hi
      linarith [Metric.mem_ball.mp hy, dist_triangle (P.x i) y 0]
    exact Set.mem_iUnion₂.mpr ⟨i,hm,hi⟩
  have out : P.balls (P.innerSites R) ⊆ Metric.ball 0 (R+radius+radius) := by
    intro y hy
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp hy
    rw [Metric.mem_ball]
    linarith [(P.mem_cut i (R+radius)).mp hi,Metric.mem_ball.mp h,dist_triangle y (P.x i) 0]
  rw [← P.balls_volume]
  exact measureReal_mono sub (measure_ne_top_of_subset out measure_ball_lt_top.ne)

/-- The balls of the exterior sites lie in a shell of fixed width.
This bounds the boundary contribution without assuming a growth law. -/
theorem boundary_shell [DecidableEq ι] (R : ℝ) :
    ((P.outerSites R \ P.innerSites R).card : ℝ) * sphereVolume +
    volume.real (Metric.ball (0 : Ambient) R) ≤
      volume.real (Metric.ball (0 : Ambient) (R+P.widthCost)) := by
  let S := P.outerSites R \ P.innerSites R
  -- A ball crossing into the observation ball would put its site in the inner cut.
  have hd : Disjoint (P.balls S) (Metric.ball 0 R) := by
    rw [Set.disjoint_left]
    intro y hy h
    obtain ⟨i,hi,hi'⟩ := Set.mem_iUnion₂.mp hy
    apply (Finset.mem_sdiff.mp hi).2
    rw [innerSites,P.mem_cut]
    rw [Metric.mem_ball,dist_comm] at hi'
    linarith [Metric.mem_ball.mp h,dist_triangle (P.x i) y 0]
  -- The outer cut leaves room for one last packing radius.
  have hs : P.balls S ⊆ Metric.ball 0 (R+P.widthCost) := by
    intro y hy
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp hy
    have ht := (P.mem_cut i (R+radius+P.w)).mp (Finset.mem_sdiff.mp hi).1
    rw [Metric.mem_ball,widthCost]
    linarith [Metric.mem_ball.mp h,dist_triangle y (P.x i) 0]
  have hR : Metric.ball (0 : Ambient) R ⊆ Metric.ball 0 (R+P.widthCost) := by
    apply Metric.ball_subset_ball
    unfold widthCost
    linarith [radius_pos,P.width]
  rw [← P.balls_volume,← measureReal_union hd Metric.isOpen_ball.measurableSet
    (measure_ne_top_of_subset hs measure_ball_lt_top.ne) measure_ball_lt_top.ne]
  exact measureReal_mono (Set.union_subset hs hR) measure_ball_lt_top.ne

/-- The error is bounded by a constant times the volume of a fixed-width shell. -/
theorem volume_bound (R : ℝ) :
    2 * volume.real (P.occupied R) ≤
      sphereVolume * volume.real (Metric.ball (0 : Ambient) (R+P.widthCost)) +
      P.A * (volume.real (Metric.ball (0 : Ambient) (R+P.widthCost)) -
        volume.real (Metric.ball (0 : Ambient) R)) := by
  classical
  -- Combine the corrected cell count with both geometric volume estimates.
  have h := mul_le_mul_of_nonneg_left (P.corrected_volume R) sphereVolume_nonneg
  have hh := mul_le_mul_of_nonneg_left (P.inner_cells R) sphereVolume_nonneg
  have hb := mul_le_mul_of_nonneg_left (P.boundary_shell R) P.nonneg
  linarith only [h,hh,hb,P.occupied_bound R]

/-- The finite-radius upper estimate includes a charge for the outer shell. -/
def upper (R : ℝ) : ℝ :=
  (sphereVolume * (1 + P.widthCost/R)^3 + P.A * ((1 + P.widthCost/R)^3 - 1))/2

/-- Explicit finite-radius density estimate. -/
theorem density_bound {R : ℝ} (hr : 0 < R) : P.density R ≤ P.upper R := by
  have pos : 0 ≤ R + P.widthCost := by unfold widthCost; linarith [P.width,radius_pos]
  -- Express the enlarged volume as a multiple of the positive observation volume.
  have scale : volume.real (Metric.ball (0:Ambient) (R+P.widthCost)) =
      (1+P.widthCost/R)^3 * volume.real (Metric.ball (0:Ambient) R) := by
    rw [ball_volume_scale _ pos,ball_volume_scale _ hr.le,← mul_assoc,←mul_pow,
      add_mul,one_mul, div_mul_cancel₀ _ hr.ne']
  have vpos : 0 < volume.real (Metric.ball (0:Ambient) R) := by
    rw [ball_volume_scale _ hr.le]
    exact mul_pos (pow_pos hr _) unitVolume_pos
  have h := P.volume_bound R
  rw [scale] at h
  unfold density upper
  rw [div_le_iff₀ vpos]
  linarith only [h]

/-- The relative shell thickness tends to zero, leaving half a packing ball volume. -/
theorem upper_tendsto : Tendsto P.upper atTop (𝓝 (sphereVolume/2)) := by
  have h : Tendsto (fun R:ℝ => P.widthCost / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hg : Tendsto (fun R:ℝ => (1+P.widthCost/R)^3) atTop (𝓝 (1:ℝ)) := by
    simpa using (h.const_add 1).pow 3
  have hn := ((hg.const_mul sphereVolume).add ((hg.sub_const 1).const_mul P.A)).div_const 2
  simpa only [upper, mul_one, sub_self,mul_zero, add_zero] using hn

/-- No assumption that the density itself has a limit. -/
theorem density_limsup : limsup P.density atTop ≤ sphereVolume / 2 := by
  have hu : P.density ≤ᶠ[atTop] P.upper :=
    (eventually_gt_atTop (0:ℝ)).mono fun _ h => P.density_bound h
  exact (limsup_le_limsup hu (isCoboundedUnder_le_of_le _ (x:=(0:ℝ))
    (fun _ => div_nonneg measureReal_nonneg measureReal_nonneg))
    P.upper_tendsto.isBoundedUnder_le).trans_eq P.upper_tendsto.limsup_eq

/-- The certificate bounds the upper density by the exact FCC value. The outstanding
geometric task is to supply such certificates for general saturated packings. -/
theorem fcc_density_bound :
    limsup P.density atTop ≤ Real.pi / (3 * Real.sqrt 2) := by
  -- Substitute the cell volume and the FCC ball fraction in these coordinates.
  have hv := fraction_of_ball_volume (fcc_ball_volume 0)
  have hc : volume.real cell = 2 := by rw [Measure.real,cell_volume]; norm_num
  rw [hc] at hv
  exact P.density_limsup.trans_eq hv

end ScoreCertificate
end Synergetics.Packing
end
