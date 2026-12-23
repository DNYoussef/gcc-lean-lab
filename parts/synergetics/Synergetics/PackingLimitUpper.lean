import Synergetics.PackingLimitKernel
import Synergetics.PackingLimitExamples

/-!
# A Euclidean packing upper bound from a positive-type test function

Take a positive packing radius r. Centers at distinct indices are at least 2r apart.
A finite cover of a closed observation ball by open radius-r balls then allows at
most one index per covering ball. The background radius exceeds the observation
radius by three packing radii. We remove the fixed truncation radius in the
background estimate after sending the observation radius to infinity.

In positive dimension, count every center within R + r of the observer.
Assume a normalized integrable kernel with a continuous Hilbert space Gram
representation. Also require that the kernel be nonpositive from distance 2r
onwards. Then `density_limsup` bounds the upper occupied fraction by the
kernel value at zero times one ball's volume. The observer may move with R.

The direct comparison is [CohnZhao2013], Theorem 3.3, pp. 8-9.
Their signed measure uses a growing buffer. Here the background
extends 2r past the sampled centers and a second limit removes the
integration cutoff. For the earlier Fourier version see
[CohnElkies2003], Theorem 3.1. In dimension eight `kernel_bound`
still assumes a kernel of height one. [Viazovska2017], Theorem 1,
proves the sharp bound unconditionally.

References
[CohnZhao2013] Henry Cohn and Yufei Zhao.
Sphere packing bounds via spherical codes.
Preprint, version 2, 2013. arxiv:1212.5966

[CohnElkies2003] Henry Cohn and Noam Elkies.
New upper bounds on sphere packings I.
Author version 3, 2003. arxiv:math/0110009

[Viazovska2017] Maryna S. Viazovska.
The sphere packing problem in dimension 8.
Annals of Mathematics 185, 991-1015, 2017. doi:10.4007/annals.2017.185.3.7
-/
set_option autoImplicit false
noncomputable section
namespace Synergetics.Packing
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace

variable {n : ℕ} {r : ℝ} {ι : Type*} (x : ι → Space n)
  (hr : 0 < r) (sep : ∀ i j, i ≠ j → 2*r ≤ dist (x i) (x j))

include hr sep in
/-- A bounded sample has finitely many separated centers. -/
theorem finite_centers (o : Space n) (T : ℝ) :
    {i | dist (x i) o < T}.Finite := by
  -- Cover the closed window by finitely many open balls of radius r.
  obtain ⟨t,_,ht,h⟩ := (isCompact_closedBall o T).finite_cover_balls hr
  let A := {i | dist (x i) o < T}
  have pick (i : A) : ∃ y : t, dist (x i.val) y.val < r := by
    obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp (h (mem_closedBall.mpr (le_of_lt i.property)))
    exact ⟨⟨y,hy⟩,mem_ball.mp hm⟩
  choose f hf using pick
  -- Separation forces each covering ball to contain at most one center.
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have u := sep i.val j.val (fun g => ne (Subtype.ext g))
    have a := hf i
    have b := hf j
    rw [e] at a
    rw [dist_comm] at b
    linarith [dist_triangle (x i.val) (f j).val (x j.val)]
  letI : Finite t := finite_coe_iff.mpr ht
  exact finite_coe_iff.mp (Finite.of_injective f inj)

include sep in
/-- Bound the occupied volume by counting the balls that can meet the observation window. -/
private theorem occupied_sample {S : Finset ι} {o : Space n} {R : ℝ}
    (hs : ∀ i, i ∈ S ↔ dist (x i) o < R+r) :
    volume.real (occupiedSet x r o R) ≤ S.card * volume.real (ball (0 : Space n) r) := by
  let U := ⋃ i ∈ S, ball (x i) r
  -- A ball meeting the window has its center within R + r.
  have s : occupiedSet x r o R ⊆ U := by
    rintro y ⟨hy,h⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    refine mem_iUnion₂.mpr ⟨i,(hs i).mpr ?_,hi⟩
    rw [mem_ball,dist_comm] at hi
    linarith [mem_ball.mp hy,dist_triangle (x i) y o]
  have b : U ⊆ ball o (R+r+r) := by
    intro y hy
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hy
    rw [mem_ball]
    linarith [(hs i).mp hi,mem_ball.mp h,dist_triangle y (x i) o]
  -- Sum the volumes of the disjoint open balls in the enlarged sample.
  have hd : (↑S : Set ι).PairwiseDisjoint (fun i => ball (x i) r) := by
    intro i _ j _ h
    apply ball_disjoint_ball
    simpa only [two_mul] using sep i j h
  refine le_trans (measureReal_mono s (measure_ne_top_of_subset b measure_ball_lt_top.ne)) ?_
  have ev (i : ι) : volume.real (ball (x i) r) = volume.real (ball (0 : Space n) r) := by
    rw [Measure.real,Measure.real,Measure.addHaar_ball_center]
  unfold U
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)]
  simp only [ev,Finset.sum_const,nsmul_eq_mul,le_refl]

namespace PackingKernel
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : PackingKernel n r H)

include hr sep in
/-- Apply the kernel estimate to all centers within R + r. -/
theorem occupied_bound (o : Space n) (R : ℝ) {d : ℝ} (hd : 2*r ≤ d) :
    volume.real (occupiedSet x r o R) ≤
    P.K 0 * (volume.real (ball o (R+3*r-d)) * P.partialMass d +
       (volume.real (ball o (R+3*r)) - volume.real (ball o (R+3*r-d))) * P.absoluteMass) *
      volume.real (ball (0 : Space n) r) := by
  -- Sample the centers before applying the background estimate at R + 3r.
  let S := (finite_centers x hr sep o (R+r)).toFinset
  have hs (i) : i ∈ S ↔ dist (x i) o < R+r := by simp [S]
  have b := P.sample_bound x sep S o (T := R+3*r) (fun i hi => by linarith [(hs i).mp hi])
  have e := P.background_energy o (R+3*r) hd (by linarith)
  exact le_trans (occupied_sample x sep hs)
    (mul_le_mul_of_nonneg_right (b.trans (mul_le_mul_of_nonneg_left e P.positive.le))
      measureReal_nonneg)

/-- The bound on the fraction at fixed cutoff d and observation radius R. -/
def upper (d R : ℝ) := P.K 0 * ((1+(3*r-d)/R)^n * P.partialMass d +
    ((1+3*r/R)^n - (1+(3*r-d)/R)^n) * P.absoluteMass) * volume.real (ball (0 : Space n) r)

include hr sep in
/-- For R larger than the cutoff, divide the sample estimate by the window volume. -/
theorem finite_upper [NeZero n] (o : Space n) {d R : ℝ} (hd : 2*r ≤ d) (hR : d < R) :
    coveredFraction x r o R ≤ P.upper d R := by
  have h : 0 < R := by linarith
  have hv : 0 < volume.real (ball o R) := by
    apply ENNReal.toReal_pos _ measure_ball_lt_top.ne
    exact (isOpen_ball.measure_pos volume (nonempty_ball.mpr h)).ne'
  -- Express both shifted ball volumes as multiples of the observation volume.
  have e := P.occupied_bound x hr sep o R hd
  rw [show R+3*r-d = R+(3*r-d) by ring,CellPacking.scale_shift o h (d := 3*r-d)
    (by linarith),CellPacking.scale_shift o h (d := 3*r) (by linarith)] at e
  rw [coveredFraction,div_le_iff₀ hv,upper]
  exact e.trans_eq (by ring)


omit [CompleteSpace H] in
/-- At fixed cutoff, the outer shell takes a vanishing share of the volume. -/
theorem upper_tendsto (d : ℝ) :
    Tendsto (P.upper d) atTop (𝓝 (P.K 0 * P.partialMass d * volume.real (ball (0 : Space n) r))) := by
  -- Each fixed radial shift becomes negligible after division by R.
  have h (a : ℝ) : Tendsto (fun R : ℝ => (1+a/R)^n) atTop (𝓝 1) := by
    have t : Tendsto (fun R : ℝ => a/R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (t.const_add 1).pow n
  have t := (((h (3*r-d)).mul_const (P.partialMass d)).add
    (((h (3*r)).sub (h (3*r-d))).mul_const P.absoluteMass)).const_mul (P.K 0)
  simpa only [upper,one_mul,sub_self,zero_mul,add_zero] using
    t.mul_const (volume.real (ball (0 : Space n) r))

include hr sep in
/-- The upper density bound applies to arbitrary separated sets of centers
and to arbitrary choices of the observation center at each radius. -/
theorem density_limsup [NeZero n] (o : ℝ → Space n) :
    limsup (fun R => coveredFraction x r (o R) R) atTop ≤
      P.K 0 * volume.real (ball (0 : Space n) r) := by
  -- Let the truncated integral approach the unit mass of the kernel.
  have t : Tendsto (fun d => P.K 0 * P.partialMass d * volume.real (ball (0 : Space n) r))
      atTop (𝓝 (P.K 0 * volume.real (ball (0 : Space n) r))) := by
    simpa only [mul_one] using
      (P.partialMass_tendsto.const_mul (P.K 0)).mul_const (volume.real (ball (0 : Space n) r))
  apply ge_of_tendsto t
  filter_upwards [eventually_ge_atTop (2*r)] with d hd
  -- For this fixed cutoff the same estimate holds at every observer location.
  have h : (fun R => coveredFraction x r (o R) R) ≤ᶠ[atTop] P.upper d :=
    (eventually_gt_atTop d).mono fun R hR => P.finite_upper x hr sep (o R) hd hR
  exact (limsup_le_limsup h (isCoboundedUnder_le_of_le _ (x := (0:ℝ))
    (fun _ => div_nonneg measureReal_nonneg measureReal_nonneg))
    (P.upper_tendsto d).isBoundedUnder_le).trans_eq (P.upper_tendsto d).limsup_eq

end PackingKernel

namespace E8

/-- This is a conditional step. To conclude the E₈ upper bound it remains
to supply an actual test function together with the Gram and sign proofs. -/
theorem kernel_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P : PackingKernel 8 radius H) (exactHeight : P.K 0 = 1)
    (y : ι → Space 8) (h : ∀ i j, i ≠ j → 2*radius ≤ dist (y i) (y j))
    (o : ℝ → Space 8) :
    limsup (fun R => coveredFraction y radius (o R) R) atTop ≤ Real.pi^4 / 384 := by
  simpa only [exactHeight,one_mul,ball_volume] using P.density_limsup y radius_pos h o

end E8
end Synergetics.Packing
end
