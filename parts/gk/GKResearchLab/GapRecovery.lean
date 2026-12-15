import GKRelatives.CantorCalculus
import Mathlib.Analysis.NormedSpace.FunctionSeries

/-!
# Recovering the jumps invisible to Cantor mass differentiation

For points a ≤ b of Cantor's set, integrate a continuous mass derivative
over [a,b] and add the endpoint differences across gaps in [a,b].
The recovery formula below covers absolutely summable jumps, with finite
and time-scale specializations. We do not differentiate an infinite series
of step functions term by term.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace GK.Fractal

variable {a b x : ℝ} {f g : ℝ → ℝ}

/-- The increment missed by the staircase at a jump. The value is zero
at right-dense points. Each gap has exactly one left endpoint. -/
def gapJump (f : ℝ → ℝ) (u : ↥cantorSet) : ℝ :=
  f (Hilger.sigma cantorTime u) - f u

/-- Add one height after the point u. A nonzero height will only be
used when u has a strictly larger time-scale successor. -/
def gapTerm (j : ↥cantorSet → ℝ) (u : ↥cantorSet) (x : ℝ) : ℝ :=
  if (u : ℝ) < x then j u else 0

/-- The cumulative sum of jumps strictly before x. -/
def gapSum (j : ↥cantorSet → ℝ) (x : ℝ) : ℝ :=
  ∑' u, gapTerm j u x

variable {j : ↥cantorSet → ℝ}

private theorem gapTerm_zero (u : ↥cantorSet)
    (h : Hilger.sigma cantorTime u = u → j u = 0) (hx : x ∈ cantorSet) :
    HasMassDerivAt (gapTerm j u) 0 x := by
  refine hasMass_iff.mpr ⟨hx, tendsto_const_nhds.congr' ?_⟩
  rcases (Hilger.le_sigma cantorTime u).eq_or_lt with hσ|hσ
  · simp [gapTerm, h hσ.symm]
  rcases lt_or_ge (u : ℝ) x with hlt|hle
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hlt)] with y hy
    simp [gapTerm, hlt, show (u : ℝ) < y from hy]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hle.trans_lt hσ)),
      self_mem_nhdsWithin] with y hy hyC
    have hn : ¬ (u : ℝ) < y := fun h' =>
      (not_le.mpr (show y < Hilger.sigma cantorTime u from hy))
        (Hilger.sigma_le cantorTime hyC.1 h')
    simp [gapTerm, hn, not_lt.mpr hle]

private theorem gapTerm_jump (u v : ↥cantorSet)
    (h : Hilger.sigma cantorTime u = u → j u = 0) :
    gapJump (gapTerm j u) v = if u = v then j u else 0 := by
  rw [gapJump, gapTerm, gapTerm]
  rcases lt_trichotomy (u : ℝ) (v : ℝ) with hlt|he|hgt
  · have hne : u ≠ v := fun h' => hlt.ne (congrArg Subtype.val h')
    simp [hlt, hlt.trans_le (Hilger.le_sigma cantorTime v), hne]
  · obtain rfl := Subtype.ext he
    rcases (Hilger.le_sigma cantorTime u).eq_or_lt with hσ|hσ
    · simp [h hσ.symm]
    · simp [hσ]
  · have hne : u ≠ v := fun h' => hgt.ne (congrArg Subtype.val h'.symm)
    simp [not_lt.mpr hgt.le, not_lt.mpr (Hilger.sigma_le cantorTime u.2 hgt), hne]

private theorem gapTerm_bound (j : ↥cantorSet → ℝ) (u : ↥cantorSet) (x : ℝ) :
    ‖gapTerm j u x‖ ≤ |j u| := by
  rw [Real.norm_eq_abs, gapTerm]
  split <;> simp

private theorem gapTerm_summable (hj : Summable j) (x : ℝ) :
    Summable (fun u => gapTerm j u x) :=
  Summable.of_norm_bounded hj.abs (fun u => gapTerm_bound j u x)

private theorem gapSum_cont (hj : Summable j)
    (hz : ∀ u : ↥cantorSet, Hilger.sigma cantorTime u = u → j u = 0) :
    ContinuousOn (gapSum j) cantorSet :=
  continuousOn_tsum (fun u _ hx => (gapTerm_zero u (hz u) hx).continuous)
    hj.abs (fun u x _ => gapTerm_bound j u x)

private theorem gapSum_mono (hj : Summable j) (hn : ∀ u, 0 ≤ j u) :
    Monotone (gapSum j) := by
  intro x y hxy
  apply (gapTerm_summable hj x).tsum_le_tsum _ (gapTerm_summable hj y)
  intro u
  by_cases h : (u : ℝ) < x
  · simp [gapTerm, h.trans_le hxy, h]
  · simp only [gapTerm, if_neg h]
    split <;> simp [hn]

private theorem gapSum_jump (hj : Summable j)
    (hz : ∀ u : ↥cantorSet, Hilger.sigma cantorTime u = u → j u = 0) (v : ↥cantorSet) :
    gapJump (gapSum j) v = j v := by
  rw [gapJump, gapSum, gapSum, ← (gapTerm_summable hj _).tsum_sub (gapTerm_summable hj _)]
  change ∑' u, gapJump (gapTerm j u) v = j v
  simp_rw [fun u => gapTerm_jump u v (hz u)]
  rw [tsum_eq_single v (fun u h => if_neg h), if_pos rfl]

private theorem partial_zero (s : Finset ↥cantorSet)
    (hz : ∀ u : ↥cantorSet, Hilger.sigma cantorTime u = u → j u = 0)
    (hx : x ∈ cantorSet) :
    HasMassDerivAt (fun t => ∑ u ∈ s, gapTerm j u t) 0 x := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, HasMassDerivAt] using
      And.intro hx (Staircase.hasD_const clock cantorSet x 0)
  | @insert u s hu ih =>
    simp only [Finset.sum_insert hu]
    exact ⟨hx, by simpa only [add_zero] using ((gapTerm_zero u (hz u) hx).2.add ih.2)⟩

private theorem partial_jump (s : Finset ↥cantorSet)
    (hz : ∀ u : ↥cantorSet, Hilger.sigma cantorTime u = u → j u = 0) (v : ↥cantorSet) :
    gapJump (fun t => ∑ u ∈ s, gapTerm j u t) v =
      if v ∈ s then j v else 0 := by
  rw [gapJump, ← Finset.sum_sub_distrib]
  change ∑ u ∈ s, gapJump (gapTerm j u) v = _
  simp_rw [fun u => gapTerm_jump u v (hz u)]
  exact Finset.sum_ite_eq' _ _ _


/-- One-sided comparison for mass-flat paths, allowing a continuous monotone
budget V to pay for positive changes at gaps. The supremum argument adapts
the zero-derivative comparison in CantorCalculus. -/
theorem flat_comparison {V : ℝ → ℝ}
    (hd : ∀ x ∈ cantorSet, HasMassDerivAt f 0 x)
    (hc : ContinuousOn V cantorSet) (hm : Monotone V)
    (hJ : ∀ u, gapJump f u ≤ gapJump V u)
    (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a ≤ b) :
    f b - f a ≤ V b - V a := by
  by_contra! h
  let ε := ((f b - f a) - (V b - V a)) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr h)
  let S := {x | x ∈ cantorSet ∩ Icc a b ∧
    f x ≤ f a + (V x - V a) + ε * (stair x - stair a)}
  have hf : ContinuousOn f (cantorSet ∩ Icc a b) :=
    (show ContinuousOn f cantorSet from fun x hx => (hd x hx).continuous).mono inter_subset_left
  have hl : ContinuousOn (fun x => f a + (V x - V a) + ε * (stair x - stair a))
      (cantorSet ∩ Icc a b) :=
    (continuousOn_const.add ((hc.mono inter_subset_left).sub continuousOn_const)).add
      (continuous_const.mul (stair_cont.sub continuous_const)).continuousOn
  have hS : IsClosed S :=
    (isClosed_cantorSet.inter isClosed_Icc).isClosed_le hf hl
  have hn : S.Nonempty := ⟨a,⟨ha,left_mem_Icc.mpr hab⟩,by simp⟩
  have hu : BddAbove S := ⟨b,fun _ hy => hy.1.2.2⟩
  let u := sSup S
  have hs : u ∈ S := hS.csSup_mem hn hu
  have huC := hs.1.1
  have hau := hs.1.2.1
  have hline := hs.2
  have hub : u < b := by
    refine lt_of_le_of_ne hs.1.2.2 ?_
    intro heq
    rw [heq] at hline
    have hh : ε*(stair b - stair a) ≤ ε :=
      mul_le_of_le_one_right he.le (by linarith [(stair_range b).2,(stair_range a).1])
    linarith [show 2*ε = f b - f a - (V b - V a) by unfold ε; ring]
  suffices ∃ v ∈ S, u < v by
    obtain ⟨v,hv,huv⟩ := this
    exact (not_le.mpr huv) (le_csSup hu hv)
  rcases (Hilger.le_sigma cantorTime u).eq_or_lt with hσ|hσ
  · haveI := Hilger.right_dense cantorTime hb hub hσ.symm
    have hsub : 𝓝[cantorTime.carrier ∩ Ioi u] u ≤ 𝓝[cantorSet \ {u}] u :=
      nhdsWithin_mono u (fun _ hy => ⟨hy.1, (show u < _ from hy.2).ne'⟩)
    have hslp := ((hasMass_iff.mp (hd u huC)).2.mono_left hsub).eventually (gt_mem_nhds he)
    have hn' := (eventually_vary u).filter_mono hsub
    obtain ⟨v,⟨⟨⟨hv,hv'⟩,hvb⟩,hne⟩,hsl⟩ :=
      (((eventually_mem_nhdsWithin.and
        (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hub))).and hn').and hslp).exists
    change u < v at hv'
    change v < b at hvb
    have hp := sub_pos.mpr (lt_of_le_of_ne (stair_mono hv'.le) (Ne.symm hne))
    have hh : f v - f u < ε * (stair v - stair u) := (div_lt_iff₀ hp).mp hsl
    exact ⟨v,⟨⟨hv,hau.trans hv'.le,hvb.le⟩,by linarith [hm hv'.le]⟩,hv'⟩
  · have hgap : f (Hilger.sigma cantorTime u) - f u ≤
        V (Hilger.sigma cantorTime u) - V u := hJ ⟨u,huC⟩
    exact ⟨Hilger.sigma cantorTime u,
      ⟨⟨Hilger.sigma_mem cantorTime huC,hau.trans hσ.le,Hilger.sigma_le cantorTime hb hub⟩,by
        rw [jump_same_mass u]
        linarith⟩,hσ⟩


private theorem gapSum_sub {k : ↥cantorSet → ℝ} (hj : Summable j) (hk : Summable k) (x : ℝ) :
    gapSum (fun u => j u - k u) x = gapSum j x - gapSum k x := by
  simp only [gapSum]
  rw [← (gapTerm_summable hj x).tsum_sub (gapTerm_summable hk x)]
  apply tsum_congr
  intro u
  simp only [gapTerm]
  split <;> simp

private theorem flat_le_gapSum (hd : ∀ x ∈ cantorSet, HasMassDerivAt f 0 x)
    (hj : Summable j) (he : ∀ u, gapJump f u = j u)
    (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a ≤ b) :
    f b - f a ≤ gapSum j b - gapSum j a := by
  let k := fun u => |j u|
  let m := fun u => j u - k u
  have hk : Summable k := hj.abs
  have hm : Summable m := hj.sub hk
  have hz (u : ↥cantorSet) (h : Hilger.sigma cantorTime u = u) : j u = 0 := by
    rw [← he, gapJump, h, sub_self]
  have hkz (u : ↥cantorSet) (h : Hilger.sigma cantorTime u = u) : k u = 0 := by
    simp [k, hz u h]
  have hmz (u : ↥cantorSet) (h : Hilger.sigma cantorTime u = u) : m u = 0 := by
    simp [m, hz u h, hkz u h]
  have hlim : (f b - gapSum m b) - (f a - gapSum m a) ≤ gapSum k b - gapSum k a := by
    refine le_of_tendsto
      (((gapTerm_summable hm b).hasSum.const_sub (f b)).sub
        ((gapTerm_summable hm a).hasSum.const_sub (f a))) ?_
    refine Eventually.of_forall (fun s => ?_)
    let p := fun x => ∑ u ∈ s, gapTerm m u x
    have hd' (x : ℝ) (hx : x ∈ cantorSet) :
        HasMassDerivAt (fun t => f t - p t) 0 x := by
      simpa only [sub_zero] using (hd x hx).sub (partial_zero s hmz hx)
    apply flat_comparison hd' (gapSum_cont hk hkz) (gapSum_mono hk (fun u => abs_nonneg _))
      _ ha hb hab
    intro u
    rw [gapSum_jump hk hkz]
    have hp : gapJump (fun t => f t - p t) u = gapJump f u - gapJump p u := by
      simp only [gapJump]
      ring
    rw [hp, he, show gapJump p u = _ from partial_jump s hmz u]
    split
    · exact le_of_eq (sub_sub_cancel _ _)
    · rw [sub_zero]
      exact le_abs_self _
  rw [show gapSum m b = _ from gapSum_sub hj hk b, show gapSum m a = _ from gapSum_sub hj hk a] at hlim
  linarith

/-- Absolute summability of the jumps suffices for exact recovery.
No differentiability of the infinite cumulative jump sum is assumed. -/
theorem summable_gap_recovery (hg : ContinuousOn g cantorSet)
    (hd : ∀ x ∈ cantorSet, HasMassDerivAt f (g x) x)
    (hj : Summable (gapJump f)) (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a ≤ b) :
    f b - f a = massIntegral g a b + (gapSum (gapJump f) b - gapSum (gapJump f) a) := by
  let h := fun t => f t - massIntegral g a t
  have hd' (x : ℝ) (hx : x ∈ cantorSet) : HasMassDerivAt h 0 x := by
    simpa only [sub_self] using (hd x hx).sub (firstFTC hg a hx)
  have he (u : ↥cantorSet) : gapJump h u = gapJump f u := by
    have hp := compatible_iff_jumps.mp (mass_primitive_compatible hg a) u u.2
    simp only [h, gapJump, ← hp]
    ring
  have hup := flat_le_gapSum hd' hj he ha hb hab
  have hd'' (x : ℝ) (hx : x ∈ cantorSet) : HasMassDerivAt (fun t => 0 - h t) 0 x := by
    exact ⟨hx, by simpa only [sub_zero] using
      (Staircase.hasD_const clock cantorSet x 0).sub (hd' x hx).2⟩
  have hn (u : ↥cantorSet) : gapJump (fun t => 0 - h t) u = -gapJump f u := by
    rw [← he u]
    simp only [gapJump]
    ring
  have hdown := flat_le_gapSum hd'' hj.neg hn ha hb hab
  have hneg (x : ℝ) : gapSum (fun u => -gapJump f u) x = -gapSum (gapJump f) x := by
    rw [gapSum, gapSum, ← tsum_neg]
    apply tsum_congr
    intro u
    simp only [gapTerm]
    split <;> simp
  rw [hneg, hneg] at hdown
  have hflat : massIntegral g a a = 0 := by simp [massIntegral]
  dsimp only [h] at hup hdown
  linarith


/-- The gap contributions for an oriented interval with a ≤ b.
The jump at a belongs to the interval, and the jump at b does not. -/
def gapOn (f : ℝ → ℝ) (a b : ℝ) (u : ↥cantorSet) : ℝ :=
  if a ≤ (u : ℝ) ∧ (u : ℝ) < b then gapJump f u else 0

theorem gapOn_summable (hj : Summable (gapJump f)) (a b : ℝ) : Summable (gapOn f a b) := by
  apply Summable.of_norm_bounded hj.abs
  intro u
  rw [Real.norm_eq_abs, gapOn]
  split <;> simp

theorem gap_recovery (hg : ContinuousOn g cantorSet)
    (hd : ∀ x ∈ cantorSet, HasMassDerivAt f (g x) x)
    (hj : Summable (gapJump f)) (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a ≤ b) :
    f b - f a = massIntegral g a b + ∑' u, gapOn f a b u := by
  rw [summable_gap_recovery hg hd hj ha hb hab, gapSum, gapSum,
    ← (gapTerm_summable hj b).tsum_sub (gapTerm_summable hj a)]
  congr 1
  apply tsum_congr
  intro u
  rcases lt_or_ge (u : ℝ) a with h|h
  · simp [gapTerm, h, h.trans_le hab, gapOn, not_le.mpr h]
  · simp [gapTerm, gapOn, h, not_lt.mpr h]

/-- Finite reconstruction needs values only on the active gaps.
A finite superset of the nonzero jumps works just as well. -/
theorem finite_gap_recovery (hg : ContinuousOn g cantorSet)
    (hd : ∀ x ∈ cantorSet, HasMassDerivAt f (g x) x)
    (s : Finset ↥cantorSet) (hs : ∀ u ∉ s, gapJump f u = 0)
    (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a ≤ b) :
    f b - f a = massIntegral g a b +
      ∑ u ∈ s.filter (fun u : ↥cantorSet => a ≤ (u : ℝ) ∧ (u : ℝ) < b), gapJump f u := by
  rw [gap_recovery hg hd (summable_of_ne_finset_zero hs) ha hb hab, Finset.sum_filter]
  exact congrArg (_ + ·) (tsum_eq_sum (fun u hu => by simp [gapOn, hs u hu]))

/-- Keeping finitely many jumps incurs at most the omitted total variation
of the jumps within this interval. -/
theorem gap_truncation (hg : ContinuousOn g cantorSet)
    (hd : ∀ x ∈ cantorSet, HasMassDerivAt f (g x) x)
    (hj : Summable (gapJump f)) (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a ≤ b)
    (s : Finset ↥cantorSet) :
    |f b - f a - (massIntegral g a b + ∑ u ∈ s, gapOn f a b u)| ≤
      ∑' u : ↥(s : Set ↥cantorSet)ᶜ, |gapOn f a b u| := by
  have h := gapOn_summable hj a b
  rw [gap_recovery hg hd hj ha hb hab, ← h.sum_add_tsum_compl (s := s),
    add_sub_add_left_eq_sub, add_sub_cancel_left]
  simpa only [Real.norm_eq_abs, Function.comp_apply] using
    norm_tsum_le_tsum_norm (h.subtype (s : Set ↥cantorSet)ᶜ).norm

/-- Hilger slopes need only be known at strictly right-scattered points.
There is no hypothesis on their existence at right-dense points. -/
theorem mixed_FTC {D : ℝ → ℝ} (hg : ContinuousOn g cantorSet)
    (hd : ∀ x ∈ cantorSet, HasMassDerivAt f (g x) x)
    (hD : ∀ x ∈ cantorSet, x < Hilger.sigma cantorTime x → Hilger.HasDelta cantorTime f (D x) x)
    (hj : Summable (fun u : ↥cantorSet => Hilger.grain cantorTime u * D u))
    (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a ≤ b) :
    f b - f a = massIntegral g a b + ∑' u : ↥cantorSet,
      if a ≤ (u : ℝ) ∧ (u : ℝ) < b then Hilger.grain cantorTime u * D u else 0 := by
  have he : gapJump f = fun u : ↥cantorSet => Hilger.grain cantorTime u * D u := by
    funext u
    rcases (Hilger.le_sigma cantorTime u).eq_or_lt with h|h
    · simp [gapJump, Hilger.grain, ← h]
    · simp [gapJump, (hD u u.2 h).jump]
  rw [← he] at hj
  rw [gap_recovery hg hd hj ha hb hab]
  simp only [gapOn, he]

/-- Such a Hilger derivative at a true jump is fixed by the given endpoint
values. Its existence is automatic from mass differentiability. -/
theorem hilger_gap {d : ℝ} (hd : HasMassDerivAt f d x) (h : x < Hilger.sigma cantorTime x) :
    Hilger.HasDelta cantorTime f
      ((f (Hilger.sigma cantorTime x) - f x) / Hilger.grain cantorTime x) x :=
  Hilger.scattered_quotient hd.1 h.ne' hd.continuous


/-- For a monotone path the disjoint gap increments spend at most the
total increment. This also controls gap widths by taking the identity. -/
theorem sum_gap_le (hf : MonotoneOn f cantorSet)
    (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a ≤ b) (s : Finset ↥cantorSet)
    (hs : ∀ u ∈ s, a ≤ (u : ℝ) ∧ Hilger.sigma cantorTime u ≤ b) :
    ∑ u ∈ s, gapJump f u ≤ f b - f a := by
  induction s using Finset.induction_on_max generalizing b with
  | h0 =>
    rw [Finset.sum_empty]
    exact sub_nonneg.mpr (hf ha hb hab)
  | step u s hlt ih =>
    have hu := hs u (Finset.mem_insert_self _ _)
    have hrec := ih u.2 hu.1 (fun v hv =>
      ⟨(hs v (Finset.mem_insert_of_mem hv)).1, Hilger.sigma_le cantorTime u.2 (hlt v hv)⟩)
    rw [Finset.sum_insert (fun hu' => lt_irrefl _ (hlt u hu')), gapJump]
    have hle := hf (Hilger.sigma_mem cantorTime u.2) hb hu.2
    linarith

theorem monotone_jumps_summable (hf : MonotoneOn f cantorSet) :
    Summable (gapJump f) := by
  apply summable_of_sum_le (c := f 1 - f 0)
  · exact fun u => sub_nonneg.mpr
      (hf u.2 (Hilger.sigma_mem cantorTime u.2) (Hilger.le_sigma cantorTime u))
  · exact fun s => sum_gap_le hf zero_mem_cantorSet one_mem zero_le_one s (fun u _ =>
      ⟨(cantorSet_subset_unitInterval u.2).1,
        (cantorSet_subset_unitInterval (Hilger.sigma_mem cantorTime u.2)).2⟩)

/-- Width of the relevant gap, or zero if the left endpoint is outside [a,b). -/
def gapWidth (a b : ℝ) (u : ↥cantorSet) : ℝ :=
  if a ≤ (u : ℝ) ∧ (u : ℝ) < b then Hilger.grain cantorTime u else 0

theorem gapWidth_nonneg (a b : ℝ) (u : ↥cantorSet) : 0 ≤ gapWidth a b u := by
  rw [gapWidth]
  split
  · exact Hilger.grain_nonneg _ _
  · exact le_rfl

theorem gapWidth_sum_le (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a ≤ b)
    (s : Finset ↥cantorSet) : ∑ u ∈ s, gapWidth a b u ≤ b - a := by
  let t := s.filter (fun u : ↥cantorSet => a ≤ (u : ℝ) ∧ (u : ℝ) < b)
  have ht (u) (hu : u ∈ t) : a ≤ (u : ℝ) ∧ Hilger.sigma cantorTime u ≤ b := by
    have hm := (Finset.mem_filter.mp hu).2
    exact ⟨hm.1, Hilger.sigma_le cantorTime hb hm.2⟩
  have h := sum_gap_le (f := fun x => x) (fun _ _ _ _ h => h) ha hb hab t ht
  simpa only [t, Finset.sum_filter, gapJump, gapWidth, Hilger.grain] using h

/-- A bound on the absolute Hilger slopes gives a computable error bar
from finitely many jumps and their widths. -/
theorem bounded_slope_truncation {K : ℝ} (hK : 0 ≤ K)
    (hg : ContinuousOn g cantorSet) (hd : ∀ x ∈ cantorSet, HasMassDerivAt f (g x) x)
    (hlip : ∀ u : ↥cantorSet, |gapJump f u| ≤ K * Hilger.grain cantorTime u)
    (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a ≤ b)
    (s : Finset ↥cantorSet) :
    |f b - f a - (massIntegral g a b + ∑ u ∈ s, gapOn f a b u)| ≤
      K * (b - a - ∑ u ∈ s, gapWidth a b u) := by
  have hσ : Summable (fun u : ↥cantorSet => Hilger.grain cantorTime u) :=
    monotone_jumps_summable (f := fun x => x) (fun _ _ _ _ h => h)
  have hj : Summable (gapJump f) :=
    Summable.of_norm_bounded (hσ.mul_left K) (fun u => by rw [Real.norm_eq_abs]; exact hlip u)
  apply (gap_truncation hg hd hj ha hb hab s).trans
  have hw : Summable (gapWidth a b) :=
    summable_of_sum_le (gapWidth_nonneg a b) (gapWidth_sum_le ha hb hab)
  have hbound : ∑' u, gapWidth a b u ≤ b - a :=
    hw.tsum_le_of_sum_le (gapWidth_sum_le ha hb hab)
  rw [← hw.sum_add_tsum_compl (s := s)] at hbound
  have htail : ∑' u : ↥(s : Set ↥cantorSet)ᶜ, gapWidth a b u ≤ b - a - ∑ u ∈ s, gapWidth a b u :=
    le_sub_iff_add_le'.mpr hbound
  apply le_trans _ (mul_le_mul_of_nonneg_left htail hK)
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum ?_
    (((gapOn_summable hj a b).subtype (s : Set ↥cantorSet)ᶜ).abs)
    ((hw.subtype (s : Set ↥cantorSet)ᶜ).mul_left K)
  intro u
  simp only [Function.comp_apply, gapOn, gapWidth]
  split
  · exact hlip _
  · simp


/-- The same path can carry both kinds of variation. Its mass derivative
is identically one, while the middle gap carries an arbitrary signed jump. -/
def mixedExample (k x : ℝ) : ℝ := stair x + step x * k

theorem mixedExample_mass (k : ℝ) (hx : x ∈ cantorSet) :
    HasMassDerivAt (mixedExample k) 1 x := by
  refine ⟨hx, ?_⟩
  have hd := (mass_stair hx).2.add
    ((zero_step hx).2.mul (Staircase.hasD_const clock cantorSet x k))
  simpa only [mixedExample, zero_mul, mul_zero, add_zero] using hd

theorem mixedExample_delta (k : ℝ) :
    Hilger.HasDelta cantorTime (mixedExample k) (3*k) (1/3) := by
  have hx : (1:ℝ)/3 ∈ cantorSet := left_mem one_mem
  have hσ : Hilger.sigma cantorTime (1/3) ≠ 1/3 := by rw [middle_jump]; norm_num
  refine (Hilger.scattered_iff (T := cantorTime) hx hσ).mpr
    ⟨(mixedExample_mass k hx).continuous, ?_⟩
  rw [mixedExample, mixedExample, jump_same_mass, Hilger.grain, middle_jump]
  norm_num [step]
  ring

theorem mixedExample_recovery (k : ℝ) :
    mixedExample k 1 - mixedExample k 0 =
      massIntegral (fun _ => 1) 0 1 + Hilger.grain cantorTime (1/3) * (3*k) := by
  let u : ↥cantorSet := ⟨1/3, left_mem one_mem⟩
  have hu : ∀ v ∉ ({u} : Finset ↥cantorSet), gapJump (mixedExample k) v = 0 := by
    intro v hv
    have hne : (v : ℝ) ≠ 1/3 := fun h => hv (Finset.mem_singleton.mpr (Subtype.ext h))
    rw [gapJump, mixedExample, mixedExample, jump_same_mass]
    rcases lt_or_gt_of_ne hne with h|h
    · have hσ := Hilger.sigma_le cantorTime u.2 h
      change Hilger.sigma cantorTime v ≤ 1/3 at hσ
      simp only [step, if_pos (show (v : ℝ) < 1/2 by linarith),
        if_pos (show Hilger.sigma cantorTime v < 1/2 by linarith), sub_self]
    · have hg := Hilger.sigma_le cantorTime v.2 h
      rw [middle_jump] at hg
      have hvσ := Hilger.le_sigma cantorTime v
      simp only [step, if_neg (show ¬ (v : ℝ) < 1/2 by linarith),
        if_neg (show ¬ Hilger.sigma cantorTime v < 1/2 by linarith), sub_self]
  have hj : gapJump (mixedExample k) u = Hilger.grain cantorTime (1/3) * (3*k) := by
    change mixedExample k (Hilger.sigma cantorTime (1/3)) - mixedExample k (1/3) = _
    rw [(mixedExample_delta k).jump, add_sub_cancel_left]
  rw [finite_gap_recovery (g := fun _ => 1) continuousOn_const
      (fun x hx => mixedExample_mass k hx) {u} hu zero_mem_cantorSet one_mem zero_le_one]
  simp [Finset.sum_filter, hj, show (0:ℝ) ≤ u.val by dsimp [u]; norm_num,
    show u.val < (1:ℝ) by dsimp [u]; norm_num]

end GK.Fractal
