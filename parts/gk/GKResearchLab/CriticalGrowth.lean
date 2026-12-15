import GKResearchBridges
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# A logarithmic refinement at growth exponent one

The positive scalar envelope is a function of time remaining t.
The problem supplies a reference time A > b and a bigeometric derivative g.
The theorem concerns scalar accumulation. Deriving these hypotheses from
a fluid equation is a separate problem.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace GK.Research

variable {a b A p : ℝ} {f g : ℝ → GK.Pos}

/-- The signed coefficient is positive for a sufficiently strong logarithmic
improvement over reciprocal growth. -/
def logCorrection (A : ℝ) (g : ℝ → GK.Pos) (t : ℝ) :=
  (Real.log A - Real.log t) * (1 + Real.log (g t).val)

theorem critical_cutoff (ha : 0 < a) (hab : a < b) (hb : b < A)
    (hc : ContinuousOn (fun t => (f t).val) (Icc a b))
    (hd : ∀ t : GK.Pos, t.val ∈ Ioo a b → HasD geometric geometric (onPos f) (g t.val) t)
    (hp : 1 < p) (he : ∀ t ∈ Ioo a b, p ≤ logCorrection A g t) :
    (∫ t in a..b, (f t).val) ≤ b * (Real.log A - Real.log b) * (f b).val / (p-1) := by
  let W := fun t => (f t).val
  let L := fun t => Real.log A - Real.log t
  let F := fun t => t * L t * W t
  have hL : ContinuousOn L (Icc a b) :=
    continuousOn_const.sub ((continuousOn_id' _).log fun t ht => (ha.trans_le ht.1).ne')
  have hdF (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt F ((logCorrection A g x - 1) * W x) x := by
    have xp := ha.trans hx.1
    have hw : HasDerivAt W (W x * (Real.log (g x).val / x)) x :=
      GK.bigeometric_hasD_iff.mp (hd ⟨x,xp⟩ hx)
    have hl : HasDerivAt L (-x⁻¹) x := by
      simpa using (Real.hasDerivAt_log xp.ne').const_sub (Real.log A)
    apply (((hasDerivAt_id' x).fun_mul hl).fun_mul hw).congr_deriv
    unfold logCorrection L
    field_simp <;> ring
  have hi : IntervalIntegrable W volume a b := hc.intervalIntegrable_of_Icc hab.le
  have hI : ContinuousOn (fun x => ∫ t in a..x, W t) (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hJ (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt (fun y => ∫ t in a..y, W t) (W x) x := by
    have h : GK.ContOn classical classical W a b := by
      change ContinuousOn W (uIcc a b)
      rw [uIcc_of_le hab.le]
      exact hc
    exact GK.firstFTC_interior (c := x) h hx.1 hx.2
  obtain ⟨c,hc',h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    F _ hab (((continuousOn_id' _).mul hL).mul hc) hdF
    (fun x => ∫ t in a..x, W t) W hI hJ
  rw [intervalIntegral.integral_same, sub_zero] at h
  have eq : F b - F a = (logCorrection A g c - 1) * (∫ t in a..b, W t) := by
    apply mul_right_cancel₀ (f c).property.ne'
    change (F b - F a) * W c = _ * W c
    rw [← h]
    ring
  have ip : 0 ≤ ∫ t in a..b, W t :=
    intervalIntegral.integral_nonneg hab.le (fun t _ => (f t).property.le)
  have fp : 0 < F a :=
    mul_pos (mul_pos ha (sub_pos.mpr (Real.log_lt_log ha (hab.trans hb)))) (f a).property
  change (∫ t in a..b, W t) ≤ F b / (p-1)
  apply (le_div_iff₀ (sub_pos.mpr hp)).mpr
  linarith [mul_le_mul_of_nonneg_right (he c hc') ip]

/-- The bound controls the actual improper integral, with no assigned
continuity or differentiability at the possible singularity t=0. -/
theorem critical_integrable (hb : 0 < b) (hA : b < A)
    (hc : ContinuousOn (fun t => (f t).val) (Ioc 0 b))
    (hd : ∀ t : GK.Pos, t.val ∈ Ioo 0 b → HasD geometric geometric (onPos f) (g t.val) t)
    (hp : 1 < p) (he : ∀ t ∈ Ioo 0 b, p ≤ logCorrection A g t) :
    IntegrableOn (fun t => (f t).val) (Ioc 0 b) := by
  let a := fun n : ℕ => b / ((n+2:ℕ):ℝ)
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have ab (n : ℕ) : a n < b := by
    apply div_lt_self hb
    norm_num
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz : Tendsto a atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat b).comp (tendsto_add_atTop_nat 2)
  have hi (n : ℕ) : ContinuousOn (fun t => (f t).val) (Icc (a n) b) :=
    hc.mono fun _ h => ⟨(ha n).trans_le h.1,h.2⟩
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
    (I := b * (Real.log A - Real.log b) * (f b).val / (p-1))
    (fun n => (hi n).integrableOn_Icc.mono_set Ioc_subset_Icc_self) hz ?_
  apply Eventually.of_forall
  intro n
  simp_rw [Real.norm_eq_abs, abs_of_pos (f _).property]
  rw [← intervalIntegral.integral_of_le (ab n).le]
  exact critical_cutoff (ha n) (ab n) hA (hi n)
    (fun t h => hd t ⟨(ha n).trans h.1,h.2⟩) hp (fun t h => he t ⟨(ha n).trans h.1,h.2⟩)

end GK.Research
