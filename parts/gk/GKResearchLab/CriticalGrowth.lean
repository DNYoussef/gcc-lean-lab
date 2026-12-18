import GKResearchBridges
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# A logarithmic refinement at growth exponent one

The positive scalar envelope is a function of time remaining t.
The problem supplies a reference time A > b and a bigeometric derivative g.
The theorem concerns scalar accumulation. Deriving these hypotheses from
a fluid equation is a separate problem.

What the file proves, in plain words. Let W(t) > 0 be a quantity indexed by the time
remaining t, with bigeometric derivative g, so its elasticity t W'(t) / W(t) is log g(t).
Reciprocal growth W(t) = 1/t has elasticity -1 and a divergent integral at zero; a logarithmic
factor can make the integral finite while the elasticity still tends to -1.
For 0 < a < b < A, if W is positive and continuous on [a, b], has bigeometric derivative g on
(a, b), and the logarithmic correction (log A - log t)(1 + log g(t)) is at least p > 1 there,
`critical_cutoff` bounds the integral of W over [a, b] by b (log A - log b) W(b) / (p - 1),
independent of the cutoff a. If W is positive and continuous on (0, b] and the derivative and
correction hypotheses hold throughout (0, b), `critical_integrable` gives a finite integral on
(0, b].

Idea of the argument. Put F(t) = t (log A - log t) W(t). Its derivative is
(logCorrection - 1) W. Cauchy's mean value theorem [WikiMVT2026] for F against the
running integral of W gives, for some c in (a, b), F(b) - F(a) = (logCorrection(c) - 1) I,
where I is the integral of W over [a, b]. Since I >= 0, (p - 1) I <= F(b) - F(a) < F(b); divide
by p - 1 > 0. For `critical_integrable` apply
the bound on [b/(n+2), b]; the integrals are bounded uniformly in n, hence the improper
integral converges (monotone convergence for a positive integrand).
Sanity check, not a proof: W(t) = 1 / (t (log (A/t))^p) has elasticity -1 + p / log (A/t),
so logCorrection = p exactly, and it is integrable at 0 exactly when p > 1, as in the usual
comparison integral of ds / s^p after the substitution s = log (A/t).

Known or not. The mean value step is the same device as in `accumulation_identity` of
`GKResearchBridges`, with the extra weight log A - log t. We searched for a published
statement of a logarithmic refinement of this kind (integrability at growth exponent one
from an elasticity bound, a Karamata-type bound for regularly varying functions, estimates of
integrals from lower bounds on t W'/W) and did not find this stated in the sources consulted;
the search included Karamata-type integral estimates and a page on slowly varying functions,
and no published statement or proof of the all-cutoff bound used here was identified. The
route is therefore recorded as no published proof read. Caution: the sanity-check family
above is the Bertrand (logarithmic) integral test, which is classical, and the bound sits close to
it, so we claim nothing new for the comparison itself.

References
[WikiMVT2026] Wikipedia contributors, "Mean value theorem", section "Cauchy's mean value
  theorem", read 2026.
[GrossmanKatz1972] M. Grossman, R. Katz, "Non-Newtonian Calculus", isbn:0912938013
  (bigeometric derivative).
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace GK.Research

variable {a b A p : ℝ} {f g : ℝ → GK.Pos}

/-- For 0 < t < A, if g is the bigeometric derivative of W, this coefficient is
log (A/t) times (1 + t W'(t) / W(t)). The logarithmic factor is positive, so the coefficient is
positive exactly when the elasticity exceeds -1, and it is zero for W(t) = 1/t. For 0 < b < A,
`critical_integrable` applies if it is at least p > 1 on (0, b) and W is positive and continuous
on (0, b]. -/
def logCorrection (A : ℝ) (g : ℝ → GK.Pos) (t : ℝ) :=
  (Real.log A - Real.log t) * (1 + Real.log (g t).val)

/-- Cutoff bound. Hypotheses: 0 < a < b < A, W = f positive and continuous on [a, b],
f has bigeometric derivative g(t) at every t in (a, b), p > 1, and logCorrection >= p on (a, b).
Conclusion: the integral of f over [a, b] is at most b (log A - log b) f(b) / (p - 1), a bound
that does not depend on a. -/
theorem critical_cutoff (ha : 0 < a) (hab : a < b) (hb : b < A)
    (hc : ContinuousOn (fun t => (f t).val) (Icc a b))
    (hd : ∀ t : GK.Pos, t.val ∈ Ioo a b → HasD geometric geometric (onPos f) (g t.val) t)
    (hp : 1 < p) (he : ∀ t ∈ Ioo a b, p ≤ logCorrection A g t) :
    (∫ t in a..b, (f t).val) ≤ b * (Real.log A - Real.log b) * (f b).val / (p-1) := by
  let W := fun t => (f t).val
  let L := fun t => Real.log A - Real.log t
  let F := fun t => t * L t * W t
  -- L is continuous on [a, b] because a > 0, so log is continuous there
  have hL : ContinuousOn L (Icc a b) :=
    continuousOn_const.sub ((continuousOn_id' _).log fun t ht => (ha.trans_le ht.1).ne')
  -- derivative of F on (a, b): F' = L W - W + t L W' with W' = W log g / t and L' = -1/t,
  -- which equals (L (1 + log g) - 1) W = (logCorrection - 1) W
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
  -- continuity gives integrability of W on [a, b] and continuity of its running integral
  have hi : IntervalIntegrable W volume a b := hc.intervalIntegrable_of_Icc hab.le
  have hI : ContinuousOn (fun x => ∫ t in a..x, W t) (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  -- fundamental theorem of calculus: the running integral has derivative W at interior points
  have hJ (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt (fun y => ∫ t in a..y, W t) (W x) x := by
    have h : GK.ContOn classical classical W a b := by
      change ContinuousOn W (uIcc a b)
      rw [uIcc_of_le hab.le]
      exact hc
    exact GK.firstFTC_interior (c := x) h hx.1 hx.2
  -- Cauchy's mean value theorem for F and the running integral: some c in (a, b) with
  -- (F b - F a) W(c) = (integral) (logCorrection(c) - 1) W(c)
  obtain ⟨c,hc',h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    F _ hab (((continuousOn_id' _).mul hL).mul hc) hdF
    (fun x => ∫ t in a..x, W t) W hI hJ
  -- the running integral vanishes at a, so its increment is the whole integral
  rw [intervalIntegral.integral_same, sub_zero] at h
  -- divide out W(c) > 0 to get the increment identity for F
  have eq : F b - F a = (logCorrection A g c - 1) * (∫ t in a..b, W t) := by
    apply mul_right_cancel₀ (f c).property.ne'
    change (F b - F a) * W c = _ * W c
    rw [← h]
    ring
  -- the integral is nonnegative because W is positive; the three factors of F(a) are positive:
  -- a > 0, log A - log a > 0 since a < A, and W(a) > 0
  have ip : 0 ≤ ∫ t in a..b, W t :=
    intervalIntegral.integral_nonneg hab.le (fun t _ => (f t).property.le)
  have fp : 0 < F a :=
    mul_pos (mul_pos ha (sub_pos.mpr (Real.log_lt_log ha (hab.trans hb)))) (f a).property
  -- goal: (p - 1) I <= F(b). Since logCorrection(c) - 1 >= p - 1 and I >= 0,
  -- (p - 1) I <= (logCorrection(c) - 1) I = F(b) - F(a) < F(b); `linarith` combines these facts
  change (∫ t in a..b, W t) ≤ F b / (p-1)
  apply (le_div_iff₀ (sub_pos.mpr hp)).mpr
  linarith [mul_le_mul_of_nonneg_right (he c hc') ip]

/-- The bound controls the actual improper integral, with no assigned
continuity or differentiability at the possible singularity t=0. Hypotheses: 0 < b < A, f
positive and continuous on (0, b], bigeometric derivative g on (0, b), p > 1, and
logCorrection >= p on (0, b). Conclusion: f is Lebesgue integrable on (0, b]. -/
theorem critical_integrable (hb : 0 < b) (hA : b < A)
    (hc : ContinuousOn (fun t => (f t).val) (Ioc 0 b))
    (hd : ∀ t : GK.Pos, t.val ∈ Ioo 0 b → HasD geometric geometric (onPos f) (g t.val) t)
    (hp : 1 < p) (he : ∀ t ∈ Ioo 0 b, p ≤ logCorrection A g t) :
    IntegrableOn (fun t => (f t).val) (Ioc 0 b) := by
  -- cutoffs a_n = b / (n + 2) decrease to 0 and stay below b
  let a := fun n : ℕ => b / ((n+2:ℕ):ℝ)
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have ab (n : ℕ) : a n < b := by
    apply div_lt_self hb
    norm_num
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz : Tendsto a atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat b).comp (tendsto_add_atTop_nat 2)
  -- on each [a_n, b] the hypotheses of `critical_cutoff` hold
  have hi (n : ℕ) : ContinuousOn (fun t => (f t).val) (Icc (a n) b) :=
    hc.mono fun _ h => ⟨(ha n).trans_le h.1,h.2⟩
  -- extend W restricted to (a_n, b] by zero on (0, a_n]; these nonnegative functions increase
  -- pointwise to W on (0, b], so by monotone convergence the cutoff integrals tend to the
  -- extended nonnegative integral of W; the common upper bound is finite, so W is integrable
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
    (I := b * (Real.log A - Real.log b) * (f b).val / (p-1))
    (fun n => (hi n).integrableOn_Icc.mono_set Ioc_subset_Icc_self) hz ?_
  apply Eventually.of_forall
  intro n
  -- the norm of a positive value is the value; then apply `critical_cutoff` on [a_n, b]
  simp_rw [Real.norm_eq_abs, abs_of_pos (f _).property]
  rw [← intervalIntegral.integral_of_le (ab n).le]
  exact critical_cutoff (ha n) (ab n) hA (hi n)
    (fun t h => hd t ⟨(ha n).trans h.1,h.2⟩) hp (fun t h => he t ⟨(ha n).trans h.1,h.2⟩)

end GK.Research
