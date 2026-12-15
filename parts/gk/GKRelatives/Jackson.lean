import GKRelatives.Hilger

/-!
# Jackson q-calculus

Real q-differences away from the removable cases, the limit as q → 1,
and Jackson integrals along a contracting geometric orbit. The ordinary
ordered-series convergence theorem and the absolute-summability version
are separate to avoid imposing unconditional convergence by accident.
-/

noncomputable section
open Filter Set Topology Finset
namespace GK.Jackson

def D (q : ℝ) (f : ℝ → ℝ) (x : ℝ) := (f (q*x) - f x) / (q*x - x)

def number (q : ℝ) (n : ℕ) := ∑ k ∈ Finset.range n, q^k

variable {x q d : ℝ} {f g : ℝ → ℝ}

theorem step_ne (hq : q ≠ 1) (hx : x ≠ 0) : q*x - x ≠ 0 := by
  rw [← sub_one_mul]
  exact mul_ne_zero (sub_ne_zero.mpr hq) hx

theorem slope_eq (q x : ℝ) (f : ℝ → ℝ) : D q f x = slope f x (q*x) :=
  (slope_def_field _ _ _).symm

theorem tendsto_derivative (hx : x ≠ 0) (h : HasDerivAt f d x) :
    Tendsto (fun q => D q f x) (𝓝[≠] 1) (𝓝 d) := by
  have he : Tendsto (fun q : ℝ => q*x) (𝓝[≠] 1) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_id.mul continuous_const :
        Continuous (fun q : ℝ => q*x)).continuousWithinAt (s := {1}ᶜ) (x := 1)).tendsto
    · filter_upwards [eventually_mem_nhdsWithin] with q hq
      exact sub_ne_zero.mp (step_ne hq hx)
  simp only [slope_eq]
  exact (hasDerivAt_iff_tendsto_slope.mp h).comp he

theorem number_closed (hq : q ≠ 1) (n : ℕ) : number q n = (q^n - 1)/(q-1) :=
  (eq_div_iff (sub_ne_zero.mpr hq)).mpr (geom_sum_mul q n)

@[simp] theorem number_one (n : ℕ) : number 1 n = n := by simp [number]

theorem D_pow (hq : q ≠ 1) (hx : x ≠ 0) (n : ℕ) :
    D q (fun z => z^(n+1)) x = number q (n+1) * x^n := by
  rw [D, div_eq_iff (step_ne hq hx), mul_pow, pow_succ x n]
  have he : number q (n+1) * (q - 1) = q^(n+1)-1 := geom_sum_mul q (n+1)
  linear_combination -(x^n*x) * he

theorem D_add (q x : ℝ) (f g : ℝ → ℝ) :
    D q (fun z => f z + g z) x = D q f x + D q g x := by
  unfold D
  ring

theorem D_mul (q x : ℝ) (f g : ℝ → ℝ) :
    D q (fun z => f z * g z) x = D q f x * g x + f (q*x) * D q g x := by
  unfold D
  ring

theorem chain (q x : ℝ) (f g : ℝ → ℝ) :
    D q (g ∘ f) x = slope g (f x) (f (q*x)) * D q f x := by
  rw [slope_def_field]
  simp only [D, Function.comp_apply]
  by_cases he : f (q*x) = f x
  · simp [he]
  rw [← mul_div_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr he)]

/-- Link to the forward jump. For contracting q use the reciprocal jump at qx. -/
theorem hilger (T : Hilger.TimeScale) (ht : x ∈ T.carrier)
    (hs : Hilger.sigma T x = q*x) (hq : q ≠ 1) (hx : x ≠ 0)
    (hc : ContinuousWithinAt f T.carrier x) : Hilger.HasDelta T f (D q f x) x := by
  have h : Hilger.sigma T x ≠ x := by rw [hs]; exact sub_ne_zero.mp (step_ne hq hx)
  simpa only [Hilger.grain, hs, D] using Hilger.scattered_quotient ht h hc

def term (q : ℝ) (f : ℝ → ℝ) (x : ℝ) (k : ℕ) :=
  (1-q) * (q^k * x) * f (q^k * x)

def HasIntegral (q : ℝ) (f : ℝ → ℝ) (x y : ℝ) := HasSum (term q f x) y

def integral (q : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∑' k, term q f x k

theorem HasIntegral.value {y : ℝ} (h : HasIntegral q f x y) : integral q f x = y :=
  HasSum.tsum_eq h

theorem summable (hq : 0 < q) (hq' : q < 1) (hx : 0 ≤ x) (hf : ContinuousOn f (Icc 0 x)) :
    Summable (term q f x) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply Summable.of_norm_bounded (g := fun k => (1-q) * x * M * q^k)
    ((summable_geometric_of_lt_one hq.le hq').mul_left _)
  intro k
  have hm : q^k * x ∈ Icc 0 x := ⟨by positivity, mul_le_of_le_one_left hx
    (pow_le_one₀ hq.le hq'.le)⟩
  rw [term, norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hq'.le) hm.1)]
  refine (mul_le_mul_of_nonneg_left (hM _ hm) (mul_nonneg (sub_nonneg.mpr hq'.le) hm.1)).trans ?_
  exact le_of_eq (by ring)

theorem integral_step (hs : Summable (term q f x)) :
    integral q f x = (1-q)*x*f x + integral q f (q*x) := by
  rw [integral, hs.tsum_eq_zero_add, integral]
  simp only [term, pow_zero, one_mul, pow_succ, mul_assoc]

theorem D_integral (hq : q ≠ 1) (hx : x ≠ 0) (hs : Summable (term q f x)) :
    D q (integral q f) x = f x := by
  rw [D, div_eq_iff (step_ne hq hx), integral_step hs]
  ring

theorem partial_D (hq : 0 < q) (hq' : q < 1) (hx : x ≠ 0) (f : ℝ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, term q (D q f) x k = f x - f (q^n * x) := by
  have he (k : ℕ) : term q (D q f) x k = f (q^k * x) - f (q^(k+1)*x) := by
    have h := step_ne hq'.ne (mul_ne_zero (pow_ne_zero k hq.ne') hx)
    rw [term, D, show q^(k+1)*x = q * (q^k*x) by rw [pow_succ']; ring,
        show (1-q) * (q^k*x) = -(q*(q^k*x) - q^k*x) by ring,
        neg_mul, mul_div_cancel₀ _ h, neg_sub]
  simp_rw [he]
  simpa using Finset.sum_range_sub' (fun k => f (q^k*x)) n

theorem partial_D_limit (hq : 0 < q) (hq' : q < 1) (hx : x ≠ 0) (hf : ContinuousAt f 0) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, term q (D q f) x k) atTop (𝓝 (f x - f 0)) := by
  have h : Tendsto (fun n : ℕ => q^n*x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').mul_const x
  simp_rw [partial_D hq hq' hx]
  exact tendsto_const_nhds.sub (hf.tendsto.comp h)

theorem integral_D (hq : 0 < q) (hq' : q < 1) (hx : x ≠ 0) (hf : ContinuousAt f 0)
    (hs : Summable (term q (D q f) x)) : integral q (D q f) x = f x - f 0 :=
  tendsto_nhds_unique hs.hasSum.tendsto_sum_nat (partial_D_limit hq hq' hx hf)

theorem integral_monomial (hq : 0 < q) (hq' : q < 1) (x : ℝ) (n : ℕ) :
    HasIntegral q (fun t => t^n) x (x^(n+1) / number q (n+1)) := by
  have hlt : q^(n+1) < 1 := pow_lt_one₀ hq.le hq' (Nat.succ_ne_zero n)
  have h := (hasSum_geometric_of_lt_one (pow_nonneg hq.le _) hlt).mul_left ((1-q)*x^(n+1))
  have he : term q (fun t => t^n) x = fun i : ℕ => (1-q)*x^(n+1)*(q^(n+1))^i := by
    funext i
    rw [term, mul_pow, ← pow_mul q (n+1) i, mul_comm (n+1) i, pow_mul q i (n+1), pow_succ, pow_succ]
    ring
  rw [HasIntegral, he, number_closed hq'.ne]
  have hne := (sub_ne_zero.mpr hlt.ne)
  have hn := sub_ne_zero.mpr hq'.ne
  convert h using 1
  rw [div_div_eq_mul_div]
  rw [show 1 - q^(n+1) = -(q^(n+1)-1) by ring, inv_neg]
  ring

end GK.Jackson
