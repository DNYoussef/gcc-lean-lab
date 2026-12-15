import GrossmanKatz.Geometric
import GrossmanKatz.Scales

/-!
# The limit in *Non-Newtonian Calculus* §10.7, p. 83

The printed generator is the identity on the negative half-line and a
positive integer power on the nonnegative half-line. Its negative branch
differs from the signed powers in *Averages*. We index the sequence by
`n = 0,1,...`, using exponent `n+1`. On positive data its averages converge
to the geometric average. Constant functions already disprove the analogous
claims for derivatives and integrals.

The underlying limit holds for real mean orders approaching zero from either
side, and for any positive continuous density.
-/
noncomputable section
open MeasureTheory Set Filter Topology

namespace GK.Limit

variable {a b : ℝ} {g : ℝ → ℝ} {f : ℝ → Pos}

/-- A uniform first-order remainder bound for the exponential quotient. -/
theorem exp_quotient_error {q x M : ℝ} (hq : q ≠ 0) (hx : |x| ≤ M)
    (hsmall : M * |q| ≤ 1) :
    |(Real.exp (x * q) - 1) / q - x| ≤ M ^ 2 * |q| := by
  have h : |x * q| ≤ M * |q| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  rw [div_sub' hq, mul_comm q x, abs_div, div_le_iff₀ (abs_pos.mpr hq)]
  calc
    _ ≤ (x * q) ^ 2 := Real.abs_exp_sub_one_sub_id_le (h.trans hsmall)
    _ = |x * q| ^ 2 := (sq_abs _).symm
    _ ≤ (M * |q|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h _
    _ = _ := by ring

/-- Differentiation under a compact interval integral at power order zero.
The proof uses the uniform remainder estimate above, not a pointwise
interchange of limit and integral. -/
theorem hasDerivAt_moment_zero (u : Weight) (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) :
    HasDerivAt (fun q : ℝ => u.integral (fun t => Real.exp (g t * q)) a b)
      (u.integral g a b) 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (u.cont.continuousOn : ContinuousOn u.w (Icc a b))
  have ht : Tendsto (fun q : ℝ => |q|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ))
      (s := ({0} : Set ℝ)ᶜ))).abs
  have hsmall : ∀ᶠ q : ℝ in 𝓝[≠] (0 : ℝ), M * |q| < 1 := by
    apply (ht.const_mul M).eventually_lt_const
    simp
  have hlim : Tendsto (fun q : ℝ => K * (M ^ 2 * |q|) * |b - a|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (((ht.const_mul (M ^ 2)).const_mul K).mul_const |b-a|)
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlim
  filter_upwards [hsmall, self_mem_nhdsWithin] with q hq hne
  have hq0 : q ≠ 0 := hne
  have hu : ContinuousOn u.w (Icc a b) := u.cont.continuousOn
  have hc : ContinuousOn (fun t => u t * Real.exp (g t * q)) (Icc a b) :=
    hu.mul (hg.mul continuousOn_const).rexp
  rw [slope_def_field, sub_zero]
  simp only [Weight.integral, mul_zero, Real.exp_zero, mul_one]
  rw [← intervalIntegral.integral_sub (hc.intervalIntegrable_of_Icc hab.le)
      (hu.intervalIntegrable_of_Icc hab.le), ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub (g := fun t => u t * g t)
      (((hc.sub hu).div_const q).intervalIntegrable_of_Icc hab.le)
      ((hu.mul hg).intervalIntegrable_of_Icc hab.le)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le hab.le] at hx
  have h := Ioc_subset_Icc_self hx
  have hx' := hM x h
  rw [Real.norm_eq_abs] at hx'
  rw [show (u x * Real.exp (g x * q) - u x) / q - u x * g x =
      u x * ((Real.exp (g x * q) - 1) / q - g x) by ring, norm_mul]
  exact mul_le_mul (hK x h) (by rw [Real.norm_eq_abs]; exact exp_quotient_error hq0 hx' hq.le)
    (norm_nonneg _) ((norm_nonneg _).trans (hK x h))

/-- Normalized positive power means tend to the exponential of the
average log, also with a nonconstant positive weight. -/
theorem tendsto_weighted_power_zero (u : Weight) (hab : a < b)
    (hf : ContinuousOn (fun t => (f t).val) (Icc a b)) :
    Tendsto (fun q : ℝ => (u.average (fun t => (f t).val ^ q) a b) ^ q⁻¹)
      (𝓝[≠] 0) (𝓝 (Real.exp (u.average (fun t => Real.log (f t).val) a b))) := by
  let G (q : ℝ) := u.average (fun t => (f t).val ^ q) a b
  have hm : 0 < u.mass a b :=
    intervalIntegral.integral_pos hab u.cont.continuousOn (fun t _ => (u.pos t).le)
      ⟨a, left_mem_Icc.mpr hab.le, u.pos a⟩
  have h0 : G 0 = 1 := by
    simp only [G, Weight.average, Weight.integral, Real.rpow_zero, mul_one]
    exact div_self hm.ne'
  have hd : HasDerivAt G (u.average (fun t => Real.log (f t).val) a b) 0 := by
    have hlog := hf.log (fun t _ => (f t).property.ne')
    have h := (hasDerivAt_moment_zero u hab hlog).div_const (u.mass a b)
    simpa only [G, Weight.average, Real.rpow_def_of_pos (f _).property] using h
  have hs := hasDerivAt_iff_tendsto_slope.mp (hd.log (by simp [h0]))
  rw [h0, div_one] at hs
  have he := Real.continuous_exp.continuousAt.tendsto.comp hs
  have hp : ∀ᶠ q in 𝓝[≠] (0 : ℝ), 0 < G q :=
    (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by simp [h0] : 0 < G 0))
  refine he.congr' ?_
  filter_upwards [hp] with q hq
  change Real.exp (slope (fun t => Real.log (G t)) 0 q) = G q ^ q⁻¹
  rw [slope_def_field, h0, Real.log_one, sub_zero, sub_zero, div_eq_mul_inv,
    Real.rpow_def_of_pos hq]

theorem tendsto_power_zero (hab : a < b)
    (hf : ContinuousOn (fun t => (f t).val) (Icc a b)) :
    Tendsto (fun q : ℝ => ((∫ t in a..b, (f t).val ^ q) / (b - a)) ^ q⁻¹)
      (𝓝[≠] 0) (𝓝 (average classical geometric f a b).val) := by
  simpa [Weight.average, Weight.integral, Weight.mass, Weight.unit, smul_eq_mul,
    geometric_average] using tendsto_weighted_power_zero Weight.unit hab hf

/-- Identity for negative inputs and the p-th power otherwise. -/
def halfPower (p x : ℝ) : ℝ := if x < 0 then x else x ^ p

theorem halfPower_nonneg {x : ℝ} (hx : 0 ≤ x) (p : ℝ) : halfPower p x = x ^ p :=
  if_neg (not_lt.mpr hx)

theorem halfPower_inverse {p : ℝ} (hp : p ≠ 0) :
    Function.LeftInverse (halfPower p⁻¹) (halfPower p) := by
  intro x
  rcases lt_or_ge x 0 with hx | hx
  · simp [halfPower, hx]
  · rw [halfPower_nonneg hx, halfPower_nonneg (Real.rpow_nonneg hx p),
      Real.rpow_rpow_inv hx hp]

/-- Generator β of §10.7 with integer exponent `n+1`. -/
def beta (n : ℕ) : Scale ℝ where
  toFun := halfPower ((n : ℝ) + 1)
  invFun := halfPower ((n : ℝ) + 1)⁻¹
  left_inv := halfPower_inverse (by positivity)
  right_inv := by
    simpa only [inv_inv] using halfPower_inverse
      (show ((n : ℝ) + 1)⁻¹ ≠ 0 by positivity)

theorem beta_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    beta n x = x ^ (n + 1) := by
  rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
  exact halfPower_nonneg hx _

theorem beta_neg (n : ℕ) {x : ℝ} (hx : x < 0) : beta n x = x :=
  if_pos hx

theorem beta_symm_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (beta n).symm x = x ^ ((n : ℝ) + 1)⁻¹ := halfPower_nonneg hx _

theorem beta_average (n : ℕ) (hab : a < b) (f : ℝ → Pos) :
    average classical (beta n) (fun t => (f t).val) a b =
      ((∫ t in a..b, (f t).val ^ ((n : ℝ) + 1)⁻¹) / (b - a)) ^ ((n : ℝ) + 1) := by
  have hc : coord classical (beta n) (fun t => (f t).val) =
      fun t => (f t).val ^ ((n : ℝ) + 1)⁻¹ := by
    funext t
    exact beta_symm_nonneg n (f t).property.le
  rw [average, classical_symm, classical_symm, hc]
  exact halfPower_nonneg (div_nonneg (intervalIntegral.integral_nonneg hab.le
    (fun t _ => Real.rpow_nonneg (f t).property.le _)) (sub_nonneg.mpr hab.le)) _

/-- The book's precise integer-indexed sequence, read as a limit in
the ordinary real numbers. -/
theorem tendsto_beta_average (hab : a < b)
    (hf : ContinuousOn (fun t => (f t).val) (Icc a b)) :
    Tendsto (fun n => average classical (beta n) (fun t => (f t).val) a b)
      atTop (𝓝 (average classical geometric f a b).val) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := (tendsto_power_zero hab hf).comp
    ((tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsGT_le_nhdsNE 0)).comp hnat)
  simpa only [Function.comp_def, inv_inv, beta_average _ hab] using h

/-- The signed-power convention of *Averages* agrees on these positive data. -/
theorem tendsto_signed_power_average (hab : a < b)
    (hf : ContinuousOn (fun t => (f t).val) (Icc a b)) :
    Tendsto (fun n : ℕ => average classical (power ((n : ℝ) + 1) (by positivity))
        (fun t => (f t).val) a b)
      atTop (𝓝 (average classical geometric f a b).val) := by
  refine (tendsto_beta_average hab hf).congr ?_
  intro n
  have hc : coord classical (power ((n : ℝ) + 1) (by positivity)) (fun t => (f t).val) =
      fun t => (f t).val ^ ((n : ℝ) + 1)⁻¹ := by
    funext t
    exact signedPow_of_nonneg _ (f t).property.le
  rw [beta_average n hab, average, classical_symm, classical_symm, hc]
  exact (signedPow_of_nonneg _ (div_nonneg (intervalIntegral.integral_nonneg hab.le
    (fun t _ => Real.rpow_nonneg (f t).property.le _)) (sub_nonneg.mpr hab.le))).symm

/-- For every positive constant the β derivative is always zero, whereas
the geometric derivative is one. -/
theorem constant_derivatives (n : ℕ) (c : Pos) (x : ℝ) :
    D classical (beta n) (fun _ => c.val) x = 0 ∧
      (D classical geometric (fun _ => c) x).val = 1 := by
  rw [(hasD_const _ _ _ _).D_eq, (hasD_const _ _ _ _).D_eq,
    beta_nonneg n le_rfl, geometric_apply, Real.exp_zero, zero_pow (Nat.succ_ne_zero n)]
  exact ⟨rfl, rfl⟩

theorem not_tendsto_beta_derivative (c : Pos) (x : ℝ) :
    ¬ Tendsto (fun n => D classical (beta n) (fun _ => c.val) x)
      atTop (𝓝 (D classical geometric (fun _ => c) x).val) := by
  intro h
  have hz : Tendsto (fun n => D classical (beta n) (fun _ => c.val) x)
      atTop (𝓝 0) := tendsto_const_nhds.congr (fun n => (constant_derivatives n c x).1.symm)
  exact zero_ne_one ((tendsto_nhds_unique hz h).trans (constant_derivatives 0 c x).2)

/-- The integral of the constant one is `(b-a)^(n+1)` under β. -/
theorem beta_integral_one (n : ℕ) (hab : a ≤ b) :
    integral classical (beta n) (fun _ => 1) a b = (b-a) ^ (n+1) := by
  rw [integral_const, mul, extent, Equiv.symm_apply_apply, classical_symm, classical_symm,
    beta_symm_nonneg n zero_le_one, Real.one_rpow, mul_one, beta_nonneg n (sub_nonneg.mpr hab)]

theorem tendsto_beta_integral_atTop (hab : 1 < b - a) :
    Tendsto (fun n => integral classical (beta n) (fun _ => 1) a b) atTop atTop := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt hab).comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, beta_integral_one _ (show a ≤ b by linarith)] using h

theorem not_tendsto_beta_integral :
    ¬ Tendsto (fun n => integral classical (beta n) (fun _ => 1) 0 2) atTop
      (𝓝 (integral classical geometric (fun _ => ⟨1, one_pos⟩) 0 2).val) :=
  not_tendsto_nhds_of_tendsto_atTop (tendsto_beta_integral_atTop (by norm_num)) _

/-! ### Stronger consequences of the same formulas -/

/-- The unnormalized integral picks up a factor depending only on the
ordinary interval length. -/
theorem beta_integral_factor (n : ℕ) (hab : a < b) (f : ℝ → Pos) :
    integral classical (beta n) (fun t => (f t).val) a b =
      (b - a) ^ (n+1) * average classical (beta n) (fun t => (f t).val) a b := by
  let I := ∫ t in a..b, coord classical (beta n) (fun t => (f t).val) t
  have hi : 0 ≤ I := by
    apply intervalIntegral.integral_nonneg hab.le
    intro t _
    change 0 ≤ (beta n).symm (f t).val
    rw [beta_symm_nonneg n (f t).property.le]
    exact Real.rpow_nonneg (f t).property.le _
  have h := sub_pos.mpr hab
  change beta n I = (b-a) ^ (n+1) * beta n (I / (b-a))
  rw [beta_nonneg n hi, beta_nonneg n (div_nonneg hi h.le), ← mul_pow, mul_div_cancel₀ _ h.ne']

/-- The length-one case is exceptional. For every other nondegenerate
interval the integral converges to zero or diverges to positive infinity. -/
theorem tendsto_beta_integral_iff (hab : a < b)
    (hf : ContinuousOn (fun t => (f t).val) (Icc a b)) :
    Tendsto (fun n => integral classical (beta n) (fun t => (f t).val) a b)
      atTop (𝓝 (integral classical geometric f a b).val) ↔ b - a = 1 := by
  simp only [beta_integral_factor _ hab]
  have hm := tendsto_beta_average hab hf
  constructor
  · intro ht
    rcases lt_trichotomy (b-a) 1 with h | h | h
    · have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hab.le) h).comp
        (tendsto_add_atTop_nat 1)
      have hu := hz.mul hm
      rw [zero_mul] at hu
      exact ((integral classical geometric f a b).property.ne (tendsto_nhds_unique hu ht)).elim
    · exact h
    · have hw := (tendsto_pow_atTop_atTop_of_one_lt h).comp (tendsto_add_atTop_nat 1)
      have hu := hw.atTop_mul_pos (average classical geometric f a b).property hm
      exact (not_tendsto_nhds_of_tendsto_atTop hu _ ht).elim
  · intro h
    simpa only [h, one_pow, one_mul, geometric_integral, geometric_average, div_one] using hm

theorem beta_derivative (n : ℕ) {x d : ℝ} (hf : HasDerivAt (fun t => (f t).val) d x) :
    D classical (beta n) (fun t => (f t).val) x =
      beta n (d * ((n : ℝ) + 1)⁻¹ * (f x).val ^ (((n : ℝ) + 1)⁻¹ - 1)) := by
  have hc : coord classical (beta n) (fun t => (f t).val) =
      fun t => (f t).val ^ ((n : ℝ) + 1)⁻¹ := by
    funext t
    exact beta_symm_nonneg n (f t).property.le
  rw [D, hc, classical_symm, (hf.rpow_const (Or.inl (f x).property.ne')).deriv]

/-- The β derivatives approach zero at every ordinary differentiability
point of a positive function, independently of the sign of its slope. -/
theorem tendsto_beta_derivative_zero {x : ℝ}
    (hf : DifferentiableAt ℝ (fun t => (f t).val) x) :
    Tendsto (fun n => D classical (beta n) (fun t => (f t).val) x) atTop (𝓝 0) := by
  let d := deriv (fun t => (f t).val) x
  let g (n : ℕ) := d * ((n : ℝ) + 1)⁻¹ * (f x).val ^ (((n : ℝ) + 1)⁻¹ - 1)
  have hq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hr := (Real.continuous_const_rpow (f x).property.ne').continuousAt.tendsto.comp
    (hq.sub_const (1 : ℝ))
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, Function.comp_def, g] using (hq.const_mul d).mul hr
  simp only [beta_derivative _ hf.hasDerivAt]
  change Tendsto (fun n => beta n (g n)) atTop (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    (tendsto_zero_iff_norm_tendsto_zero.mp hg)
  filter_upwards [hg.eventually_lt_const zero_lt_one] with n hn
  rcases lt_or_ge (g n) 0 with h | h
  · rw [beta_neg n h]
  · rw [beta_nonneg n h, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg h _), abs_of_nonneg h]
    exact pow_le_of_le_one h hn.le (Nat.succ_ne_zero n)

end GK.Limit
