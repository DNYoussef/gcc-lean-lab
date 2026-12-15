import GrossmanKatz.Base

/-! # Signed powers, quadratic, harmonic and sigmoidal arithmetic

* *Averages*, §§3.8–3.9. The exponent of a generator is the reciprocal
  of the exponent used on the observations in the usual power mean.
* *Non-Newtonian Calculus*, chapters 7–8. Quadratic and harmonic scales
  both have the whole real line as their realm, including zero.
-/

noncomputable section
open Set Filter Topology
namespace GK

/-! ## Power generators -/

/-- Odd extension of the real power on positive numbers. The power family
uses only nonzero exponents, for which the value at zero is zero. -/
def signedPow (p x : ℝ) : ℝ := if x < 0 then -((-x) ^ p) else x ^ p

variable {x y p : ℝ}

theorem signedPow_of_nonneg (p : ℝ) (hx : 0 ≤ x) : signedPow p x = x ^ p :=
  if_neg (not_lt.mpr hx)

theorem signedPow_of_neg (p : ℝ) (hx : x < 0) : signedPow p x = -((-x) ^ p) :=
  if_pos hx

@[simp] theorem signedPow_zero (hp : p ≠ 0) : signedPow p 0 = 0 := by
  rw [signedPow_of_nonneg p le_rfl, Real.zero_rpow hp]

theorem signedPow_neg (hp : p ≠ 0) (x : ℝ) : signedPow p (-x) = -signedPow p x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signedPow_of_nonneg p (neg_nonneg.mpr hx.le), signedPow_of_neg p hx, neg_neg]
  · simp [hp]
  · rw [signedPow_of_neg p (neg_neg_of_pos hx), neg_neg, signedPow_of_nonneg p hx.le]

theorem signedPow_leftInverse (hp : p ≠ 0) :
    Function.LeftInverse (signedPow p⁻¹) (signedPow p) := by
  intro x
  rcases lt_or_ge x 0 with hx | hx
  · rw [signedPow_of_neg p hx, signedPow_neg (inv_ne_zero hp),
      signedPow_of_nonneg _ (Real.rpow_nonneg (neg_nonneg.mpr hx.le) p),
      Real.rpow_rpow_inv (neg_nonneg.mpr hx.le) hp, neg_neg]
  · rw [signedPow_of_nonneg p hx, signedPow_of_nonneg _ (Real.rpow_nonneg hx p),
      Real.rpow_rpow_inv hx hp]

/-- Encode with the signed p-th power and decode with the signed (1/p)-th power. -/
def power (p : ℝ) (hp : p ≠ 0) : Scale ℝ where
  toFun := signedPow p
  invFun := signedPow p⁻¹
  left_inv := signedPow_leftInverse hp
  right_inv := by
    simpa only [inv_inv] using signedPow_leftInverse (inv_ne_zero hp)

theorem power_apply (hp : p ≠ 0) (x : ℝ) : power p hp x = signedPow p x := rfl

theorem power_symm (hp : p ≠ 0) :
    (power p hp).symm = power p⁻¹ (inv_ne_zero hp) := by
  apply Equiv.ext
  intro x
  rfl

@[simp] theorem power_zero (hp : p ≠ 0) : power p hp 0 = 0 := signedPow_zero hp
@[simp] theorem power_one (hp : p ≠ 0) : power p hp 1 = 1 := by
  rw [power_apply, signedPow_of_nonneg _ zero_le_one, Real.one_rpow]

theorem power_one_eq_classical : power 1 one_ne_zero = classical := by
  apply Equiv.ext
  intro x
  simp [power_apply, signedPow]

theorem signedPow_mul (hp : p ≠ 0) (x y : ℝ) :
    signedPow p (x * y) = signedPow p x * signedPow p y := by
  rcases lt_or_ge x 0 with hx | hx <;> rcases lt_or_ge y 0 with hy | hy
  · rw [signedPow_of_nonneg _ (mul_pos_of_neg_of_neg hx hy).le,
      signedPow_of_neg _ hx, signedPow_of_neg _ hy, neg_mul_neg,
      ← Real.mul_rpow (neg_nonneg.mpr hx.le) (neg_nonneg.mpr hy.le), neg_mul_neg]
  · have h := neg_nonneg.mpr hx.le
    rw [← neg_neg (x * y), ← neg_mul, signedPow_neg hp,
      signedPow_of_nonneg _ (mul_nonneg h hy), Real.mul_rpow h hy,
      signedPow_of_neg _ hx, signedPow_of_nonneg _ hy, neg_mul]
  · have h := neg_nonneg.mpr hy.le
    rw [← neg_neg (x * y), ← mul_neg, signedPow_neg hp,
      signedPow_of_nonneg _ (mul_nonneg hx h), Real.mul_rpow hx h,
      signedPow_of_neg _ hy, signedPow_of_nonneg _ hx, mul_neg]
  · rw [signedPow_of_nonneg _ (mul_nonneg hx hy), Real.mul_rpow hx hy,
      signedPow_of_nonneg _ hx, signedPow_of_nonneg _ hy]

theorem signedPow_inv (p x : ℝ) : signedPow p x⁻¹ = (signedPow p x)⁻¹ := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [signedPow_of_neg _ (inv_lt_zero.mpr hx), ← inv_neg, Real.inv_rpow
      (neg_nonneg.mpr hx.le), signedPow_of_neg _ hx, inv_neg]
  · rw [signedPow_of_nonneg _ (inv_nonneg.mpr hx), Real.inv_rpow hx,
      signedPow_of_nonneg _ hx]

theorem power_mul (hp : p ≠ 0) (x y : ℝ) : mul (power p hp) x y = x * y := by
  apply (power p hp).symm.injective
  rw [mul, Equiv.symm_apply_apply]
  exact (signedPow_mul (inv_ne_zero hp) x y).symm

theorem power_div (hp : p ≠ 0) (x y : ℝ) : div (power p hp) x y = x / y := by
  apply (power p hp).symm.injective
  rw [div, Equiv.symm_apply_apply]
  change signedPow p⁻¹ x / signedPow p⁻¹ y = signedPow p⁻¹ (x / y)
  rw [div_eq_mul_inv, div_eq_mul_inv, signedPow_mul (inv_ne_zero hp), signedPow_inv]

theorem strictMono_power (hp : 0 < p) : StrictMono (power p hp.ne') := by
  intro x y h
  change signedPow p x < signedPow p y
  rcases lt_or_ge x 0 with hx | hx
  · rw [signedPow_of_neg p hx]
    rcases lt_or_ge y 0 with hy | hy
    · rw [signedPow_of_neg p hy, neg_lt_neg_iff]
      exact Real.rpow_lt_rpow (neg_nonneg.mpr hy.le) (neg_lt_neg h) hp
    · rw [signedPow_of_nonneg p hy]
      exact lt_of_lt_of_le (neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hx) p))
        (Real.rpow_nonneg hy p)
  · rw [signedPow_of_nonneg p hx, signedPow_of_nonneg p (hx.trans h.le)]
    exact Real.rpow_lt_rpow hx h hp

theorem continuous_power (hp : 0 < p) : Continuous (power p hp.ne') := by
  exact (StrictMono.orderIsoOfSurjective _ (strictMono_power hp)
    (power p hp.ne').surjective).continuous

/-- At either sign away from zero the two minus signs on the negative
branch cancel in the derivative. -/
theorem hasDerivAt_signedPow (p : ℝ) (hx : x ≠ 0) :
    HasDerivAt (signedPow p) (p * |x| ^ (p - 1)) x := by
  rcases lt_or_gt_of_ne hx with hx | hx
  · rw [abs_of_neg hx]
    have h := ((hasDerivAt_id' x).neg.rpow_const (p := p) (Or.inl (neg_ne_zero.mpr hx.ne))).neg
    simp only [one_mul, neg_mul, neg_neg] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] using fun _ ht => signedPow_of_neg p ht
  · rw [abs_of_pos hx]
    apply (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] using fun _ ht => signedPow_of_nonneg p (le_of_lt ht)

/-- A chain rule for a change of input and output coordinates. Neither
scale derivative is required to be nonzero. -/
theorem hasD_of_scale_derivs {α β : Scale ℝ} {f : ℝ → ℝ} {d a i o : ℝ}
    (hf : HasDerivAt f d a) (hi : HasDerivAt α i (α.symm a))
    (ho : HasDerivAt β.symm o (f a)) :
    HasD α β f (β (o * d * i)) a := by
  rw [HasD, Equiv.symm_apply_apply]
  exact (ho.comp a hf).comp_of_eq _ hi (α.apply_symm_apply a).symm

/-- Differential transport for all pairs of powers, including negative
exponents. At zero use a separate argument for the appropriate scale. -/
theorem hasD_power {q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) {f : ℝ → ℝ} {d a : ℝ}
    (hf : HasDerivAt f d a) (ha : a ≠ 0) (hfa : f a ≠ 0) :
    HasD (power p hp) (power q hq) f
      (power q hq (q⁻¹ * |f a| ^ (q⁻¹ - 1) * d * (p * |(power p hp).symm a| ^ (p - 1)))) a := by
  apply hasD_of_scale_derivs hf
  · apply hasDerivAt_signedPow
    intro he
    apply ha
    rw [← (power p hp).apply_symm_apply a, he, power_zero]
  · exact hasDerivAt_signedPow _ hfa

/-- Recover an ordinary derivative from a generated derivative. Differentiability
of the inverse changes of coordinates suffices. -/
theorem HasD.to_derivAt_of_scale_derivs {α β : Scale ℝ} {f : ℝ → ℝ} {d a i o : ℝ}
    (hf : HasD α β f d a) (hi : HasDerivAt α.symm i a)
    (ho : HasDerivAt β o (β.symm (f a))) :
    HasDerivAt f (o * β.symm d * i) a := by
  have h := (ho.comp_of_eq _ (show HasDerivAt _ _ _ from hf) (coord_symm α β f a).symm).comp a hi
  simpa only [Function.comp_def, coord, Equiv.apply_symm_apply] using h

/-- Away from the coordinate singularities, existence of a generated
derivative for any pair of powers is equivalent to classical differentiability. -/
theorem hasD_power_iff {q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) {f : ℝ → ℝ} {a : ℝ}
    (ha : a ≠ 0) (hfa : f a ≠ 0) :
    (∃ d, HasD (power p hp) (power q hq) f d a) ↔ DifferentiableAt ℝ f a := by
  constructor
  · rintro ⟨d, hd⟩
    have he : (power q hq).symm (f a) ≠ 0 := by
      intro h
      apply hfa
      rw [← (power q hq).apply_symm_apply (f a), h, power_zero]
    exact (hd.to_derivAt_of_scale_derivs (hasDerivAt_signedPow p⁻¹ ha)
      (hasDerivAt_signedPow q he)).differentiableAt
  · intro hd
    exact ⟨_, hasD_power hp hq hd.hasDerivAt ha hfa⟩

/-! ## Quadratic scale and the three quadratic calculi -/

/-- The signed square root, defined on all of ℝ. -/
def quadratic : Scale ℝ := power (1 / 2) (by norm_num)

theorem quadratic_of_nonneg (hx : 0 ≤ x) : quadratic x = Real.sqrt x := by
  rw [quadratic, power_apply, signedPow_of_nonneg _ hx, Real.sqrt_eq_rpow]

theorem quadratic_of_neg (hx : x < 0) : quadratic x = -Real.sqrt (-x) := by
  rw [quadratic, power_apply, signedPow_of_neg _ hx, Real.sqrt_eq_rpow]

theorem quadratic_symm_power : quadratic.symm = power 2 (by norm_num) := by
  rw [quadratic, power_symm]
  norm_num

@[simp] theorem quadratic_symm (x : ℝ) : quadratic.symm x = x * |x| := by
  rw [quadratic_symm_power, power_apply]
  rcases lt_or_ge x 0 with hx | hx
  · rw [signedPow_of_neg _ hx, Real.rpow_two, abs_of_neg hx]
    ring
  · rw [signedPow_of_nonneg _ hx, Real.rpow_two, abs_of_nonneg hx, sq]

theorem quadratic_symm_of_nonneg (hx : 0 ≤ x) : quadratic.symm x = x ^ 2 := by
  rw [quadratic_symm, abs_of_nonneg hx, sq]

theorem quadratic_lt_iff : lt quadratic x y ↔ x < y := by
  rw [lt, quadratic_symm_power]
  exact (strictMono_power (p := 2) (by norm_num)).lt_iff_lt

theorem quadratic_continuous : Continuous quadratic :=
  continuous_power (p := 1 / 2) (by norm_num)

theorem quadratic_add (hx : 0 ≤ x) (hy : 0 ≤ y) :
    add quadratic x y = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [add, quadratic_symm_of_nonneg hx, quadratic_symm_of_nonneg hy]
  exact quadratic_of_nonneg (by positivity)

/-- The inverse scale is differentiable even at zero, despite the
absolute value in its formula. -/
theorem hasDerivAt_quadratic_symm (x : ℝ) :
    HasDerivAt quadratic.symm (2 * |x|) x := by
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 |(0 : ℝ)|) :=
      continuous_abs.continuousAt.continuousWithinAt
    simp only [abs_zero, mul_zero] at h ⊢
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp [← mul_assoc, inv_mul_cancel₀ ht']
  · rw [quadratic_symm_power]
    change HasDerivAt (signedPow 2) _ _
    have h := hasDerivAt_signedPow 2 hx
    norm_num at h
    exact h

theorem hasDerivAt_quadratic (hx : x ≠ 0) :
    HasDerivAt quadratic (2 * |x|)⁻¹ (quadratic.symm x) := by
  apply HasDerivAt.of_local_left_inverse quadratic_continuous.continuousAt
    (f := quadratic.symm)
  · rw [Equiv.apply_symm_apply]
    exact hasDerivAt_quadratic_symm _
  · exact mul_ne_zero two_ne_zero (abs_ne_zero.mpr hx)
  · exact Eventually.of_forall quadratic.symm_apply_apply

theorem hasD_quadratic {f : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a) :
    HasD classical quadratic f (quadratic (2 * |f a| * d)) a := by
  rw [HasD, Equiv.symm_apply_apply]
  exact (hasDerivAt_quadratic_symm _).comp _ hf

theorem hasD_anaquadratic {f : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a)
    (ha : a ≠ 0) : HasD quadratic classical f (d / (2 * |a|)) a := by
  rw [HasD, classical_symm, div_eq_mul_inv]
  exact hf.comp_of_eq _ (hasDerivAt_quadratic ha) (quadratic.apply_symm_apply a).symm

theorem hasD_biquadratic {f : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a)
    (ha : a ≠ 0) : HasD quadratic quadratic f (quadratic (|f a| * d / |a|)) a := by
  have he : |f a| * d / |a| = 2 * |f a| * d * (2 * |a|)⁻¹ := by
    rw [← div_eq_mul_inv, mul_assoc, mul_div_mul_left _ _ two_ne_zero]
  rw [he]
  exact hasD_of_scale_derivs hf (hasDerivAt_quadratic ha) (hasDerivAt_quadratic_symm _)

theorem HasD.derivAt_of_quadratic {f : ℝ → ℝ} {d a : ℝ}
    (hf : HasD classical quadratic f d a) (hfa : f a ≠ 0) :
    HasDerivAt f ((2 * |f a|)⁻¹ * quadratic.symm d) a := by
  simpa only [mul_one] using
    hf.to_derivAt_of_scale_derivs (hasDerivAt_id' a) (hasDerivAt_quadratic hfa)

/-- An anaquadratic derivative always implies a classical derivative.
At the origin this forces the classical derivative to be zero. -/
theorem HasD.derivAt_of_anaquadratic {f : ℝ → ℝ} {d a : ℝ}
    (hf : HasD quadratic classical f d a) : HasDerivAt f (d * (2 * |a|)) a := by
  simpa only [one_mul, classical_symm] using
    hf.to_derivAt_of_scale_derivs (hasDerivAt_quadratic_symm a) (hasDerivAt_id' (f a))

/-- The signed square root has a quadratic derivative at zero but no
ordinary derivative there. Compare the nonzero condition in §7.2. -/
theorem quadratic_derivative_at_zero :
    HasD classical quadratic quadratic 1 0 ∧ ¬ DifferentiableAt ℝ quadratic 0 := by
  have he : coord classical quadratic quadratic = fun t => t := by
    funext t
    exact quadratic.symm_apply_apply t
  constructor
  · rw [HasD, he, quadratic_symm, abs_one, mul_one, classical_symm]
    exact hasDerivAt_id' 0
  · intro hd
    have h := hasD_quadratic hd.hasDerivAt
    rw [HasD, he, Equiv.symm_apply_apply, classical_symm, quadratic_of_nonneg le_rfl,
        Real.sqrt_zero, abs_zero, mul_zero, zero_mul] at h
    exact zero_ne_one (h.unique (hasDerivAt_id' _))

theorem integral_quadratic {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, 0 ≤ f t) :
    integral classical quadratic f a b = Real.sqrt (∫ t in a..b, f t ^ 2) := by
  have he : EqOn (coord classical quadratic f) (fun t => f t ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun t ht => quadratic_symm_of_nonneg (hf t ht)
  rw [integral, classical_symm, classical_symm, intervalIntegral.integral_congr he]
  exact quadratic_of_nonneg (intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _)

/-- When data are nonnegative the quadratic average is the root mean square. -/
theorem average_quadratic {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ t ∈ Icc a b, 0 ≤ f t) :
    average classical quadratic f a b = Real.sqrt ((∫ t in a..b, f t ^ 2) / (b - a)) := by
  have he : EqOn (coord classical quadratic f) (fun t => f t ^ 2) (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact fun t ht => quadratic_symm_of_nonneg (hf t ht)
  rw [average, classical_symm, classical_symm, intervalIntegral.integral_congr he]
  exact quadratic_of_nonneg (div_nonneg
    (intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _) (sub_nonneg.mpr hab.le))

/-! ## Harmonic scale and its three calculi -/

/-- The book fixes the reciprocal of zero as zero, matching Lean's field convention. -/
def harmonic : Scale ℝ where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv

@[simp] theorem harmonic_apply (x : ℝ) : harmonic x = x⁻¹ := rfl
@[simp] theorem harmonic_symm (x : ℝ) : harmonic.symm x = x⁻¹ := rfl

theorem power_neg_one_eq_harmonic : power (-1) (by norm_num) = harmonic := by
  apply Equiv.ext
  intro x
  rcases lt_or_ge x 0 with hx | hx
  · rw [power_apply, signedPow_of_neg _ hx, Real.rpow_neg_one, inv_neg, neg_neg, harmonic_apply]
  · rw [power_apply, signedPow_of_nonneg _ hx, Real.rpow_neg_one, harmonic_apply]

theorem harmonic_add (x y : ℝ) : add harmonic x y = (x⁻¹ + y⁻¹)⁻¹ := rfl

/-- Parallel resistance, with the nonsingularity conditions explicit. -/
theorem harmonic_parallel (hx : 0 < x) (hy : 0 < y) :
    add harmonic x y = x * y / (x + y) := by
  rw [harmonic_add, inv_eq_one_div]
  have h : 0 < x + y := add_pos hx hy
  field_simp
  ring

theorem harmonic_lt_iff (hx : 0 < x) (hy : 0 < y) : lt harmonic x y ↔ y < x :=
  inv_lt_inv₀ hx hy

/-- The natural numbers converge harmonically to zero and have no classical
finite limit. Both claims use the same sequence. -/
theorem harmonic_nat_limit :
    Tendsto (fun n : ℕ => harmonic.symm (n : ℝ)) atTop (𝓝 (harmonic.symm 0)) ∧
      ∀ a : ℝ, ¬ Tendsto (fun n : ℕ => (n : ℝ)) atTop (𝓝 a) := by
  constructor
  · simpa only [harmonic_symm, inv_zero] using tendsto_inverse_atTop_nhds_zero_nat
  · exact fun a => not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop a

theorem not_continuousAt_harmonic_zero : ¬ ContinuousAt harmonic 0 := by
  intro hc
  have h := hc.tendsto.comp tendsto_inverse_atTop_nhds_zero_nat
  exact harmonic_nat_limit.2 0 (by simpa [Function.comp_def] using h)

theorem hasDerivAt_harmonic (hx : x ≠ 0) :
    HasDerivAt harmonic (-(x ^ 2)) (harmonic.symm x) := by
  simpa only [inv_pow, inv_inv] using hasDerivAt_inv (inv_ne_zero hx)

theorem hasD_harmonic {f : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a)
    (hfa : f a ≠ 0) : HasD classical harmonic f (-d / f a ^ 2)⁻¹ a := by
  rw [HasD, harmonic_symm, inv_inv]
  exact hf.inv hfa

theorem hasD_anaharmonic {f : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a)
    (ha : a ≠ 0) : HasD harmonic classical f (d * -(a ^ 2)) a := by
  exact hf.comp_of_eq _ (hasDerivAt_harmonic ha) (harmonic.apply_symm_apply a).symm

theorem hasD_biharmonic {f : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a)
    (ha : a ≠ 0) (hfa : f a ≠ 0) : HasD harmonic harmonic f (d * a ^ 2 / f a ^ 2)⁻¹ a := by
  rw [HasD, harmonic_symm, inv_inv]
  have he : d * a ^ 2 / f a ^ 2 = (-d / f a ^ 2) * -(a ^ 2) := by ring
  rw [he]
  exact (hf.inv hfa).comp_of_eq _ (hasDerivAt_harmonic ha) (harmonic.apply_symm_apply a).symm

theorem HasD.derivAt_of_harmonic {f : ℝ → ℝ} {d a : ℝ}
    (hf : HasD classical harmonic f d a) (hfa : f a ≠ 0) :
    HasDerivAt f (-(f a ^ 2) * d⁻¹) a := by
  simpa only [mul_one, harmonic_symm] using
    hf.to_derivAt_of_scale_derivs (hasDerivAt_id' a) (hasDerivAt_harmonic hfa)

theorem HasD.derivAt_of_anaharmonic {f : ℝ → ℝ} {d a : ℝ}
    (hf : HasD harmonic classical f d a) (ha : a ≠ 0) :
    HasDerivAt f (d * -(a ^ 2)⁻¹) a := by
  simpa only [one_mul, classical_symm] using
    hf.to_derivAt_of_scale_derivs (hasDerivAt_inv ha) (hasDerivAt_id' (f a))

theorem integral_harmonic (f : ℝ → ℝ) (a b : ℝ) :
    integral classical harmonic f a b = (∫ t in a..b, (f t)⁻¹)⁻¹ := rfl

theorem average_harmonic (f : ℝ → ℝ) (a b : ℝ) :
    average classical harmonic f a b = ((∫ t in a..b, (f t)⁻¹) / (b - a))⁻¹ := rfl

/-- This example separates ordinary and harmonic differentiability at zero. -/
theorem harmonic_derivative_at_zero :
    HasD classical harmonic harmonic 1 0 ∧ ¬ DifferentiableAt ℝ harmonic 0 := by
  constructor
  · have h : coord classical harmonic harmonic = fun t => t := by
      funext t
      exact harmonic.symm_apply_apply t
    rw [HasD, h, harmonic_symm, inv_one, classical_symm]
    exact hasDerivAt_id' 0
  · exact fun h => not_continuousAt_harmonic_zero h.continuousAt

/-! ## Sigmoidal arithmetic

The two endpoints are excluded from the field. They have no finite
preimages under the generator. -/

abbrev SigmoidRealm := {x : ℝ // x ∈ Ioo (-1 : ℝ) 1}

theorem sigmoidal_ratio_pos (y : SigmoidRealm) : 0 < (1 + y.val) / (1 - y.val) :=
  div_pos (by linarith [y.property.1]) (sub_pos.mpr y.property.2)

def sigmoidal : Scale SigmoidRealm where
  toFun t := ⟨(Real.exp t - 1) / (Real.exp t + 1), by
    have h := Real.exp_pos t
    have h' : 0 < Real.exp t + 1 := by positivity
    exact ⟨(lt_div_iff₀ h').mpr (by linarith), (div_lt_iff₀ h').mpr (by linarith)⟩⟩
  invFun y := Real.log ((1 + y.val) / (1 - y.val))
  left_inv t := by
    dsimp
    have h := Real.exp_pos t
    have h' : 0 < Real.exp t + 1 := by positivity
    have h'' : (Real.exp t - 1) / (Real.exp t + 1) < 1 :=
      (div_lt_iff₀ h').mpr (by linarith)
    suffices he : (1 + (Real.exp t - 1) / (Real.exp t + 1)) /
        (1 - (Real.exp t - 1) / (Real.exp t + 1)) = Real.exp t by
      rw [he, Real.log_exp]
    rw [div_eq_iff (sub_pos.mpr h'').ne']
    field_simp
    ring
  right_inv y := by
    apply Subtype.ext
    dsimp
    have h := sigmoidal_ratio_pos y
    have hh := sub_pos.mpr y.property.2
    rw [Real.exp_log h, div_eq_iff (by positivity)]
    field_simp
    ring

@[simp] theorem sigmoidal_val (t : ℝ) :
    (sigmoidal t).val = (Real.exp t - 1) / (Real.exp t + 1) := rfl

theorem sigmoidal_symm (y : SigmoidRealm) :
    sigmoidal.symm y = Real.log ((1 + y.val) / (1 - y.val)) := rfl

theorem exp_sigmoidal_symm (y : SigmoidRealm) :
    Real.exp (sigmoidal.symm y) = (1 + y.val) / (1 - y.val) :=
  Real.exp_log (sigmoidal_ratio_pos y)

/-- The relativistic velocity addition law in units with light speed one. -/
theorem sigmoidal_add (x y : SigmoidRealm) :
    (add sigmoidal x y).val = (x.val + y.val) / (1 + x.val * y.val) := by
  have hx := sub_pos.mpr x.property.2
  have hy := sub_pos.mpr y.property.2
  have htx : 0 < 1 + x.val := by linarith [x.property.1]
  have hty : 0 < 1 + y.val := by linarith [y.property.1]
  have hden : 0 < 1 + x.val * y.val := by
    nlinarith [mul_pos hx hy, mul_pos htx hty]
  rw [add, sigmoidal_val, Real.exp_add, exp_sigmoidal_symm, exp_sigmoidal_symm,
    div_eq_div_iff (by positivity) hden.ne']
  field_simp
  ring

theorem sigmoidal_sub (x y : SigmoidRealm) :
    (sub sigmoidal x y).val = (x.val - y.val) / (1 - x.val * y.val) := by
  have hx := sub_pos.mpr x.property.2
  have hy := sub_pos.mpr y.property.2
  have htx : 0 < 1 + x.val := by linarith [x.property.1]
  have hty : 0 < 1 + y.val := by linarith [y.property.1]
  have hden : 0 < 1 - x.val * y.val := by
    nlinarith [mul_pos hx hty, mul_pos htx hy]
  rw [sub, sigmoidal_val, Real.exp_sub, exp_sigmoidal_symm, exp_sigmoidal_symm,
    div_eq_div_iff (by positivity) hden.ne']
  field_simp
  ring

theorem hasDerivAt_sigmoidal_val (x : ℝ) :
    HasDerivAt (fun t => (sigmoidal t).val) ((1 - (sigmoidal x).val ^ 2) / 2) x := by
  have h := Real.hasDerivAt_exp x
  have hx : 0 < Real.exp x + 1 := by positivity
  have h' := (h.sub_const 1).div (h.add_const 1) hx.ne'
  convert h' using 1
  rw [sigmoidal_val]
  field_simp
  ring

theorem hasD_sigmoidal {f : ℝ → SigmoidRealm} {d a : ℝ}
    (hf : HasDerivAt (fun t => (f t).val) d a) :
    HasD classical sigmoidal f (sigmoidal (2 * d / (1 - (f a).val ^ 2))) a := by
  rw [HasD, Equiv.symm_apply_apply, classical_symm]
  have hu : 0 < 1 - (f a).val := sub_pos.mpr (f a).property.2
  have hv : 0 < 1 + (f a).val := by linarith [(f a).property.1]
  have h := ((hf.const_add 1).fun_div ((hasDerivAt_const a (1 : ℝ)).fun_sub hf) hu.ne').log
    (sigmoidal_ratio_pos (f a)).ne'
  have he : 1 - (f a).val ^ 2 = (1 - (f a).val) * (1 + (f a).val) := by ring
  convert h using 1
  rw [he]
  field_simp
  ring

end GK
