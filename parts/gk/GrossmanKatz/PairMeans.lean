import GrossmanKatz.Averages
import GrossmanKatz.Scales

/-!
# The power rows of the table of two-input means

*Averages*, §6.4, printed pages 55–56. The four elementary cases and the
strict internality theorem are in `Averages`. This file proves the other
seven rows for nonzero parameters, allowing negative exponents on
positive data. Here `p` is the power used to **decode** observations.
In the two-parameter row, the table's `s` equals `p + q`.
-/
noncomputable section
open Set MeasureTheory
namespace GK.Means

variable {p q x y : ℝ}

/-- The generator called hₚ on page 55. -/
def rootScale (p : ℝ) (hp : p ≠ 0) : Scale ℝ := (power p hp).symm

theorem rootScale_apply (hp : p ≠ 0) (hx : 0 ≤ x) :
    rootScale p hp x = x ^ p⁻¹ := signedPow_of_nonneg _ hx

theorem rootScale_decode (hp : p ≠ 0) (hx : 0 ≤ x) :
    (rootScale p hp).symm x = x ^ p := signedPow_of_nonneg _ hx

theorem rootScale_decode_continuous (hp : p ≠ 0) (hx : 0 < x) (y : ℝ) :
    ContinuousOn (rootScale p hp).symm (Icc x y) := by
  intro t ht
  exact (hasDerivAt_signedPow p (hx.trans_le ht.1).ne').continuousAt.continuousWithinAt

theorem rootScale_one : rootScale 1 one_ne_zero = classical := by
  rw [rootScale, power_one_eq_classical]
  rfl

/-! ## Finite power means -/

theorem mean_power {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hp : p ≠ 0) :
    mean (rootScale p hp) s f = ((∑ i ∈ s, f i ^ p) / s.card) ^ p⁻¹ := by
  have hm := decode_mean (rootScale p hp) s f
  rw [Finset.sum_congr rfl (fun i hi => rootScale_decode hp (hf i hi))] at hm
  rw [← (rootScale p hp).apply_symm_apply (mean _ s f), hm]
  exact rootScale_apply hp (div_nonneg (Finset.sum_nonneg fun i hi =>
    Real.rpow_nonneg (hf i hi) p) (Nat.cast_nonneg _))

theorem mean_quadratic {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    mean quadratic s f = Real.sqrt ((∑ i ∈ s, f i ^ 2) / s.card) := by
  have hm := decode_mean quadratic s f
  rw [Finset.sum_congr rfl (fun i hi => quadratic_symm_of_nonneg (hf i hi))] at hm
  rw [← quadratic.apply_symm_apply (mean _ s f), hm]
  exact quadratic_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg _))

theorem mean_harmonic {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    mean harmonic s f = (s.card : ℝ) / ∑ i ∈ s, (f i)⁻¹ := by
  have hm := decode_mean harmonic s f
  rw [← harmonic.apply_symm_apply (mean _ s f), hm]
  simp [inv_div]

/-! ## Means obtained by averaging the identity -/

theorem power_pair (hp : p ≠ 0) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    starMean (rootScale p hp) (rootScale p hp) x y =
      ((x ^ p + y ^ p) / 2) ^ p⁻¹ := by
  rw [starMean_same _ hxy, rootScale_decode hp hx.le, rootScale_decode hp hy.le]
  exact rootScale_apply hp (by positivity)

/-- Logarithmic input and power output. -/
theorem log_power_pair (hp : p ≠ 0) {a b : Pos} (hab : a.val < b.val) :
    average geometric (rootScale p hp) Subtype.val a b =
      ((b.val ^ p - a.val ^ p) / (p * (Real.log b.val - Real.log a.val))) ^ p⁻¹ := by
  have he : coord geometric (rootScale p hp) Subtype.val = fun t => Real.exp (t * p) := by
    funext t
    rw [coord, geometric_apply, rootScale_decode hp (Real.exp_pos t).le, Real.exp_mul]
  have hlt : lt geometric a b := Real.log_lt_log a.property hab
  have hc : Continuous (coord geometric (rootScale p hp) Subtype.val) := by
    rw [he]
    fun_prop
  obtain ⟨c, _, _, hval⟩ := average_exists geometric (rootScale p hp) Subtype.val
    hlt hc.continuousOn
  have hpos : 0 < average geometric (rootScale p hp) Subtype.val a b := hval.symm ▸ c.property
  have heq : (average geometric (rootScale p hp) Subtype.val a b) ^ p =
      (b.val ^ p - a.val ^ p) / (p * (Real.log b.val - Real.log a.val)) := by
    rw [← rootScale_decode hp hpos.le, average, Equiv.symm_apply_apply, he,
      geometric_symm, geometric_symm, intervalIntegral.integral_comp_mul_right Real.exp hp,
      integral_exp, Real.exp_mul, Real.exp_mul, Real.exp_log a.property,
      Real.exp_log b.property, smul_eq_mul]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [← heq, Real.rpow_rpow_inv hpos.le hp]

/-- Power input and logarithmic output. The total extension of the
identity is evaluated only on positive arguments. -/
theorem power_log_pair (hp : p ≠ 0) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    (average (rootScale p hp) geometric positivePart x y).val =
      Real.exp ((y ^ p * Real.log y - x ^ p * Real.log x) / (y ^ p - x ^ p) - p⁻¹) := by
  have he : EqOn (coord (rootScale p hp) geometric positivePart)
      (fun t => p⁻¹ * Real.log t) (uIcc (x ^ p) (y ^ p)) := by
    intro t ht
    have ht' := (lt_min (Real.rpow_pos_of_pos hx p) (Real.rpow_pos_of_pos hy p)).trans_le ht.1
    rw [coord, rootScale_apply hp ht'.le, geometric_symm,
      positivePart_val (Real.rpow_pos_of_pos ht' _), Real.log_rpow ht']
  have hn := (rootScale p hp).symm.injective.ne hxy.symm
  rw [rootScale_decode hp hx.le, rootScale_decode hp hy.le] at hn
  have hd := sub_ne_zero.mpr hn
  rw [average, geometric_apply, rootScale_decode hp hx.le, rootScale_decode hp hy.le,
    intervalIntegral.integral_congr he, intervalIntegral.integral_const_mul,
    integral_log, Real.log_rpow hx, Real.log_rpow hy]
  congr 1
  field_simp
  ring

/-- The two-parameter power family, including negative powers where defined. -/
theorem power_power_pair (hp : p ≠ 0) (hq : q ≠ 0) (hs : p + q ≠ 0)
    (hx : 0 < x) (hxy : x < y) :
    starMean (rootScale p hp) (rootScale q hq) x y =
      (((y ^ (p + q) - x ^ (p + q)) / (y ^ p - x ^ p)) * (p / (p + q))) ^ q⁻¹ := by
  have hy := hx.trans hxy
  have hx' := Real.rpow_pos_of_pos hx p
  have hy' := Real.rpow_pos_of_pos hy p
  have he : EqOn (coord (rootScale p hp) (rootScale q hq) id)
      (fun t => t ^ (p⁻¹ * q)) (uIcc (x ^ p) (y ^ p)) := by
    intro t ht
    have ht' := (lt_min hx' hy').trans_le ht.1
    rw [coord, id_eq, rootScale_apply hp ht'.le, rootScale_decode hq
      (Real.rpow_nonneg ht'.le _), ← Real.rpow_mul ht'.le]
  have hm := starMean_mem_Ioo (rootScale p hp) (rootScale q hq) hxy
    (rootScale_decode_continuous hp hx y) (rootScale_decode_continuous hq hx y)
  have hpos := hx.trans hm.1
  have hexp : p⁻¹ * q + 1 = (p + q) / p := by field_simp; ring
  have hneq : p⁻¹ * q ≠ -1 := by
    intro h
    rw [h, neg_add_cancel] at hexp
    exact (div_ne_zero hs hp) hexp.symm
  have hn : (0 : ℝ) ∉ uIcc (x ^ p) (y ^ p) := fun h => not_le_of_gt (lt_min hx' hy') h.1
  have hc : p * ((p + q) / p) = p + q := mul_div_cancel₀ _ hp
  have heq : (starMean (rootScale p hp) (rootScale q hq) x y) ^ q =
      ((y ^ (p + q) - x ^ (p + q)) / (y ^ p - x ^ p)) * (p / (p + q)) := by
    rw [← rootScale_decode hq hpos.le, starMean, average, Equiv.symm_apply_apply,
      rootScale_decode hp hx.le, rootScale_decode hp hy.le, intervalIntegral.integral_congr he,
      integral_rpow (Or.inr ⟨hneq, hn⟩), hexp, ← Real.rpow_mul hy.le, ← Real.rpow_mul hx.le, hc]
    rw [div_div_eq_mul_div]
    ring
  rw [← heq, Real.rpow_rpow_inv hpos.le hq]

/-- The uniformly sampled power family is the special case p = 1
of the preceding result. -/
theorem linear_power_pair (hq : q ≠ 0) (hne : q ≠ -1)
    (hx : 0 < x) (hxy : x < y) :
    starMean classical (rootScale q hq) x y =
      ((y ^ (q + 1) - x ^ (q + 1)) / ((q + 1) * (y - x))) ^ q⁻¹ := by
  have hs : 1 + q ≠ 0 := by intro h; apply hne; linarith
  rw [← rootScale_one, power_power_pair one_ne_zero hq hs hx hxy, add_comm 1 q,
    Real.rpow_one, Real.rpow_one]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The penultimate row of the table, with a linear output. -/
theorem power_linear_pair (hp : p ≠ 0) (hne : p ≠ -1)
    (hx : 0 < x) (hxy : x < y) :
    starMean (rootScale p hp) classical x y =
      p / (p + 1) * ((y ^ (p + 1) - x ^ (p + 1)) / (y ^ p - x ^ p)) := by
  have hs : p + 1 ≠ 0 := by intro h; apply hne; linarith
  rw [← rootScale_one, power_power_pair hp one_ne_zero hs hx hxy, inv_one,
    Real.rpow_one, mul_comm]

/-- Opposite powers give a logarithm in the intermediate integral.
This covers the otherwise excluded case where the two powers sum to zero. -/
theorem opposite_power_pair (hp : p ≠ 0) (hx : 0 < x) (hxy : x < y) :
    starMean (rootScale p hp) (rootScale (-p) (neg_ne_zero.mpr hp)) x y =
      ((p * (Real.log y - Real.log x)) / (y ^ p - x ^ p)) ^ (-p)⁻¹ := by
  have hy := hx.trans hxy
  have hx' := Real.rpow_pos_of_pos hx p
  have hy' := Real.rpow_pos_of_pos hy p
  have hn := neg_ne_zero.mpr hp
  have he : EqOn (coord (rootScale p hp) (rootScale (-p) hn) id)
      (fun t => t⁻¹) (uIcc (x ^ p) (y ^ p)) := by
    intro t ht
    have ht' := (lt_min hx' hy').trans_le ht.1
    rw [coord, id_eq, rootScale_apply hp ht'.le, rootScale_decode hn
      (Real.rpow_nonneg ht'.le _), ← Real.rpow_mul ht'.le, mul_neg,
      inv_mul_cancel₀ hp, Real.rpow_neg_one]
  have hm := starMean_mem_Ioo (rootScale p hp) (rootScale (-p) hn) hxy
    (rootScale_decode_continuous hp hx y) (rootScale_decode_continuous hn hx y)
  have hpos := hx.trans hm.1
  have heq : (starMean (rootScale p hp) (rootScale (-p) hn) x y) ^ (-p) =
      (p * (Real.log y - Real.log x)) / (y ^ p - x ^ p) := by
    rw [← rootScale_decode hn hpos.le, starMean, average, Equiv.symm_apply_apply,
      rootScale_decode hp hx.le, rootScale_decode hp hy.le, intervalIntegral.integral_congr he,
      integral_inv_of_pos hx' hy', Real.log_div hy'.ne' hx'.ne',
      Real.log_rpow hx, Real.log_rpow hy, mul_sub]
  rw [← heq, Real.rpow_rpow_inv hpos.le hn]

/-- The last row of the table. Its formula survives the reversal of
the order caused by the reciprocal input generator. -/
theorem harmonic_linear_pair (hx : 0 < x) (hxy : x < y) :
    starMean harmonic classical x y =
      x * y * ((Real.log y - Real.log x) / (y - x)) := by
  have hy := hx.trans hxy
  have hrec : y⁻¹ - x⁻¹ = -((y - x) / (x * y)) := by
    rw [inv_sub_inv hy.ne' hx.ne', ← neg_div, neg_sub, mul_comm x y]
  have hlog : -Real.log y - -Real.log x = -(Real.log y - Real.log x) := by ring
  change (∫ t in x⁻¹..y⁻¹, t⁻¹) / (y⁻¹ - x⁻¹) = _
  rw [integral_inv_of_pos (inv_pos.mpr hx) (inv_pos.mpr hy),
    Real.log_div (inv_ne_zero hy.ne') (inv_ne_zero hx.ne'),
    Real.log_inv, Real.log_inv, hrec, hlog, neg_div_neg_eq, div_div_eq_mul_div]
  ring

end GK.Means
