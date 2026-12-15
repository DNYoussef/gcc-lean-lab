import GrossmanKatz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A metric from a bounded bigeometric derivative

This file verifies the analytic core of the construction in GKTopologyNote.md.
It proves the metric axioms, Ahlfors bounds and nonconvergence of an explicit
sequence of integrals. The final theorem rules out almost sure convergence
given the indicated marginal integrals and gap constraints. The note proves
the sample-law and persistent-homology identifications on paper.
-/

noncomputable section
open Set Real Filter Topology
namespace GK.LogMetric

section Transform

/-- A bound on the decoded bigeometric derivative controls two different ratios. -/
theorem ratio_bounds (f : GK.Pos → GK.Pos)
    (hd : ∀ x, ∃ d, GK.HasD geometric geometric f d x ∧ Real.log d.val ∈ Set.Icc 0 1)
    {a b : GK.Pos} (hab : a.val ≤ b.val) :
    (f a).val ≤ (f b).val ∧ (f b).val / b.val ≤ (f a).val / a.val := by
  rcases hab.eq_or_lt with e | h
  · have he : a = b := Subtype.ext e
    subst b
    exact ⟨le_rfl, le_rfl⟩
  have hlog := Real.log_lt_log a.property h
  have hdiff (x : GK.Pos) : GK.DiffAt geometric geometric f x := by
    obtain ⟨d, h', _⟩ := hd x
    exact h'.diffAt
  have hc : GK.ContOn geometric geometric f a b := by
    intro t _
    have ht := hdiff (geometric t)
    rw [GK.DiffAt, Equiv.symm_apply_apply] at ht
    exact ht.continuousAt.continuousWithinAt
  obtain ⟨c, _, _, hm⟩ := GK.mean_value (α := geometric) (β := geometric)
    (f := f) (a := a) (b := b) hlog hc (fun x _ _ => hdiff x)
  obtain ⟨d, he, hD⟩ := hd c
  rw [← hm.unique he, GK.gradient, ← geometric_symm, Equiv.symm_apply_apply] at hD
  simp only [geometric_symm, Set.mem_Icc] at hD
  have hlo := (le_div_iff₀ (sub_pos.mpr hlog)).mp hD.1
  have hhi := (div_le_iff₀ (sub_pos.mpr hlog)).mp hD.2
  constructor
  · apply (Real.log_le_log_iff (f a).property (f b).property).mp
    linarith
  · apply (Real.log_le_log_iff (div_pos (f b).property b.property)
      (div_pos (f a).property a.property)).mp
    rw [Real.log_div (f b).property.ne' b.property.ne',
        Real.log_div (f a).property.ne' a.property.ne']
    linarith

end Transform

/-- Base of one half-period. -/
def B : ℕ := 2 ^ 16

def freq : ℝ := π / Real.log (B : ℝ)

theorem B_large : 100 ≤ B := by norm_num [B]

theorem freq_bounds : 0 < freq ∧ freq ≤ 1/2 := by
  have ht := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  have hlog : 8 ≤ Real.log (B : ℝ) := by
    unfold B
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    norm_num at ht ⊢
    linarith
  have hpos : 0 < Real.log (B : ℝ) := by linarith
  exact ⟨div_pos Real.pi_pos hpos, (div_le_iff₀ hpos).2 (by linarith [Real.pi_le_four])⟩

def wave (s : ℝ) := 1 + Real.cos (freq * s) / 2

theorem wave_bounds (s : ℝ) : 1/2 ≤ wave s ∧ wave s ≤ 3/2 := by
  unfold wave
  constructor <;> linarith [Real.neg_one_le_cos (freq*s), Real.cos_le_one (freq*s)]

theorem wave_pos (s : ℝ) : 0 < wave s := lt_of_lt_of_le (by norm_num) (wave_bounds s).1

/-- At zero the square root forces the value to be zero. -/
def phi (t : ℝ) := Real.sqrt t * wave (Real.log t)

@[simp] theorem phi_zero : phi 0 = 0 := by simp [phi]

theorem phi_bounds (t : ℝ) : Real.sqrt t / 2 ≤ phi t ∧ phi t ≤ 3 * Real.sqrt t / 2 := by
  have h := wave_bounds (Real.log t)
  unfold phi
  constructor
  · linarith [mul_le_mul_of_nonneg_left h.1 (Real.sqrt_nonneg t)]
  · linarith [mul_le_mul_of_nonneg_left h.2 (Real.sqrt_nonneg t)]

theorem phi_pos {t : ℝ} (ht : 0 < t) : 0 < phi t :=
  mul_pos (Real.sqrt_pos.2 ht) (wave_pos _)

def posPhi (t : GK.Pos) : GK.Pos := ⟨phi t.val, phi_pos t.property⟩

theorem log_profile : coord geometric geometric posPhi =
    fun t : ℝ => t / 2 + Real.log (wave t) := by
  funext t
  change Real.log (Real.sqrt (Real.exp t) * wave (Real.log (Real.exp t))) = _
  rw [Real.log_exp, ← Real.exp_half, Real.log_mul (Real.exp_pos _).ne' (wave_pos _).ne',
    Real.log_exp]

/-- In log coordinates both the derivative and the metric conditions are simple. -/
theorem elasticity (x : GK.Pos) :
    ∃ d, GK.HasD geometric geometric posPhi d x ∧ Real.log d.val ∈ Set.Icc 0 1 := by
  let t := Real.log x.val
  let z := freq * t
  have hw : HasDerivAt wave (-(Real.sin z) * freq / 2) t := by
    simpa only [wave, z, mul_one] using
      ((((hasDerivAt_id' t).const_mul freq).cos).div_const 2).const_add 1
  have hp := wave_pos t
  let d := 1 / 2 + (-(Real.sin z) * freq / 2) / wave t
  refine ⟨geometric d, ?_, ?_⟩
  · rw [GK.HasD, log_profile, Equiv.symm_apply_apply]
    exact ((hasDerivAt_id' t).div_const 2).add (hw.log hp.ne')
  · rw [geometric_apply, Real.log_exp]
    have h₁ := mul_le_mul_of_nonneg_right (Real.neg_one_le_sin z) freq_bounds.1.le
    have h₂ := mul_le_mul_of_nonneg_right (Real.sin_le_one z) freq_bounds.1.le
    have h₃ : -(1/2) ≤ (-(Real.sin z) * freq / 2) / wave t :=
      (le_div_iff₀ hp).mpr (by linarith [freq_bounds.2, (wave_bounds t).1])
    have h₄ : (-(Real.sin z) * freq / 2) / wave t ≤ 1/2 :=
      (div_le_iff₀ hp).mpr (by linarith [freq_bounds.2, (wave_bounds t).1])
    unfold d
    constructor <;> linarith

theorem phi_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : phi a ≤ phi b := by
  rcases ha.eq_or_lt with e | h
  · rw [← e, phi_zero]
    exact le_trans (by positivity) (phi_bounds b).1
  exact (ratio_bounds posPhi elasticity (a := ⟨a,h⟩) (b := ⟨b,h.trans_le hab⟩) hab).1

theorem phi_subadd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : phi (a+b) ≤ phi a + phi b := by
  rcases ha.eq_or_lt with e | ha
  · simp [← e]
  rcases hb.eq_or_lt with e | hb
  · simp [← e]
  have h := add_pos ha hb
  have h₁ : phi (a+b) / (a+b) ≤ phi a / a :=
    (ratio_bounds posPhi elasticity (a := ⟨a,ha⟩) (b := ⟨a+b,h⟩) (by dsimp; linarith)).2
  have h₂ : phi (a+b) / (a+b) ≤ phi b / b :=
    (ratio_bounds posPhi elasticity (a := ⟨b,hb⟩) (b := ⟨a+b,h⟩) (by dsimp; linarith)).2
  have h₃ := add_le_add ((le_div_iff₀ ha).mp h₁) ((le_div_iff₀ hb).mp h₂)
  rwa [← mul_add, div_mul_cancel₀ _ h.ne'] at h₃

/-- The new distance on a real line or, by restriction, on the unit interval. -/
def rho (x y : ℝ) := phi |x - y|

theorem rho_triangle (x y z : ℝ) : rho x z ≤ rho x y + rho y z :=
  (phi_mono (abs_nonneg _) (abs_sub_le x y z)).trans (phi_subadd (abs_nonneg _) (abs_nonneg _))

theorem rho_comm (x y : ℝ) : rho x y = rho y x := by rw [rho, rho, abs_sub_comm]

theorem rho_eq_zero (x y : ℝ) : rho x y = 0 ↔ x = y := by
  constructor
  · intro e
    by_contra h
    exact (phi_pos (abs_pos.mpr (sub_ne_zero.mpr h))).ne' e
  · rintro rfl
    simp [rho]

theorem rho_nonneg (x y : ℝ) : 0 ≤ rho x y :=
  le_trans (by positivity) (phi_bounds |x - y|).1

section Oscillation

theorem continuous_phi : Continuous phi := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  by_cases ht : t = 0
  · subst t
    rw [ContinuousAt, phi_zero]
    have hl : Tendsto (fun x : ℝ => Real.sqrt x / 2) (𝓝 0) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.div_const 2
    have hu : Tendsto (fun x : ℝ => 3 * Real.sqrt x / 2) (𝓝 0) (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.continuousAt (x := 0)).tendsto.const_mul 3).div_const 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun x => (phi_bounds x).1)
      (fun x => (phi_bounds x).2)
  · have hw : Continuous wave := by unfold wave; fun_prop
    exact Real.continuous_sqrt.continuousAt.mul (hw.continuousAt.comp (Real.continuousAt_log ht))

private theorem sin_sq_bound (x : ℝ) : Real.sin x ^ 2 ≤ x ^ 2 := by
  have aux {t : ℝ} (ht : 0 < t) : Real.sin t ^ 2 ≤ t ^ 2 := by
    obtain ⟨c, _, he⟩ := exists_deriv_eq_slope Real.sin ht Real.continuous_sin.continuousOn
      (fun z _ => (Real.hasDerivAt_sin z).differentiableAt.differentiableWithinAt)
    rw [(Real.hasDerivAt_sin _).deriv, Real.sin_zero, sub_zero, sub_zero] at he
    rw [← (eq_div_iff ht.ne').mp he, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [Real.sin_sq_add_cos_sq c, sq_nonneg (Real.sin c)])
  rcases lt_trichotomy 0 x with h | h | h
  · exact aux h
  · simp [← h]
  · simpa using aux (neg_pos.mpr h)

/-- The loss in the cosine term is bounded by a hyperbolic cosine. -/
private theorem cos_compare (s : ℝ) :
    1 - Real.cos (freq * s) ≤ Real.cosh (s / 2) - 1 := by
  have h₁ : (freq * s / 2)^2 ≤ (s / 4)^2 := by
    have hf : freq ^ 2 ≤ (1/2 : ℝ)^2 :=
      pow_le_pow_left₀ freq_bounds.1.le freq_bounds.2 _
    linarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg s)]
  have h₂ : (s / 4)^2 ≤ Real.sinh (s / 4)^2 := by
    rcases le_total 0 (s / 4) with h | h
    · exact pow_le_pow_left₀ h (Real.self_le_sinh_iff.mpr h) _
    · nlinarith [Real.sinh_le_self_iff.mpr h]
  have h₃ := Real.cos_two_mul' (freq * s / 2)
  rw [show 2 * (freq * s / 2) = freq * s by ring] at h₃
  have h₄ := Real.cosh_two_mul (s / 4)
  rw [show 2 * (s / 4) = s / 2 by ring] at h₄
  linarith only [h₁, h₂, h₃, h₄, sin_sq_bound (freq * s / 2),
    Real.sin_sq_add_cos_sq (freq * s / 2), Real.cosh_sq (s / 4)]

theorem cos_envelope {x : ℝ} (hx : 0 < x) :
    Real.sqrt x * (1 - Real.cos (freq * Real.log x)) ≤ (x+1)/2 - Real.sqrt x := by
  have h := mul_le_mul_of_nonneg_left (cos_compare (Real.log x)) (Real.sqrt_nonneg x)
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_half, Real.exp_log hx] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_sub, ← mul_div_assoc, mul_add, mul_inv_cancel₀ (Real.sqrt_pos.2 hx).ne',
      ← sq, Real.sq_sqrt hx.le]
  ring

private theorem sqrt_minorant {x : ℝ} (hx : 0 ≤ x) : x - x^2 / 6 ≤ Real.sqrt x := by
  have h : ∀ t : ℝ, 0 ≤ t → t^2 - (t^2)^2 / 6 ≤ t := by
    intro t ht
    have hc : 0 ≤ t^3 - 6*t + 6 := by
      rcases le_total t 1 with h | h
      · linarith [pow_nonneg ht 3]
      · linarith [mul_nonneg (sq_nonneg (t-3/2)) (show 0 ≤ t+3 by linarith)]
    linarith [mul_nonneg ht hc]
  simpa only [Real.sq_sqrt hx] using h (Real.sqrt x) (Real.sqrt_nonneg x)

def scaled (n : ℕ) (t : ℝ) := Real.sqrt n * phi t

theorem scaled_phase (j : ℕ) {t : ℝ} (ht : 0 < t) :
    scaled (B^j) t = Real.sqrt ((B:ℝ)^j * t) *
      (1 + (-1:ℝ)^j * Real.cos (freq * Real.log ((B:ℝ)^j * t)) / 2) := by
  have hb : 1 < (B:ℝ) := by exact_mod_cast (show 1 < B by linarith [B_large])
  have hp : 0 < (B:ℝ)^j := by positivity
  have hfreq : freq * Real.log (B:ℝ) = π := div_mul_cancel₀ _ (Real.log_pos hb).ne'
  have he : freq * Real.log ((B:ℝ)^j * t) - j * π = freq * Real.log t := by
    rw [Real.log_mul hp.ne' ht.ne', Real.log_pow]
    linear_combination (j:ℝ) * hfreq
  unfold scaled phi wave
  rw [Nat.cast_pow, Real.sqrt_mul hp.le, mul_assoc, ← Real.cos_sub_nat_mul_pi, he]

theorem high_gap (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let x := ((B:ℝ)^(2*k) * t)
    7/4 * x - 1/3 * x^2 - 1/4 ≤ scaled (B^(2*k)) t := by
  dsimp only
  rcases ht.eq_or_lt with e | ht
  · simp [← e, scaled]
  rw [scaled_phase (2*k) ht, pow_mul (-1:ℝ)]
  rw [show (-1:ℝ)^2 = 1 by norm_num, one_pow, one_mul]
  have hp : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by linarith [B_large])
  have hx : 0 < (B:ℝ)^(2*k) * t := by positivity
  linarith only [cos_envelope hx, sqrt_minorant hx.le]

theorem low_gap (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    scaled (B^(2*k+1)) t ≤ ((B:ℝ)^(2*k+1) * t + 1)/4 := by
  rcases ht.eq_or_lt with e | ht
  · simp [← e, scaled]
  rw [scaled_phase (2*k+1) ht, pow_succ (-1:ℝ), pow_mul (-1:ℝ)]
  rw [show (-1:ℝ)^2 = 1 by norm_num, one_pow, one_mul]
  have hp : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by linarith [B_large])
  have hx : 0 < (B:ℝ)^(2*k+1) * t := by positivity
  linarith only [cos_envelope hx]

end Oscillation

section Integrals
open intervalIntegral

/-- Complement of a uniform spacing has density n s^(n-1) on (0,1).
The test function is evaluated on the spacing. -/
def gapAverage (n : ℕ) (f : ℝ → ℝ) :=
  (n:ℝ) * ∫ s in (0:ℝ)..1, s^(n-1) * f (1-s)

theorem gap_mono (n : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ g t) : gapAverage n f ≤ gapAverage n g := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply intervalIntegral.integral_mono_on zero_le_one
    ((show Continuous (fun s : ℝ => s^(n-1) * f (1-s)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun s : ℝ => s^(n-1) * g (1-s)) by fun_prop).intervalIntegrable _ _)
  intro s hs
  exact mul_le_mul_of_nonneg_left (h (1-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    (pow_nonneg hs.1 _)

/-- Integrate any quadratic test polynomial for a rescaled spacing. -/
theorem gap_quadratic {n : ℕ} (hn : 0 < n) (a b c : ℝ) :
    gapAverage n (fun t => a * ((n:ℝ)*t)^2 + b * ((n:ℝ)*t) + c) =
    a * (2*(n:ℝ)^2 / (((n:ℝ)+1)*((n:ℝ)+2))) + b * ((n:ℝ)/((n:ℝ)+1)) + c := by
  let u := a * (n:ℝ)^2 + b * (n:ℝ) + c
  let v := -2*a*(n:ℝ)^2 - b*(n:ℝ)
  let w := a*(n:ℝ)^2
  have he : (fun s : ℝ => s^(n-1) * (a*((n:ℝ)*(1-s))^2 + b*((n:ℝ)*(1-s)) + c)) =
      fun s => u * s^(n-1) + v * s^n + w * s^(n+1) := by
    funext s
    have h : s^n = s^(n-1) * s := by rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [pow_succ s n, h]
    dsimp only [u, v, w]
    ring
  have cont (d : ℝ) (k : ℕ) : Continuous (fun s : ℝ => d * s^k) := by fun_prop
  have h₁ := (cont u (n-1)).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have h₂ := (cont v n).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have h₃ := (cont w (n+1)).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  unfold gapAverage
  rw [he, intervalIntegral.integral_add (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂]
  simp only [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero, Nat.cast_add, Nat.cast_one, Nat.cast_sub hn]
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  dsimp only [u, v, w]
  rw [sub_add_cancel, add_assoc (n:ℝ) 1 1, show (1:ℝ)+1=2 by norm_num]
  field_simp <;> ring

/-- The expected normalized sum of n-1 internal gaps under the uniform spacing law. -/
def expected (n : ℕ) := (((n:ℝ)-1)/n) * gapAverage n (scaled n)

theorem continuous_scaled (n : ℕ) : Continuous (scaled n) :=
  continuous_const.mul continuous_phi

theorem expected_high {n : ℕ} (hn : 100 ≤ n) (k : ℕ) (he : n = B^(2*k)) :
    3/4 ≤ expected n := by
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hf : 99/100 ≤ ((n:ℝ)-1)/n := (le_div_iff₀ hp).2 (by linarith)
  have h₁ : 99/100 ≤ (n:ℝ)/((n:ℝ)+1) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have h₂ : 2*(n:ℝ)^2 / (((n:ℝ)+1)*((n:ℝ)+2)) ≤ 2 :=
    (div_le_iff₀ (by positivity)).2 (by linarith)
  have hm := gap_mono n
    (f := fun t => (-1/3) * ((n:ℝ)*t)^2 + (7/4) * ((n:ℝ)*t) + (-1/4))
    (by fun_prop) (continuous_scaled n) (by
      intro t ht
      subst n
      rw [Nat.cast_pow]
      linarith only [high_gap k ht.1])
  rw [gap_quadratic (show 0 < n by omega)] at hm
  have hm' : 4/5 ≤ gapAverage n (scaled n) := by linarith
  exact le_trans (show (3:ℝ)/4 ≤ 99/100 * (4/5) by norm_num)
    (mul_le_mul hf hm' (by norm_num) (by linarith))

theorem expected_low {n : ℕ} (hn : 100 ≤ n) (k : ℕ) (he : n = B^(2*k+1)) :
    expected n ≤ 1/2 := by
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hf : ((n:ℝ)-1)/n ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
  have hf' : 0 ≤ ((n:ℝ)-1)/n := div_nonneg (by linarith) hp.le
  have h₁ : (n:ℝ)/((n:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hm := gap_mono n (continuous_scaled n)
    (g := fun t => 0 * ((n:ℝ)*t)^2 + (1/4) * ((n:ℝ)*t) + (1/4))
    (by fun_prop) (by
      intro t ht
      subst n
      rw [Nat.cast_pow]
      linarith only [low_gap k ht.1])
  rw [gap_quadratic (show 0 < n by omega)] at hm
  have hm' : gapAverage n (scaled n) ≤ 1/2 := by linarith
  unfold expected
  exact (mul_le_mul_of_nonneg_left hm' hf').trans (by linarith)

/-- The two infinite subsequences are separated, so the spacing integrals have no limit. -/
theorem expected_no_limit (L : ℝ) : ¬ Tendsto expected atTop (𝓝 L) := by
  intro hc
  have hg := Nat.tendsto_pow_atTop_atTop_of_one_lt (show 1 < B by linarith [B_large])
  have he : Tendsto (fun k : ℕ => B^(2*k)) atTop atTop :=
    hg.comp (tendsto_atTop_mono (f := fun n : ℕ => n) (g := fun n : ℕ => 2*n)
      (fun n => by dsimp; omega) tendsto_id)
  have ho : Tendsto (fun k : ℕ => B^(2*k+1)) atTop atTop :=
    hg.comp (tendsto_atTop_mono (f := fun n : ℕ => n) (g := fun n : ℕ => 2*n+1)
      (fun n => by dsimp; omega) tendsto_id)
  have hl : 3/4 ≤ L := ge_of_tendsto (hc.comp he) <|
    (he.eventually (eventually_ge_atTop 100)).mono fun k hk => expected_high hk k rfl
  have hu : L ≤ 1/2 := le_of_tendsto (hc.comp ho) <|
    (ho.eventually (eventually_ge_atTop 100)).mono fun k hk => expected_low hk k rfl
  linarith

end Integrals

section Geometry
open MeasureTheory

/-- A ball in the interval, with ordinary Lebesgue mass. -/
def unitBall (x r : ℝ) := {y : ℝ | y ∈ Icc (0:ℝ) 1 ∧ rho x y < r}

/-- Two-dimensional Ahlfors regularity of Lebesgue measure with the new metric. -/
theorem regular {x r : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hr : 0 < r) (hr' : r ≤ 1) :
    r^2 / 4 ≤ volume.real (unitBall x r) ∧ volume.real (unitBall x r) ≤ 8*r^2 := by
  have hsub : unitBall x r ⊆ Icc (x-4*r^2) (x+4*r^2) := by
    intro y hy
    have he : Real.sqrt |x-y| < 2*r := by
      have hxy : phi |x-y| < r := hy.2
      linarith [(phi_bounds |x-y|).1]
    have h := abs_lt.mp ((Real.sqrt_lt' (by positivity)).mp he)
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hfin : volume (unitBall x r) ≠ ⊤ :=
    ne_of_lt ((measure_mono hsub).trans_lt measure_Icc_lt_top)
  constructor
  · have hsmall {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hg : |x-y| < r^2/4) : y ∈ unitBall x r := by
      have he : Real.sqrt |x-y| < r/2 := (Real.sqrt_lt' (by positivity)).mpr (by linarith)
      exact ⟨hy, show phi |x-y| < r by linarith [(phi_bounds |x-y|).2]⟩
    have hlt : r^2/4 ≤ 1/4 := by nlinarith
    rcases le_total x (1/2) with h | h
    · have hi : Ioo x (x+r^2/4) ⊆ unitBall x r := by
        intro y hy
        exact hsmall ⟨hx.1.trans hy.1.le, by linarith [hy.2]⟩
          (abs_lt.mpr ⟨by linarith [hy.2], by nlinarith [hy.1]⟩)
      apply le_trans _ (measureReal_mono hi hfin)
      rw [Real.volume_real_Ioo]
      exact le_max_of_le_left (by linarith)
    · have hi : Ioo (x-r^2/4) x ⊆ unitBall x r := by
        intro y hy
        exact hsmall ⟨by linarith [hy.1], hy.2.le.trans hx.2⟩
          (abs_lt.mpr ⟨by nlinarith [hy.2], by linarith [hy.1]⟩)
      apply le_trans _ (measureReal_mono hi hfin)
      rw [Real.volume_real_Ioo]
      exact le_max_of_le_left (by linarith)
  · apply le_trans (measureReal_mono hsub (ne_of_lt measure_Icc_lt_top))
    rw [Real.volume_real_Icc]
    exact max_le (by linarith) (by positivity)

end Geometry

section RandomGaps
open MeasureTheory Finset

/-- Normalized sum for the n-1 internal gaps. -/
def score (n : ℕ) (g : ℕ → ℝ) :=
  (∑ i ∈ Finset.range (n-1), scaled n (g i)) / n

theorem score_bound (n : ℕ) (g : ℕ → ℝ) (hnn : ∀ i ∈ Finset.range (n-1), 0 ≤ g i)
    (hs : (∑ i ∈ Finset.range (n-1), g i) ≤ 1) : ‖score n g‖ ≤ 3/2 := by
  by_cases h : n = 0
  · simp [h, score]
    norm_num
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  have hlow : 0 ≤ score n g :=
    div_nonneg (Finset.sum_nonneg (fun i _ =>
      mul_nonneg (Real.sqrt_nonneg _) ((show 0 ≤ Real.sqrt (g i) / 2 by positivity).trans
        (phi_bounds (g i)).1))) hp.le
  rw [Real.norm_eq_abs, abs_of_nonneg hlow, score, div_le_iff₀ hp]
  calc
    _ ≤ ∑ i ∈ Finset.range (n-1), (3/4 * ((n:ℝ)*g i + 1)) := by
      apply Finset.sum_le_sum
      intro i hi
      have h₁ := mul_le_mul_of_nonneg_left (phi_bounds (g i)).2 (Real.sqrt_nonneg (n:ℝ))
      have h₂ := sq_nonneg (Real.sqrt n * Real.sqrt (g i) - 1)
      rw [sub_sq, mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt (hnn i hi)] at h₂
      unfold scaled
      linarith
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, Nat.cast_sub (Nat.pos_of_ne_zero h), Nat.cast_one]
      linarith [mul_le_mul_of_nonneg_left hs hp.le]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A statement about random gaps, with the uniform-spacing marginal identity explicit.
Only this one test function per gap is required. No independence of gaps is assumed. -/
theorem no_ae_limit (g : ℕ → ℕ → Ω → ℝ)
    (hint : ∀ n, ∀ i ∈ Finset.range (n-1), Integrable (fun a => scaled n (g n i a)) μ)
    (hlaw : ∀ n, ∀ i ∈ Finset.range (n-1),
      (∫ a, scaled n (g n i a) ∂μ) = gapAverage n (scaled n))
    (hrange : ∀ n, ∀ᵐ a ∂μ, (∀ i ∈ Finset.range (n-1), 0 ≤ g n i a) ∧
      (∑ i ∈ Finset.range (n-1), g n i a) ≤ 1)
    (L : Ω → ℝ) :
    ¬ (∀ᵐ a ∂μ, Tendsto (fun n => score n (fun i => g n i a)) atTop (𝓝 (L a))) := by
  intro hlim
  let F := fun n a => score n (fun i => g n i a)
  have hF (n : ℕ) : Integrable (F n) μ :=
    (integrable_finset_sum _ (hint n)).div_const _
  have hbound (n : ℕ) : ∀ᵐ a ∂μ, ‖F n a‖ ≤ 3/2 :=
    (hrange n).mono fun a ha => score_bound _ _ ha.1 ha.2
  have he (n : ℕ) : (∫ a, F n a ∂μ) = expected n := by
    unfold F score
    rw [integral_div, integral_finset_sum _ (hint n),
      Finset.sum_congr rfl (hlaw n), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    by_cases h : n = 0
    · simp [h, expected]
    rw [Nat.cast_sub (Nat.pos_of_ne_zero h), Nat.cast_one, expected]
    ring
  have hconv := tendsto_integral_of_dominated_convergence (fun _ => (3:ℝ)/2)
    (fun n => (hF n).aestronglyMeasurable) (integrable_const _ ) hbound hlim
  simp only [he] at hconv
  exact expected_no_limit _ hconv

end RandomGaps
end GK.LogMetric
