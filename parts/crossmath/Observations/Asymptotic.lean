import CrossMath.Leading

/-! First derivatives of logarithms with a variable positive prefactor. -/
/-!
A positive prefactor can vary with the log radius. In `factor` it has a positive finite limit
and its derivative tends to zero. The derivative of the logarithm of one plus the weighted
exponential then tends to the larger of zero and the exponent. At exponent zero the limit is
still zero.

The proof combines the log chain rule [HughesEtAl2018a] with exponential decay
[HughesEtAl2018b]. After changing back to radius the limit describes a logarithmic derivative as
in [Rehak2016], Section 2. That criterion assumes a continuous derivative. `Trend` requires
differentiability everywhere and convergence of the derivative at positive infinity.

References
[Rehak2016] P. Rehak, Methods in Half-Linear Asymptotic Theory, Electronic Journal of
Differential Equations 267, 2016.
[HughesEtAl2018a] C. Hughes, A. P. Sudhir, J. Lo and C. Sonne,
Analysis.SpecialFunctions.Log.Deriv, Mathlib, file copyright year, 2018.
[HughesEtAl2018b] C. Hughes, A. P. Sudhir, J. Lo and C. Sonne, Analysis.SpecialFunctions.Exp,
Mathlib, file copyright year, 2018.
-/
noncomputable section
namespace Observations.Asymptotic
open Filter Topology Real

/-- The function has a derivative at every real input and those derivatives tend to the given
limit at positive infinity. -/
def Trend (f : ℝ → ℝ) (l : ℝ) :=
  ∃ d : ℝ → ℝ, (∀ t, HasDerivAt f (d t) t) ∧ Tendsto d atTop (𝓝 l)

/-- The values approach the specified limit and the derivatives approach zero. -/
def Flat (f : ℝ → ℝ) (l : ℝ) := Tendsto f atTop (𝓝 l) ∧ Trend f 0

variable {f g : ℝ → ℝ} {l m : ℝ}

/-- Pointwise uniqueness identifies the witnessing derivative with the derivative function. -/
theorem Trend.limit (h : Trend f l) : Tendsto (deriv f) atTop (𝓝 l) := by
  obtain ⟨d,hd,hl⟩ := h
  -- Use uniqueness at each input before passing to the limit.
  exact hl.congr fun t => (hd t).deriv.symm

/-- Adding two functions adds their limiting derivatives. -/
theorem Trend.add (h : Trend f l) (k : Trend g m) :
    Trend (fun t => f t + g t) (l+m) := by
  obtain ⟨d,hd,hl⟩ := h
  obtain ⟨e,he,hm⟩ := k
  exact ⟨_, fun t => (hd t).add (he t), hl.add hm⟩

/-- A constant has its own value as limit and derivative zero everywhere. -/
theorem Flat.const (c : ℝ) : Flat (fun _ => c) c :=
  ⟨tendsto_const_nhds, fun _ => 0, fun t => hasDerivAt_const t c, tendsto_const_nhds⟩

/-- Sums retain both the value limits and vanishing derivatives. -/
theorem Flat.add (h : Flat f l) (k : Flat g m) :
    Flat (fun t => f t + g t) (l+m) :=
  ⟨h.1.add k.1, by simpa using h.2.add k.2⟩

/-- In the product rule each derivative tends to zero and its other factor has a finite limit. -/
theorem Flat.mul (h : Flat f l) (k : Flat g m) :
    Flat (fun t => f t * g t) (l*m) := by
  obtain ⟨hf,d,hd,hl⟩ := h
  obtain ⟨hg,e,he,hm⟩ := k
  -- The two product terms have separate limits, both zero.
  exact ⟨hf.mul hg, fun t => d t * g t + f t * e t, fun t => (hd t).mul (he t),
    by simpa using (hl.mul hg).add (hf.mul hm)⟩

/-- Quotients retain these properties when the denominator never vanishes and has nonzero limit. -/
theorem Flat.div (h : Flat f l) (k : Flat g m) (hm0 : m ≠ 0) (hg0 : ∀ t, g t ≠ 0) :
    Flat (fun t => f t / g t) (l/m) := by
  obtain ⟨hf,d,hd,hl⟩ := h
  obtain ⟨hg,e,he,hm⟩ := k
  -- Pointwise nonvanishing permits differentiation. A nonzero limit permits division of
  -- limits.
  refine ⟨hf.div hg hm0, fun t => (d t*g t-f t*e t)/g t^2,
    fun t => (hd t).div (he t) (hg0 t), ?_⟩
  simpa using ((hl.mul hg).sub (hf.mul hm)).div (hg.pow 2) (pow_ne_zero _ hm0)

/-- If f is flat at a nonzero limit and never vanishes, the derivative of log |f(t)| tends to zero
at positive infinity. Flatness includes convergence of the derivative to zero. -/
theorem Flat.logarithm (h : Flat f l) (hl0 : l ≠ 0) (hf0 : ∀ t, f t ≠ 0) :
    Trend (fun t => log (f t)) 0 := by
  obtain ⟨hf,d,hd,hl⟩ := h
  -- Divide the vanishing derivative by the input function with nonzero limit.
  exact ⟨fun t => d t / f t, fun t => (hd t).log (hf0 t), by simpa using hl.div hf hl0⟩

/-- A negative exponential rate makes both the function and its derivative decay. -/
theorem decay {p : ℝ} (hp : p < 0) : Flat (fun t => exp (p*t)) 0 := by
  -- A negative slope sends the argument of the exponential to negative infinity.
  have h : Tendsto (fun t => exp (p*t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp ((tendsto_id (α := ℝ) (x := atTop)).const_mul_atTop_of_neg hp)
  refine ⟨h, fun t => exp (p*t)*p, fun t => by simpa using ((hasDerivAt_id' t).const_mul p).exp, ?_⟩
  simpa using h.mul_const p

/-- Logarithmic slope of a single spectral factor, including exact balance. -/
theorem factor (h : Flat f l) (hl : 0 < l) (hf : ∀ t, 0 < f t) (p : ℝ) :
    Trend (fun t => log (1 + exp (p*t) * f t)) (max 0 p) := by
  -- Check the sign of the exponent before choosing which term to factor out.
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · rw [max_eq_left hp.le]
    -- A decaying exponential leaves one as the limit inside the logarithm.
    exact ((Flat.const 1).add ((decay hp).mul h)).logarithm (by simp)
      (fun t => (by have := hf t; positivity))
  -- At balance the exponential is identically one.
  · simp only [zero_mul,exp_zero,one_mul,max_self]
    exact ((Flat.const 1).add h).logarithm (by positivity)
      (fun t => (by have := hf t; positivity))
  -- For a positive exponent the reciprocal exponential decays and the prefactor supplies a
  -- positive limit.
  · have hh := ((decay (neg_lt_zero.mpr hp)).add h).logarithm (by positivity)
      (fun t => (by have := hf t; positivity))
    have hs : Trend (fun t : ℝ => p*t) p :=
      ⟨fun _ => p*1, fun t => (hasDerivAt_id' t).const_mul p, by simp⟩
    -- Pull out the growing exponential. Its logarithm is linear with slope p.
    have hid (t : ℝ) : log (1 + exp (p*t)*f t) = p*t + log (exp (-p*t)+f t) := by
      have hd : 0 < exp (-p*t) + f t := add_pos (exp_pos _) (hf t)
      rw [show 1 + exp (p*t)*f t = exp (p*t)*(exp (-p*t)+f t) by
        rw [mul_add, ← exp_add, show p*t+ -p*t = 0 by ring,exp_zero],
        log_mul (exp_pos _).ne' hd.ne',log_exp]
    -- The remaining logarithm contributes zero in the derivative limit.
    simp_rw [hid,max_eq_right hp.le]
    simpa using hs.add hh
end Observations.Asymptotic
