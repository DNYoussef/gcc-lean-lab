import CrossMath.Leading

/-! First derivatives of logarithms with a variable positive prefactor. -/
noncomputable section
namespace Observations.Asymptotic
open Filter Topology Real

def Trend (f : ℝ → ℝ) (l : ℝ) :=
  ∃ d : ℝ → ℝ, (∀ t, HasDerivAt f (d t) t) ∧ Tendsto d atTop (𝓝 l)

def Flat (f : ℝ → ℝ) (l : ℝ) := Tendsto f atTop (𝓝 l) ∧ Trend f 0

variable {f g : ℝ → ℝ} {l m : ℝ}

theorem Trend.limit (h : Trend f l) : Tendsto (deriv f) atTop (𝓝 l) := by
  obtain ⟨d,hd,hl⟩ := h
  exact hl.congr fun t => (hd t).deriv.symm

theorem Trend.add (h : Trend f l) (k : Trend g m) :
    Trend (fun t => f t + g t) (l+m) := by
  obtain ⟨d,hd,hl⟩ := h
  obtain ⟨e,he,hm⟩ := k
  exact ⟨_, fun t => (hd t).add (he t), hl.add hm⟩

theorem Flat.const (c : ℝ) : Flat (fun _ => c) c :=
  ⟨tendsto_const_nhds, fun _ => 0, fun t => hasDerivAt_const t c, tendsto_const_nhds⟩

theorem Flat.add (h : Flat f l) (k : Flat g m) :
    Flat (fun t => f t + g t) (l+m) :=
  ⟨h.1.add k.1, by simpa using h.2.add k.2⟩

theorem Flat.mul (h : Flat f l) (k : Flat g m) :
    Flat (fun t => f t * g t) (l*m) := by
  obtain ⟨hf,d,hd,hl⟩ := h
  obtain ⟨hg,e,he,hm⟩ := k
  exact ⟨hf.mul hg, fun t => d t * g t + f t * e t, fun t => (hd t).mul (he t),
    by simpa using (hl.mul hg).add (hf.mul hm)⟩

theorem Flat.div (h : Flat f l) (k : Flat g m) (hm0 : m ≠ 0) (hg0 : ∀ t, g t ≠ 0) :
    Flat (fun t => f t / g t) (l/m) := by
  obtain ⟨hf,d,hd,hl⟩ := h
  obtain ⟨hg,e,he,hm⟩ := k
  refine ⟨hf.div hg hm0, fun t => (d t*g t-f t*e t)/g t^2,
    fun t => (hd t).div (he t) (hg0 t), ?_⟩
  simpa using ((hl.mul hg).sub (hf.mul hm)).div (hg.pow 2) (pow_ne_zero _ hm0)

theorem Flat.logarithm (h : Flat f l) (hl0 : l ≠ 0) (hf0 : ∀ t, f t ≠ 0) :
    Trend (fun t => log (f t)) 0 := by
  obtain ⟨hf,d,hd,hl⟩ := h
  exact ⟨fun t => d t / f t, fun t => (hd t).log (hf0 t), by simpa using hl.div hf hl0⟩

theorem decay {p : ℝ} (hp : p < 0) : Flat (fun t => exp (p*t)) 0 := by
  have h : Tendsto (fun t => exp (p*t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp ((tendsto_id (α := ℝ) (x := atTop)).const_mul_atTop_of_neg hp)
  refine ⟨h, fun t => exp (p*t)*p, fun t => by simpa using ((hasDerivAt_id' t).const_mul p).exp, ?_⟩
  simpa using h.mul_const p

/-- Logarithmic slope of a single spectral factor, including exact balance. -/
theorem factor (h : Flat f l) (hl : 0 < l) (hf : ∀ t, 0 < f t) (p : ℝ) :
    Trend (fun t => log (1 + exp (p*t) * f t)) (max 0 p) := by
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · rw [max_eq_left hp.le]
    exact ((Flat.const 1).add ((decay hp).mul h)).logarithm (by simp)
      (fun t => (by have := hf t; positivity))
  · simp only [zero_mul,exp_zero,one_mul,max_self]
    exact ((Flat.const 1).add h).logarithm (by positivity)
      (fun t => (by have := hf t; positivity))
  · have hh := ((decay (neg_lt_zero.mpr hp)).add h).logarithm (by positivity)
      (fun t => (by have := hf t; positivity))
    have hs : Trend (fun t : ℝ => p*t) p :=
      ⟨fun _ => p*1, fun t => (hasDerivAt_id' t).const_mul p, by simp⟩
    have hid (t : ℝ) : log (1 + exp (p*t)*f t) = p*t + log (exp (-p*t)+f t) := by
      have hd : 0 < exp (-p*t) + f t := add_pos (exp_pos _) (hf t)
      rw [show 1 + exp (p*t)*f t = exp (p*t)*(exp (-p*t)+f t) by
        rw [mul_add, ← exp_add, show p*t+ -p*t = 0 by ring,exp_zero],
        log_mul (exp_pos _).ne' hd.ne',log_exp]
    simp_rw [hid,max_eq_right hp.le]
    simpa using hs.add hh
end Observations.Asymptotic
