import GrossmanKatz.Integral

/-! # The tangent defined by approximation
In Non-Newtonian Calculus §6.3, the tangent wins every pairwise comparison
against another uniform function through the point, sufficiently close to
the point. The neighborhood may depend on the competitor. We prove both
directions of the equivalence with differentiability.
-/
noncomputable section
open Filter Topology Set
namespace GK
variable {A B : Type*} {α : Scale A} {β : Scale B} {f : A → B} {a : A} {d e : B}

def through (α : Scale A) (β : Scale B) (a : A) (y d : B) (x : A) : B :=
  β (β.symm y + β.symm d * (α.symm x - α.symm a))

@[simp] theorem through_self (α : Scale A) (β : Scale B) (a : A) (y d : B) :
    through α β a y d a = y := by simp [through]

theorem through_uniform (α : Scale A) (β : Scale B) (a : A) (y d : B) :
    through α β a y d =
    uniform α β (β.symm d) (β.symm y - β.symm d * α.symm a) := by
  funext x
  simp only [through, uniform, lift, Equiv.apply_eq_iff_eq]
  ring

theorem through_hasD (α : Scale A) (β : Scale B) (a : A) (y d : B) (x : A) :
    HasD α β (through α β a y d) d x := by
  rw [through_uniform]
  simpa using uniform_hasD α β (β.symm d) (β.symm y - β.symm d * α.symm a) x

theorem through_gradient (α : Scale A) (β : Scale B) (f : A → B) {a b : A} (hn : a ≠ b) :
    through α β a (f a) (gradient α β f a b) b = f b := by
  have h := sub_ne_zero.mpr (α.symm.injective.ne hn.symm)
  simp [through, gradient, div_mul_cancel₀ _ h]

theorem isUniform_iff_through (α : Scale A) (β : Scale B) (f : A → B) (a : A) :
    IsUniform α β f ↔ ∃ d, f = through α β a (f a) d := by
  rw [isUniform_iff]
  constructor
  · rintro ⟨m, c, rfl⟩
    exact ⟨β m, by simp [through_uniform, uniform, lift]⟩
  · rintro ⟨d, hd⟩
    exact ⟨_, _, hd.trans (through_uniform α β a (f a) d)⟩

/-- A formulation using only strict local comparison of vertical errors.
Every possible competitor through (a,f a) is covered by isUniform_iff_through. -/
def TangentSlope (α : Scale A) (β : Scale B) (f : A → B) (d : B) (a : A) : Prop :=
  ∀ e : B, e ≠ d → ∀ᶠ t in 𝓝[≠] (α.symm a),
    |coord α β f t - β.symm (through α β a (f a) d (α t))| <
    |coord α β f t - β.symm (through α β a (f a) e (α t))|

private theorem error_eq (α : Scale A) (β : Scale B) (f : A → B) (a : A) (d : B)
    {t : ℝ} (ht : t ≠ α.symm a) :
    |coord α β f t - β.symm (through α β a (f a) d (α t))| =
      |coord α β (gradient α β f a) t - β.symm d| * |t - α.symm a| := by
  rw [← abs_mul]
  congr 1
  simp only [coord, through, gradient, Equiv.symm_apply_apply]
  rw [sub_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr ht)]
  ring

private theorem closer_iff {s : Filter ℝ} {u : ℝ → ℝ} {d : ℝ} :
    Tendsto u s (𝓝 d) ↔ ∀ m, m ≠ d → ∀ᶠ t in s, |u t - d| < |u t - m| := by
  constructor
  · intro h m hm
    have h1 := (h.sub (tendsto_const_nhds (x := d))).abs
    have h2 := (h.sub (tendsto_const_nhds (x := m))).abs
    exact h1.eventually_lt h2 (by simpa using abs_pos.mpr (sub_ne_zero.mpr hm.symm))
  · intro h
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h (d + 2*ε) (by linarith), h (d - 2*ε) (by linarith)] with t hr hl
    rw [Real.dist_eq, abs_lt]
    constructor
    · by_contra! hn
      have ht := neg_le_abs (u t - d)
      rcases le_total 0 (u t - (d - 2*ε)) with hh | hh
      · rw [abs_of_nonneg hh] at hl; linarith
      · rw [abs_of_nonpos hh] at hl; linarith
    · by_contra! hn
      have ht := le_abs_self (u t - d)
      rcases le_total 0 (u t - (d + 2*ε)) with hh | hh
      · rw [abs_of_nonneg hh] at hr; linarith
      · rw [abs_of_nonpos hh] at hr; linarith

theorem hasD_iff_tangent : HasD α β f d a ↔ TangentSlope α β f d a := by
  rw [hasD_iff_limit, TendsTo, closer_iff]
  constructor
  · intro h e he
    filter_upwards [h (β.symm e) (β.symm.injective.ne he), self_mem_nhdsWithin] with t hte ht
    have hn : t ≠ α.symm a := ht
    rw [error_eq α β f a d hn, error_eq α β f a e hn]
    exact mul_lt_mul_of_pos_right hte (abs_pos.mpr (sub_ne_zero.mpr hn))
  · intro h m hm
    have hn : β m ≠ d := by
      intro he
      exact hm (by rw [← he, Equiv.symm_apply_apply])
    filter_upwards [h (β m) hn, self_mem_nhdsWithin] with t ht ht'
    have he : t ≠ α.symm a := ht'
    rw [error_eq α β f a d he, error_eq α β f a (β m) he, Equiv.symm_apply_apply] at ht
    exact lt_of_mul_lt_mul_right ht (abs_nonneg _)

theorem TangentSlope.unique (h : TangentSlope α β f d a) (k : TangentSlope α β f e a) :
    d = e := (hasD_iff_tangent.mpr h).unique (hasD_iff_tangent.mpr k)
end GK
