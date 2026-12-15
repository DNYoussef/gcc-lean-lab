import GrossmanKatz.Transport

/-! # Geometric, anageometric and bigeometric systems
See Non-Newtonian Calculus, chapters 2–4, and chapter 2 in each of
The First Nonlinear System and Bigeometric Calculus. The 1972 "geometric"
calculus and the later "exponential" calculus use the same pair of scales.
-/
noncomputable section
open Set Filter Topology MeasureTheory
namespace GK
variable {A B : Type*} {α : Scale A} {β : Scale B}

/-- Restrict an ordinary function to strictly positive arguments. -/
def onPos (f : ℝ → B) (x : Pos) := f x.val

/-- Real-valued representative on the positive axis. Its values elsewhere play no role. -/
def realExtension (f : Pos → B) (x : ℝ) := f (geometric (Real.log x))

@[simp] theorem onPos_realExtension (f : Pos → B) : onPos (realExtension f) = f := by
  funext x
  exact congrArg f (geometric.apply_symm_apply x)

@[simp] theorem realExtension_val (f : Pos → B) (x : Pos) : realExtension f x.val = f x :=
  congrArg f (geometric.apply_symm_apply x)

theorem realExtension_onPos (f : ℝ → B) (x : ℝ) (hx : 0 < x) :
    realExtension (onPos f) x = f x := by simp [realExtension, onPos, Real.exp_log hx]

/-- Geometric addition is multiplication. Scalar multiplication becomes a real power. -/
def raise (x : Pos) (c : ℝ) : Pos := ⟨x.val ^ c, Real.rpow_pos_of_pos x.property _⟩

theorem raise_eq (x : Pos) (c : ℝ) : raise x c = mul geometric (geometric c) x := by
  apply Subtype.ext
  simp [raise, mul, Real.rpow_def_of_pos x.property, mul_comm]

theorem geo_gradient (α : Scale A) (f : A → Pos) (a b : A) :
    (gradient α geometric f a b).val =
      ((f b).val / (f a).val) ^ (α.symm b - α.symm a)⁻¹ := by
  rw [Real.rpow_def_of_pos (div_pos (f b).property (f a).property),
    Real.log_div (f b).property.ne' (f a).property.ne']
  simp [gradient, div_eq_mul_inv]

theorem geo_gradient_mul (α : Scale A) (f g : A → Pos) (a b : A) :
    (gradient α geometric (fun x => add geometric (f x) (g x)) a b).val =
      (gradient α geometric f a b).val * (gradient α geometric g a b).val := by
  simp only [gradient, add, Equiv.symm_apply_apply, geometric_apply]
  rw [← Real.exp_add]
  congr 1; ring

theorem geo_limit_iff {f : A → Pos} {a : A} {d : Pos} :
    TendsTo α geometric f a d ↔
    Tendsto (fun t => (f (α t)).val) (𝓝[≠] (α.symm a)) (𝓝 d.val) := by
  constructor
  · intro h
    have ht := Real.continuous_exp.continuousAt.tendsto.comp
      (show Tendsto (coord α geometric f) _ (𝓝 (geometric.symm d)) from h)
    simpa [Function.comp_def, coord, Real.exp_log d.property,
      Real.exp_log (f _).property] using ht
  · intro h; exact h.log d.property.ne'

theorem geometric_hasD_iff {f : ℝ → Pos} {a : ℝ} {d : Pos} :
    HasD classical geometric f d a ↔
      HasDerivAt (fun t => (f t).val) ((f a).val * Real.log d.val) a := by
  constructor
  · intro h
    simpa [coord_def, Real.exp_log (f _).property] using HasDerivAt.exp h
  · intro h
    simpa [mul_div_cancel_left₀ _ (f a).property.ne'] using h.log (f a).property.ne'

theorem hasD_geometric {f : ℝ → Pos} {a s : ℝ}
    (h : HasDerivAt (fun t => (f t).val) s a) :
    HasD classical geometric f (geometric (s / (f a).val)) a := by
  rw [geometric_hasD_iff, geometric_apply, Real.log_exp, mul_div_cancel₀ _ (f a).property.ne']
  exact h

/-- Differentiating in log input coordinates, for an arbitrary output scale. -/
theorem log_input_iff {f : ℝ → B} {a : Pos} {d : B} :
    HasD geometric β (onPos f) d a ↔
    HasDerivAt (fun x => β.symm (f x)) (β.symm d / a.val) a.val := by
  constructor
  · intro h
    have h' := HasDerivAt.comp_of_eq a.val h (Real.hasDerivAt_log a.property.ne') rfl
    rw [div_eq_mul_inv]
    apply h'.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds a.property] with t ht
    simp [Function.comp_def, coord, onPos, Real.exp_log (show 0 < t from ht)]
  · intro h
    have h' := h.comp_of_eq (Real.log a.val) (Real.hasDerivAt_exp _) (Real.exp_log a.property).symm
    rw [Real.exp_log a.property, div_mul_cancel₀ _ a.property.ne'] at h'
    exact h'

theorem hasD_anageometric {f : ℝ → ℝ} {a : Pos} {s : ℝ} (h : HasDerivAt f s a.val) :
    HasD geometric classical (onPos f) (a.val * s) a := by
  rw [log_input_iff, classical_symm, mul_div_cancel_left₀ _ a.property.ne']
  exact h

/-- Existence and the exact classical derivative recovered from a bigeometric derivative. -/
theorem bigeometric_hasD_iff {f : ℝ → Pos} {a d : Pos} :
    HasD geometric geometric (onPos f) d a ↔
      HasDerivAt (fun t => (f t).val) ((f a.val).val * (Real.log d.val / a.val)) a.val := by
  rw [log_input_iff]
  constructor
  · intro h; simpa [Real.exp_log (f _).property] using h.exp
  · intro h
    simpa [mul_div_cancel_left₀ _ (f a.val).property.ne'] using h.log (f a.val).property.ne'

/-- Resiliency is the exponential of elasticity. -/
theorem hasD_bigeometric {f : ℝ → Pos} {a : Pos} {s : ℝ}
    (h : HasDerivAt (fun t => (f t).val) s a.val) :
    HasD geometric geometric (onPos f) (geometric (a.val * s / (f a.val).val)) a := by
  rw [bigeometric_hasD_iff, geometric_apply, Real.log_exp]
  apply h.congr_deriv
  have ha := a.property.ne'
  have hf := (f a.val).property.ne'
  field_simp <;> ring

theorem bigeometric_elasticity {f : ℝ → Pos} {a : Pos} {s : ℝ}
    (h : HasDerivAt (fun t => (f t).val) s a.val) :
    Real.log (D geometric geometric (onPos f) a).val = a.val * s / (f a.val).val := by
  rw [(hasD_bigeometric h).D_eq, geometric_apply, Real.log_exp]

theorem geo_hasD_mul {f g : A → Pos} {a : A} {d e : Pos}
    (h : HasD α geometric f d a) (k : HasD α geometric g e a) :
    HasD α geometric (fun x => add geometric (f x) (g x)) (add geometric d e) a :=
  h.add k

theorem geo_hasD_pow {f : A → Pos} {a : A} {d : Pos}
    (h : HasD α geometric f d a) (c : ℝ) :
    HasD α geometric (fun x => raise (f x) c) (raise d c) a := by
  simp only [raise_eq]; exact h.const_mul _

theorem shift_bigeometric (p q : Pos) (f : Pos → Pos) (x : Pos) :
    (shift geometric geometric p q f (add geometric x p)).val = (f x).val * q.val := by
  rw [shift_apply, geo_add]

/-- Change both units independently. The same derivative value works in both systems. -/
theorem bigeometric_scale_free (p q : Pos) {f : Pos → Pos} {a d : Pos} :
    HasD geometric geometric (shift geometric geometric p q f) d (add geometric a p) ↔
    HasD geometric geometric f d a := shift_hasD_iff p q

theorem geometric_uniform (m c t : ℝ) :
    (uniform classical geometric m c t).val = Real.exp (m * t + c) := rfl

theorem bigeometric_uniform (m c : ℝ) (x : Pos) :
    (uniform geometric geometric m c x).val = Real.exp c * x.val ^ m := by
  simp [uniform, lift, Real.exp_add, Real.rpow_def_of_pos x.property, mul_comm]

theorem geometric_integral (f : ℝ → Pos) (a b : ℝ) :
    (integral classical geometric f a b).val = Real.exp (∫ t in a..b, Real.log (f t).val) :=
  rfl

theorem geometric_average (f : ℝ → Pos) (a b : ℝ) :
    (average classical geometric f a b).val =
      Real.exp ((∫ t in a..b, Real.log (f t).val) / (b - a)) := rfl

theorem geo_integral_mul {f g : A → Pos} {a b : A}
    (h : IntegrableOnScale α geometric f a b) (k : IntegrableOnScale α geometric g a b) :
    (integral α geometric (fun x => add geometric (f x) (g x)) a b).val =
      (integral α geometric f a b).val * (integral α geometric g a b).val := by
  rw [integral_add h k, geo_add]

theorem geo_integral_pow (α : Scale A) (f : A → Pos) (a b : A) (c : ℝ) :
    (integral α geometric (fun x => raise (f x) c) a b).val =
      (integral α geometric f a b).val ^ c := by
  simp only [raise_eq, integral_const_mul]
  rw [← raise_eq]; rfl

/-- Change of variable t = log x. Only the original positive interval is used. -/
theorem log_input_integral {f : ℝ → B} {a b : Pos} (hab : a.val ≤ b.val)
    (hf : ContOn geometric β (onPos f) a b) :
    integral geometric β (onPos f) a b = β (∫ x in a.val..b.val, β.symm (f x) / x) := by
  have hp (t : ℝ) (ht : t ∈ uIcc a.val b.val) : 0 < t :=
    a.property.trans_le ((uIcc_of_le hab ▸ ht : t ∈ Icc a.val b.val).1)
  have hl : ContinuousOn (coord geometric β (onPos f)) (Real.log '' uIcc a.val b.val) := by
    apply ContinuousOn.mono hf
    rw [geometric_symm, geometric_symm, uIcc_of_le (Real.log_le_log a.property hab)]
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc a.val b.val := uIcc_of_le hab ▸ ht
    exact ⟨Real.log_le_log a.property ht'.1, Real.log_le_log (hp t ht) ht'.2⟩
  have he := intervalIntegral.integral_comp_mul_deriv' (f := Real.log) (f' := fun t => t⁻¹)
    (fun t ht => Real.hasDerivAt_log (hp t ht).ne')
    (continuousOn_id.inv₀ fun t ht => (hp t ht).ne') hl
  rw [integral, geometric_symm, geometric_symm, ← he]
  apply congrArg β
  apply intervalIntegral.integral_congr
  intro t ht
  simp [Function.comp_def, coord, onPos, Real.exp_log (hp t ht), div_eq_mul_inv]

theorem bigeometric_integral {f : ℝ → Pos} {a b : Pos} (hab : a.val ≤ b.val)
    (hf : ContOn geometric geometric (onPos f) a b) :
    (integral geometric geometric (onPos f) a b).val =
      Real.exp (∫ x in a.val..b.val, Real.log (f x).val / x) := by
  rw [log_input_integral hab hf]; rfl

theorem anageometric_integral {f : ℝ → ℝ} {a b : Pos} (hab : a.val ≤ b.val)
    (hf : ContOn geometric classical (onPos f) a b) :
    integral geometric classical (onPos f) a b = ∫ x in a.val..b.val, f x / x :=
  log_input_integral hab hf

end GK
