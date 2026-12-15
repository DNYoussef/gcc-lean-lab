import GrossmanKatz.Arithmetic

/-! # Limits, gradients, differential rules and uniformity
Non-Newtonian Calculus §§6.1–6.3, 6.9. The operator D follows Mathlib's
total convention. Use HasD to certify that a derivative actually exists.
-/
noncomputable section
open Filter Topology Set
namespace GK
variable {A B C : Type*} {α : Scale A} {β : Scale B} {γ : Scale C}
  {f g : A → B} {a b : A} {d e : B}

def TendsTo (α : Scale A) (β : Scale B) (f : A → B) (a : A) (b : B) : Prop :=
  Tendsto (coord α β f) (𝓝[≠] (α.symm a)) (𝓝 (β.symm b))

def ContAt (α : Scale A) (β : Scale B) (f : A → B) (a : A) : Prop :=
  ContinuousAt (coord α β f) (α.symm a)

def ContOn (α : Scale A) (β : Scale B) (f : A → B) (a b : A) : Prop :=
  ContinuousOn (coord α β f) (uIcc (α.symm a) (α.symm b))

def DiffAt (α : Scale A) (β : Scale B) (f : A → B) (a : A) : Prop :=
  DifferentiableAt ℝ (coord α β f) (α.symm a)

theorem TendsTo.unique (h : TendsTo α β f a d) (h' : TendsTo α β f a e) : d = e :=
  β.symm.injective (tendsto_nhds_unique h h')

theorem ContAt.tendsTo (h : ContAt α β f a) : TendsTo α β f a (f a) := by
  unfold TendsTo
  rw [← coord_symm α β f a]
  exact (show ContinuousAt (coord α β f) (α.symm a) from h).continuousWithinAt

theorem HasD.contAt (h : HasD α β f d a) : ContAt α β f a :=
  HasDerivAt.continuousAt h

theorem HasD.diffAt (h : HasD α β f d a) : DiffAt α β f a :=
  HasDerivAt.differentiableAt h

theorem HasD.unique (h : HasD α β f d a) (k : HasD α β f e a) : d = e :=
  β.symm.injective (HasDerivAt.unique h k)

theorem HasD.D_eq (h : HasD α β f d a) : D α β f a = d := by
  rw [D, HasDerivAt.deriv h, Equiv.apply_symm_apply]

theorem DiffAt.hasD (h : DiffAt α β f a) : HasD α β f (D α β f a) a := by
  rw [HasD, D, Equiv.symm_apply_apply]
  exact DifferentiableAt.hasDerivAt h

theorem diffAt_iff : DiffAt α β f a ↔ ∃ d, HasD α β f d a :=
  ⟨fun h => ⟨_, h.hasD⟩, fun ⟨_, h⟩ => h.diffAt⟩

theorem gradient_symm (α : Scale A) (β : Scale B) (f : A → B) (a b : A) :
    gradient α β f b a = gradient α β f a b := by
  unfold gradient
  rw [← neg_sub, ← neg_sub (α.symm b), neg_div_neg_eq]

/-- The definition by a punctured limit of gradients agrees with HasD. -/
theorem hasD_iff_limit : HasD α β f d a ↔ TendsTo α β (gradient α β f a) a d := by
  have heq : coord α β (gradient α β f a) = slope (coord α β f) (α.symm a) := by
    funext t
    rw [slope_def_field, coord_symm]
    simp [coord, gradient]
  rw [HasD, TendsTo, heq, hasDerivAt_iff_tendsto_slope]

theorem coord_def (α : Scale A) (β : Scale B) (f : A → B) :
    coord α β f = fun t => β.symm (f (α t)) := rfl

theorem hasD_const (α : Scale A) (β : Scale B) (c : B) (x : A) :
    HasD α β (fun _ => c) (β 0) x := by
  simpa [HasD, coord_def] using hasDerivAt_const (α.symm x) (β.symm c)

theorem hasD_convert (α : Scale A) (β : Scale B) (x : A) :
    HasD α β (convert α β) (β 1) x := by
  simpa [HasD, coord_def, convert] using hasDerivAt_id' (α.symm x)

theorem HasD.add (h : HasD α β f d a) (k : HasD α β g e a) :
    HasD α β (fun x => GK.add β (f x) (g x)) (GK.add β d e) a := by
  simpa [HasD, coord_def, GK.add] using HasDerivAt.add h k

theorem HasD.sub (h : HasD α β f d a) (k : HasD α β g e a) :
    HasD α β (fun x => GK.sub β (f x) (g x)) (GK.sub β d e) a := by
  simpa [HasD, coord_def, GK.sub] using HasDerivAt.sub h k

theorem HasD.const_mul (h : HasD α β f d a) (c : B) :
    HasD α β (fun x => GK.mul β c (f x)) (GK.mul β c d) a := by
  simpa [HasD, coord_def, GK.mul] using HasDerivAt.const_mul (β.symm c) h

theorem HasD.mul (h : HasD α β f d a) (k : HasD α β g e a) :
    HasD α β (fun x => GK.mul β (f x) (g x))
      (GK.add β (GK.mul β d (g a)) (GK.mul β (f a) e)) a := by
  simpa [HasD, coord_def, GK.add, GK.mul] using HasDerivAt.mul h k

theorem HasD.div (h : HasD α β f d a) (k : HasD α β g e a) (hne : g a ≠ β 0) :
    HasD α β (fun x => GK.div β (f x) (g x))
      (GK.div β (GK.sub β (GK.mul β d (g a)) (GK.mul β (f a) e)) (GK.mul β (g a) (g a))) a := by
  have hn : coord α β g (α.symm a) ≠ 0 := by
    rw [coord_symm]; exact mt β.symm_apply_eq.mp hne
  simpa [HasD, coord_def, GK.div, GK.sub, GK.mul, pow_two] using HasDerivAt.div h k hn

/-- The inner derivative must be expressed in the outer value arithmetic. -/
theorem HasD.comp {u : B → C} {q : C} (hu : HasD β γ u q (f a)) (hf : HasD α β f d a) :
    HasD α γ (u ∘ f) (GK.mul γ q (convert β γ d)) a := by
  have h := HasDerivAt.comp_of_eq (α.symm a) hu hf (coord_symm α β f a).symm
  simpa [HasD, coord_def, GK.mul, convert, Function.comp_def] using h

@[simp] theorem coord_D (α : Scale A) (β : Scale B) (f : A → B) :
    coord α β (D α β f) = deriv (coord α β f) := by
  funext t
  simp [coord, D]

theorem coord_iterate_D (α : Scale A) (β : Scale B) (f : A → B) (n : ℕ) :
    coord α β ((D α β)^[n] f) = (deriv^[n]) (coord α β f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coord_D, ih]

theorem mean_value (hab : lt α a b) (hc : ContOn α β f a b)
    (hd : ∀ x, lt α a x → lt α x b → DiffAt α β f x) :
    ∃ c, lt α a c ∧ lt α c b ∧ HasD α β f (gradient α β f a b) c := by
  unfold lt at hab
  rw [ContOn, uIcc_of_le hab.le] at hc
  have hp (t : ℝ) (ht : t ∈ Ioo (α.symm a) (α.symm b)) :
      DifferentiableAt ℝ (coord α β f) t := by
    simpa only [DiffAt, Equiv.symm_apply_apply] using
      hd (α t) (by simpa [lt] using ht.1) (by simpa [lt] using ht.2)
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope (coord α β f) hab hc
    (fun t ht => (hp t ht).differentiableWithinAt)
  refine ⟨α t, by simpa [lt] using ht.1, by simpa [lt] using ht.2, ?_⟩
  simpa [HasD, gradient] using (hp t ht).hasDerivAt.congr_deriv he

@[simp] theorem coord_uniform (α : Scale A) (β : Scale B) (m c : ℝ) :
    coord α β (uniform α β m c) = fun t => m * t + c := coord_lift _ _ _

theorem uniform_hasD (α : Scale A) (β : Scale B) (m c : ℝ) (x : A) :
    HasD α β (uniform α β m c) (β m) x := by
  simpa [HasD] using ((hasDerivAt_id' (α.symm x)).const_mul m).add_const c

theorem uniform_gradient (β : Scale B) (m c : ℝ) (hne : a ≠ b) (α : Scale A) :
    gradient α β (uniform α β m c) a b = β m := by
  simp only [gradient, uniform, lift, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
  have hn := sub_ne_zero.mpr (α.symm.injective.ne hne.symm)
  apply (div_eq_iff hn).mpr
  ring

/-- Equal input increments imply equal output increments, in the generated arithmetics. -/
def IsUniform (α : Scale A) (β : Scale B) (f : A → B) : Prop :=
  Continuous (coord α β f) ∧ ∀ a b c d, sub α b a = sub α d c →
    GK.sub β (f b) (f a) = GK.sub β (f d) (f c)

/-- The continuous additive equation recovers exactly the book's uniform functions. -/
theorem isUniform_iff : IsUniform α β f ↔ ∃ m c : ℝ, f = uniform α β m c := by
  constructor
  · rintro ⟨hcont, heq⟩
    let F := coord α β f
    have hdiff (x y : ℝ) : F (x + y) - F x = F y - F 0 := by
      exact β.injective (heq (α x) (α (x + y)) (α 0) (α y) (by simp [sub]))
    let T : ℝ →+ ℝ :=
      { toFun := fun x => F x - F 0
        map_zero' := sub_self _
        map_add' := by intro x y; linarith [hdiff x y] }
    have hc : Continuous T := hcont.sub continuous_const
    refine ⟨T 1, F 0, ?_⟩
    have hf : F = fun t => T 1 * t + F 0 := by
      funext t
      have ht := map_real_smul T hc t 1
      rw [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at ht
      change F t - F 0 = _ at ht
      exact sub_eq_iff_eq_add.mp ht
    exact (lift_coord α β f).symm.trans (congrArg (lift α β) hf)
  · rintro ⟨m, c, rfl⟩
    refine ⟨by rw [coord_uniform]; fun_prop, ?_⟩
    intro a b c' d h
    simp only [sub, Equiv.apply_eq_iff_eq] at h
    simp only [sub, uniform, lift, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
    linear_combination m * h

end GK
