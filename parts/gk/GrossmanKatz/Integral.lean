import GrossmanKatz.Differential

/-! # Integration and the Basic Theorem
Non-Newtonian Calculus §§6.4–6.7. All integrals use the oriented interval
integral in real coordinates. Reversed bounds are allowed, and equal bounds
give the generated zero. Statements about genuine averages require distinct
endpoints. The discrete theorem uses n subintervals, hence n + 1 nodes.
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace GK
variable {A B : Type*} {α : Scale A} {β : Scale B}
  {f g : A → B} {a b c : A}

def IntegrableOnScale (α : Scale A) (β : Scale B) (f : A → B) (a b : A) : Prop :=
  IntervalIntegrable (coord α β f) volume (α.symm a) (α.symm b)

theorem ContOn.integrable (h : ContOn α β f a b) : IntegrableOnScale α β f a b :=
  ContinuousOn.intervalIntegrable h

/-- The interval extent, expressed in the output arithmetic. -/
def extent (α : Scale A) (β : Scale B) (a b : A) : B := β (α.symm b - α.symm a)

theorem extent_eq (α : Scale A) (β : Scale B) (a b : A) :
    extent α β a b = convert α β (sub α b a) := by simp [extent, convert, sub]

theorem gradient_eq (α : Scale A) (β : Scale B) (f : A → B) (a b : A) :
    gradient α β f a b = div β (sub β (f b) (f a)) (extent α β a b) := by
  simp [div, sub, extent, gradient]

@[simp] theorem integral_same (α : Scale A) (β : Scale B) (f : A → B) (a : A) :
    integral α β f a a = β 0 := by simp [integral]

theorem integral_symm (α : Scale A) (β : Scale B) (f : A → B) (a b : A) :
    integral α β f b a = sub β (β 0) (integral α β f a b) := by
  simp only [integral, sub, Equiv.symm_apply_apply, zero_sub]
  rw [intervalIntegral.integral_symm]

theorem average_symm (α : Scale A) (β : Scale B) (f : A → B) (a b : A) :
    average α β f a b = average α β f b a := by
  unfold average
  rw [intervalIntegral.integral_symm, ← neg_sub (α.symm a), neg_div_neg_eq]

theorem integral_eq_extent_mul_average (α : Scale A) (β : Scale B) (f : A → B) (a b : A) :
    integral α β f a b = mul β (extent α β a b) (average α β f a b) := by
  by_cases he : a = b
  · subst b; simp [extent, mul]
  have hn := sub_ne_zero.mpr (α.symm.injective.ne (Ne.symm he))
  simp [integral, mul, extent, average, mul_div_cancel₀ _ hn]

theorem integral_const (α : Scale A) (β : Scale B) (k : B) (a b : A) :
    integral α β (fun _ => k) a b = mul β (extent α β a b) k := by
  simp [integral, coord, intervalIntegral.integral_const, smul_eq_mul, mul, extent]

theorem average_const (α : Scale A) (β : Scale B) (k : B) (hne : a ≠ b) :
    average α β (fun _ => k) a b = k := by
  have hn := sub_ne_zero.mpr (α.symm.injective.ne hne.symm)
  simp [average, coord, intervalIntegral.integral_const, smul_eq_mul, mul_div_cancel_left₀ _ hn]

theorem integral_add (hf : IntegrableOnScale α β f a b) (hg : IntegrableOnScale α β g a b) :
    integral α β (fun x => add β (f x) (g x)) a b =
      add β (integral α β f a b) (integral α β g a b) := by
  simpa [integral, add, coord] using congrArg β (intervalIntegral.integral_add hf hg)

theorem average_add (hf : IntegrableOnScale α β f a b) (hg : IntegrableOnScale α β g a b) :
    average α β (fun x => add β (f x) (g x)) a b =
      add β (average α β f a b) (average α β g a b) := by
  have h := intervalIntegral.integral_add hf hg
  simpa [average, add, coord, add_div] using
    congrArg (fun y => β (y / (α.symm b - α.symm a))) h

theorem integral_const_mul (α : Scale A) (β : Scale B) (k : B) (f : A → B) (a b : A) :
    integral α β (fun x => mul β k (f x)) a b = mul β k (integral α β f a b) := by
  simp [integral, coord, mul, intervalIntegral.integral_const_mul]

theorem average_const_mul (α : Scale A) (β : Scale B) (k : B) (f : A → B) (a b : A) :
    average α β (fun x => mul β k (f x)) a b = mul β k (average α β f a b) := by
  simp [average, coord, mul, intervalIntegral.integral_const_mul, mul_div_assoc]

theorem integral_adjacent (h₁ : IntegrableOnScale α β f a b) (h₂ : IntegrableOnScale α β f b c) :
    add β (integral α β f a b) (integral α β f b c) = integral α β f a c := by
  simp only [add, integral, Equiv.symm_apply_apply]
  exact congrArg β (intervalIntegral.integral_add_adjacent_intervals h₁ h₂)

theorem integral_mono (hab : lt α a b) (hf : IntegrableOnScale α β f a b)
    (hg : IntegrableOnScale α β g a b)
    (h : ∀ t ∈ Icc (α.symm a) (α.symm b), β.symm (f (α t)) ≤ β.symm (g (α t))) :
    β.symm (integral α β f a b) ≤ β.symm (integral α β g a b) := by
  simp only [integral, Equiv.symm_apply_apply]
  exact intervalIntegral.integral_mono_on (le_of_lt hab) hf hg h

theorem average_mono (hab : lt α a b) (hf : IntegrableOnScale α β f a b)
    (hg : IntegrableOnScale α β g a b)
    (h : ∀ t ∈ Icc (α.symm a) (α.symm b), β.symm (f (α t)) ≤ β.symm (g (α t))) :
    β.symm (average α β f a b) ≤ β.symm (average α β g a b) := by
  simp only [average, Equiv.symm_apply_apply]
  exact div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on (le_of_lt hab) hf hg h)
    (sub_nonneg.mpr (le_of_lt hab))

theorem coord_integral (α : Scale A) (β : Scale B) (f : A → B) (a : A) :
    coord α β (integral α β f a) = fun x => ∫ t in α.symm a..x, coord α β f t := by
  funext x; simp [coord, integral]

/-- FTC I with local hypotheses, including both interval endpoints as possible targets
when the integrand is continuous in a neighborhood of the target. -/
theorem firstFTC_local (hi : IntegrableOnScale α β f a b)
    (hm : StronglyMeasurableAtFilter (coord α β f) (𝓝 (α.symm b)) volume)
    (hc : ContAt α β f b) : HasD α β (integral α β f a) (f b) b := by
  rw [HasD, coord_integral]
  simpa only [coord_symm] using intervalIntegral.integral_hasDerivAt_right hi hm hc

theorem firstFTC (h : Continuous (coord α β f)) (a b : A) :
    HasD α β (integral α β f a) (f b) b :=
  firstFTC_local (h.intervalIntegrable _ _) (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem firstFTC_interior (h : ContOn α β f a b) (hac : lt α a c) (hcb : lt α c b) :
    HasD α β (integral α β f a) (f c) c := by
  unfold lt at hac hcb
  rw [ContOn, uIcc_of_le (hac.trans hcb).le] at h
  apply firstFTC_local
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hac.le]
    exact h.mono (Icc_subset_Icc_right hcb.le)
  · exact (h.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ ⟨hac, hcb⟩
  · exact h.continuousAt (Icc_mem_nhds hac hcb)

/-- Interval-wide derivative data in the original realm. -/
def HasDOn (α : Scale A) (β : Scale B) (f g : A → B) (a b : A) : Prop :=
  ∀ t ∈ uIcc (α.symm a) (α.symm b), HasD α β f (g (α t)) (α t)

theorem secondFTC (h : HasDOn α β f g a b) (hi : IntegrableOnScale α β g a b) :
    integral α β g a b = sub β (f b) (f a) := by
  have h' : ∀ t ∈ uIcc (α.symm a) (α.symm b), HasDerivAt (coord α β f) (coord α β g t) t := by
    intro t ht
    simpa only [HasD, Equiv.symm_apply_apply] using h t ht
  simpa only [integral, sub, coord_symm] using
    congrArg β (intervalIntegral.integral_eq_sub_of_hasDerivAt h' hi)

/-- The Basic Theorem. The natural average of the derivative is the gradient. -/
theorem basic (h : HasDOn α β f g a b) (hi : IntegrableOnScale α β g a b) :
    average α β g a b = gradient α β f a b := by
  have eq := β.injective (show β _ = β _ from secondFTC h hi)
  unfold average gradient
  rw [eq]

theorem basic_D (h : ∀ t ∈ uIcc (α.symm a) (α.symm b), DiffAt α β f (α t))
    (hc : ContOn α β (D α β f) a b) :
    average α β (D α β f) a b = gradient α β f a b :=
  basic (fun t ht => (h t ht).hasD) hc.integrable

/-- The Basic Problem, with the initial value given at a. -/
theorem reconstruct (h : HasDOn α β f g a b) (hi : IntegrableOnScale α β g a b) :
    f b = add β (f a) (integral α β g a b) := by
  rw [secondFTC h hi]
  simp [add, sub]

theorem const_derivative_iff (α : Scale A) (β : Scale B) (f : A → B) (m : ℝ) :
    (∀ a, HasD α β f (β m) a) ↔ ∃ c : ℝ, f = uniform α β m c := by
  constructor
  · intro h
    refine ⟨β.symm (f (α 0)), ?_⟩
    funext x
    have hi : ContOn α β (fun _ => β m) (α 0) x := continuousOn_const
    have he := reconstruct (f := f) (fun t _ => h (α t)) hi.integrable
    rw [integral_const] at he
    simpa [uniform, lift, mul, extent, add, mul_comm, add_comm] using he
  · rintro ⟨c, rfl⟩ x
    exact uniform_hasD _ _ _ _ _

theorem average_uniform (α : Scale A) (β : Scale B) (m c : ℝ) (hne : a ≠ b) :
    average α β (uniform α β m c) a b = uniform α β m c (α ((α.symm a + α.symm b) / 2)) := by
  have hn := sub_ne_zero.mpr (α.symm.injective.ne hne.symm)
  have h1 : IntervalIntegrable (fun t => m * t) volume (α.symm a) (α.symm b) :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun _ : ℝ => c) volume (α.symm a) (α.symm b) :=
    continuous_const.intervalIntegrable _ _
  rw [average, coord_uniform, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp only [uniform, lift, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, smul_eq_mul]
  apply (div_eq_iff hn).mpr
  ring

/-- Discrete Basic Theorem on n equal steps of signed coordinate length k. -/
theorem discrete_basic (α : Scale A) (β : Scale B) (f : A → B) (p : ℕ → A)
    (n : ℕ) {k : ℝ} (hp : ∀ i < n, α.symm (p (i+1)) - α.symm (p i) = k) :
    β ((∑ i ∈ Finset.range n, β.symm (gradient α β f (p i) (p (i+1)))) / n) =
      gradient α β f (p 0) (p n) := by
  have ht : α.symm (p n) - α.symm (p 0) = (n : ℝ) * k := by
    rw [← Finset.sum_range_sub (fun i => α.symm (p i))]
    rw [Finset.sum_congr rfl (fun i hi => hp i (Finset.mem_range.mp hi))]
    simp
  simp only [gradient, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
  rw [ht]
  have he : (∑ i ∈ Finset.range n, (β.symm (f (p (i+1))) - β.symm (f (p i))) /
      (α.symm (p (i+1)) - α.symm (p i))) =
      ∑ i ∈ Finset.range n, (β.symm (f (p (i+1))) - β.symm (f (p i))) / k :=
    Finset.sum_congr rfl (fun i hi => by rw [hp i (Finset.mem_range.mp hi)])
  rw [he, ← Finset.sum_div, Finset.sum_range_sub (fun i => β.symm (f (p i))), div_div, mul_comm k]
end GK
