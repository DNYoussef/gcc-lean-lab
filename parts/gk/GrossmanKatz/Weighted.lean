import GrossmanKatz.Base

/-!
# Weighted differential and integral calculus

Jane Grossman, Michael Grossman and Robert Katz, *The First Systems of
Weighted Differential and Integral Calculus*, §§2.1–3.13.

A density `u` is positive and continuous on the real line. The weighted
derivative measures change per unit of integrated density. Its limit
characterization is `GK.Weight.hasD_iff_tendsto_gradient`. For generated
arithmetics `u` always denotes the **decoded** weight (see
`GK.Weighted.density`). Only the reparametrization theorems require the
primitive to be onto. All integrals are oriented.
-/

noncomputable section
open MeasureTheory Set Filter Topology
namespace GK
namespace Weight

variable (u : Weight) {a b c x d : ℝ} {f g : ℝ → ℝ}

/-- The new independent coordinate, anchored at zero. -/
def primitive (x : ℝ) : ℝ := u.mass 0 x

/-- Average rate of change per unit of mass. Use distinct endpoints. -/
def gradient (f : ℝ → ℝ) (a b : ℝ) : ℝ := (f b - f a) / u.mass a b

/-- Pointwise existence and specified value of the weighted derivative. -/
def HasD (f : ℝ → ℝ) (d a : ℝ) : Prop := HasDerivAt f (u a * d) a

/-- Total version, intended for use at differentiability points. -/
def D (f : ℝ → ℝ) (a : ℝ) : ℝ := deriv f a / u a

/-- Affine functions of the cumulative mass (§2.3). -/
def uniform (m k : ℝ) (x : ℝ) : ℝ := m * u.primitive x + k

@[simp] theorem mass_self (a : ℝ) : u.mass a a = 0 := intervalIntegral.integral_same

theorem mass_add (a b c : ℝ) : u.mass a b + u.mass b c = u.mass a c :=
  intervalIntegral.integral_add_adjacent_intervals
    (u.cont.intervalIntegrable a b) (u.cont.intervalIntegrable b c)

theorem mass_eq (a b : ℝ) : u.mass a b = u.primitive b - u.primitive a :=
  eq_sub_of_add_eq' (u.mass_add 0 a b)

theorem mass_pos (hab : a < b) : 0 < u.mass a b :=
  intervalIntegral.integral_pos hab u.cont.continuousOn (fun t _ => (u.pos t).le)
    ⟨a, left_mem_Icc.mpr hab.le, u.pos a⟩

theorem strictMono_primitive : StrictMono u.primitive := by
  intro a b hab
  exact sub_pos.mp ((u.mass_eq a b) ▸ u.mass_pos hab)

theorem mass_ne (hab : a ≠ b) : u.mass a b ≠ 0 := by
  rw [mass_eq]
  exact sub_ne_zero.mpr (u.strictMono_primitive.injective.ne hab.symm)

theorem hasDerivAt_primitive (x : ℝ) : HasDerivAt u.primitive (u x) x :=
  intervalIntegral.integral_hasDerivAt_right (u.cont.intervalIntegrable 0 x)
    (u.cont.stronglyMeasurableAtFilter _ _) u.cont.continuousAt

theorem continuous_primitive : Continuous u.primitive :=
  continuous_iff_continuousAt.mpr fun x => (u.hasDerivAt_primitive x).continuousAt

theorem hasD_of_hasDerivAt (h : HasDerivAt f d a) : u.HasD f (d / u a) a := by
  unfold HasD
  rwa [mul_div_cancel₀ _ (u.pos a).ne']

theorem hasD_D (h : DifferentiableAt ℝ f a) : u.HasD f (u.D f a) a :=
  u.hasD_of_hasDerivAt h.hasDerivAt

theorem HasD.value {u : Weight} (h : u.HasD f d a) : u.D f a = d := by
  unfold HasD at h
  rw [D, h.deriv, mul_div_cancel_left₀ _ (u.pos a).ne']

theorem exists_hasD_iff : (∃ d, u.HasD f d a) ↔ DifferentiableAt ℝ f a := by
  constructor
  · rintro ⟨d, h⟩
    exact HasDerivAt.differentiableAt h
  · intro h
    exact ⟨_, u.hasD_D h⟩

/-- Section 2.6. The definition by a limit of relative increments agrees
in both directions with differentiation followed by division by the weight. -/
theorem hasD_iff_tendsto_gradient :
    u.HasD f d a ↔ Tendsto (u.gradient f a) (𝓝[≠] a) (𝓝 d) := by
  have hw := hasDerivAt_iff_tendsto_slope.mp (u.hasDerivAt_primitive a)
  rw [HasD, hasDerivAt_iff_tendsto_slope]
  constructor
  · intro hf
    have ht := hf.div hw (u.pos a).ne'
    rw [mul_div_cancel_left₀ _ (u.pos a).ne'] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ a := mem_compl_singleton_iff.mp hy
    rw [Pi.div_apply, slope_def_field, slope_def_field, gradient, mass_eq]
    exact div_div_div_cancel_right₀ (sub_ne_zero.mpr hy') _ _
  · intro h
    apply (hw.mul h).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ a := mem_compl_singleton_iff.mp hy
    rw [slope_def_field, slope_def_field, gradient, ← mass_eq]
    have hne := u.mass_ne hy'.symm
    rw [div_mul_div_comm, mul_comm (y - a), mul_div_mul_left _ _ hne]

theorem hasD_uniform (m k x : ℝ) : u.HasD (u.uniform m k) m x := by
  unfold HasD
  rw [mul_comm]
  exact ((u.hasDerivAt_primitive x).const_mul m).add_const k

theorem gradient_uniform (m k : ℝ) (hab : a ≠ b) :
    u.gradient (u.uniform m k) a b = m := by
  rw [gradient, div_eq_iff (u.mass_ne hab), mass_eq, uniform, uniform]
  ring

theorem hasD_exp_primitive (x : ℝ) :
    u.HasD (fun t => Real.exp (u.primitive t)) (Real.exp (u.primitive x)) x := by
  rw [HasD, mul_comm]
  exact (u.hasDerivAt_primitive x).exp

theorem D_weight_eq_log_deriv (h : DifferentiableAt ℝ u.w a) :
    u.D u.w a = deriv (fun x => Real.log (u x)) a :=
  (h.hasDerivAt.log (u.pos a).ne').deriv.symm

/-- Generalized mean value theorem, with differentiability needed only inside. -/
theorem meanValue (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, u.HasD f (g t) t) :
    ∃ c ∈ Ioo a b, g c = u.gradient f a b := by
  obtain ⟨c, hc, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f
    (fun t => u t * g t) hab hf hd u.primitive u.w u.continuous_primitive.continuousOn
    (fun t _ => u.hasDerivAt_primitive t)
  rw [← mass_eq] at he
  refine ⟨c, hc, ?_⟩
  rw [gradient, eq_div_iff (u.mass_pos hab).ne']
  apply mul_right_cancel₀ (u.pos c).ne'
  rw [← he]
  ring

theorem integral_eq_mass_mul_average (f : ℝ → ℝ) (a b : ℝ) :
    u.integral f a b = u.mass a b * u.average f a b := by
  by_cases hab : a = b
  · subst b
    simp [integral]
  · exact (mul_div_cancel₀ _ (u.mass_ne hab)).symm

/-- First Fundamental Theorem, local form on the open interval. -/
theorem firstFTC_interior (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    u.HasD (u.integral f a) (f x) x := by
  have hc : ContinuousOn (fun t => u t * f t) (Icc a b) := u.cont.continuousOn.mul hf
  have hs : uIcc a x ⊆ Icc a b := by
    rw [uIcc_of_le hx.1.le]
    exact Icc_subset_Icc_right hx.2.le
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.mono hs).intervalIntegrable
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hc.continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- First Fundamental Theorem for a globally continuous integrand, any basepoint. -/
theorem firstFTC (hf : Continuous f) (a x : ℝ) :
    u.HasD (u.integral f a) (f x) x := by
  have h := u.cont.mul hf
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable a x)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

/-- Second Fundamental Theorem. Here `g` supplies the weighted derivative
and its continuity only on the segment between the two endpoints. -/
theorem secondFTC (hd : ∀ t ∈ uIcc a b, u.HasD f (g t) t)
    (hg : ContinuousOn g (uIcc a b)) : u.integral g a b = f b - f a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hd (u.cont.continuousOn.mul hg).intervalIntegrable

theorem basic (hd : ∀ t ∈ uIcc a b, u.HasD f (g t) t)
    (hg : ContinuousOn g (uIcc a b)) : u.average g a b = u.gradient f a b := by
  rw [average, u.secondFTC hd hg, gradient]

theorem reconstruct (hd : ∀ t ∈ uIcc a b, u.HasD f (g t) t)
    (hg : ContinuousOn g (uIcc a b)) : f b = f a + u.mass a b * u.average g a b := by
  rw [← integral_eq_mass_mul_average, u.secondFTC hd hg, add_sub_cancel]

theorem hasD_const_iff (m : ℝ) :
    (∀ t, u.HasD f m t) ↔ ∃ k, f = u.uniform m k := by
  constructor
  · intro h
    refine ⟨f 0, ?_⟩
    funext x
    have he := u.secondFTC (f := f) (g := fun _ => m) (a := 0) (b := x)
      (fun t _ => h t) continuousOn_const
    rw [integral, intervalIntegral.integral_mul_const] at he
    rw [uniform, mul_comm, ← sub_eq_iff_eq_add]
    exact he.symm
  · rintro ⟨k, rfl⟩
    exact u.hasD_uniform m k

/-- Second mean value theorem of the book, with a point strictly between
the endpoints, even when the integrand is constant. -/
theorem average_meanValue (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    ∃ c ∈ Ioo a b, f c = u.average f a b := by
  have hc : ContinuousOn (u.integral f a) (Icc a b) := by
    have hit := (u.cont.continuousOn.mul hf).integrableOn_Icc (μ := volume)
    rw [← uIcc_of_le hab.le] at hit ⊢
    exact intervalIntegral.continuousOn_primitive_interval hit
  obtain ⟨c, hc', he⟩ := u.meanValue (g := f) hab hc (fun _ ht => u.firstFTC_interior hf ht)
  refine ⟨c, hc', ?_⟩
  simpa [gradient, average, integral] using he

/-! ### Positive rescaling, additivity, order and finite partitions -/

def rescale (k : ℝ) (hk : 0 < k) : Weight where
  w t := k * u t
  cont := continuous_const.mul u.cont
  pos t := mul_pos hk (u.pos t)

theorem mass_rescale (k : ℝ) (hk : 0 < k) (a b : ℝ) :
    (u.rescale k hk).mass a b = k * u.mass a b :=
  intervalIntegral.integral_const_mul k u.w

theorem integral_rescale (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (a b : ℝ) :
    (u.rescale k hk).integral f a b = k * u.integral f a b := by
  simp only [integral, rescale, mul_assoc]
  exact intervalIntegral.integral_const_mul k (fun t => u t * f t)

theorem average_rescale (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (a b : ℝ) :
    (u.rescale k hk).average f a b = u.average f a b := by
  rw [average, integral_rescale, mass_rescale, mul_div_mul_left _ _ hk.ne', average]

theorem integral_add (hf : ContinuousOn f (uIcc a b)) (hg : ContinuousOn g (uIcc a b)) :
    u.integral (fun x => f x + g x) a b = u.integral f a b + u.integral g a b := by
  simp only [integral, mul_add]
  exact intervalIntegral.integral_add (u.cont.continuousOn.mul hf).intervalIntegrable
    (u.cont.continuousOn.mul hg).intervalIntegrable

theorem integral_const_mul (k : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    u.integral (fun t => k * f t) a b = k * u.integral f a b := by
  rw [integral, integral, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun t _ => mul_left_comm _ _ _)

theorem average_const (k : ℝ) (hab : a ≠ b) :
    u.average (fun _ => k) a b = k := by
  rw [average, integral, intervalIntegral.integral_mul_const]
  exact mul_div_cancel_left₀ _ (u.mass_ne hab)

theorem average_add (hf : ContinuousOn f (uIcc a b)) (hg : ContinuousOn g (uIcc a b)) :
    u.average (fun t => f t + g t) a b = u.average f a b + u.average g a b := by
  rw [average, u.integral_add hf hg, add_div, average, average]

theorem average_const_mul (k : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    u.average (fun t => k * f t) a b = k * u.average f a b := by
  rw [average, integral_const_mul, mul_div_assoc, average]

theorem integral_mono (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hle : ∀ t ∈ Icc a b, f t ≤ g t) :
    u.integral f a b ≤ u.integral g a b := by
  rw [← uIcc_of_le hab] at hf hg
  exact intervalIntegral.integral_mono_on hab (u.cont.continuousOn.mul hf).intervalIntegrable
    (u.cont.continuousOn.mul hg).intervalIntegrable
    (fun t ht => mul_le_mul_of_nonneg_left (hle t ht) (u.pos t).le)

theorem average_mono (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hle : ∀ t ∈ Icc a b, f t ≤ g t) :
    u.average f a b ≤ u.average g a b :=
  div_le_div_of_nonneg_right (u.integral_mono hab.le hf hg hle) (u.mass_pos hab).le

theorem integral_adjacent (hab : ContinuousOn f (uIcc a b)) (hbc : ContinuousOn f (uIcc b c)) :
    u.integral f a b + u.integral f b c = u.integral f a c :=
  intervalIntegral.integral_add_adjacent_intervals
    (u.cont.continuousOn.mul hab).intervalIntegrable (u.cont.continuousOn.mul hbc).intervalIntegrable

theorem average_adjacent (hab : ContinuousOn f (uIcc a b)) (hbc : ContinuousOn f (uIcc b c)) :
    u.mass a b * u.average f a b + u.mass b c * u.average f b c =
      u.mass a c * u.average f a c := by
  simp only [← integral_eq_mass_mul_average]
  exact u.integral_adjacent hab hbc

theorem sum_mass (p : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, u.mass (p i) (p (i + 1))) = u.mass (p 0) (p n) := by
  simp only [mass_eq]
  exact Finset.sum_range_sub (fun i => u.primitive (p i)) n

/-- Discrete Basic Theorem (§2.7). The partition may have unequal widths. -/
theorem discrete_basic (f : ℝ → ℝ) (p : ℕ → ℝ) (n : ℕ)
    (hp : ∀ i < n, p i < p (i + 1)) :
    (∑ i ∈ Finset.range n, u.mass (p i) (p (i + 1)) * u.gradient f (p i) (p (i + 1))) /
      (∑ i ∈ Finset.range n, u.mass (p i) (p (i + 1))) = u.gradient f (p 0) (p n) := by
  rw [sum_mass, gradient]
  congr 1
  refine Eq.trans ?_ (Finset.sum_range_sub (fun i => f (p i)) n)
  apply Finset.sum_congr rfl
  intro i hi
  exact mul_div_cancel₀ _ (u.mass_pos (hp i (Finset.mem_range.mp hi))).ne'

theorem discrete_basic_equal_mass (f : ℝ → ℝ) (p : ℕ → ℝ) (n : ℕ) {k : ℝ}
    (hk : 0 < k) (hp : ∀ i < n, p i < p (i + 1))
    (hm : ∀ i < n, u.mass (p i) (p (i + 1)) = k) :
    (∑ i ∈ Finset.range n, u.gradient f (p i) (p (i + 1))) / n =
      u.gradient f (p 0) (p n) := by
  rw [← u.discrete_basic f p n hp]
  have hs : (∑ i ∈ Finset.range n, u.mass (p i) (p (i + 1))) = k * n := by
    rw [Finset.sum_congr rfl (g := fun _ => k) (fun i hi => hm i (Finset.mem_range.mp hi))]
    simp [mul_comm]
  rw [hs, ← mul_div_mul_left _ _ hk.ne', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i hi =>
    congrArg (fun v => v * u.gradient f (p i) (p (i + 1))) (hm i (Finset.mem_range.mp hi)).symm

end Weight

/-! ### Weighted operators on generated scales

The four operators take a classical weight in coordinates. A weight supplied
as a function in the original realms is accepted by `ofDensity`. -/
namespace Weighted

variable {A B : Type*} (α : Scale A) (β : Scale B) (u : Weight)
  {a b x : A} {f g : A → B}

/-- A positive coordinate density gives a β-positive weight on A. -/
def density : A → B := lift α β u.w

/-- Read a weight in the original realms. Positivity is in β-order. -/
def ofDensity (w : A → B) (hc : Continuous (coord α β w))
    (hp : ∀ t, lt β (β 0) (w t)) : Weight where
  w := coord α β w
  cont := hc
  pos t := by simpa [lt, coord] using hp (α t)

theorem density_ofDensity (w : A → B) (hc : Continuous (coord α β w))
    (hp : ∀ t, lt β (β 0) (w t)) :
    density α β (ofDensity α β w hc hp) = w := lift_coord α β w

theorem density_positive (t : A) : lt β (β 0) (density α β u t) := by
  simpa [lt, density, lift] using u.pos (α.symm t)

def mass (a b : A) : B := β (u.mass (α.symm a) (α.symm b))

def gradient (f : A → B) (a b : A) : B :=
  β (u.gradient (coord α β f) (α.symm a) (α.symm b))

def HasD (f : A → B) (d : B) (x : A) : Prop :=
  u.HasD (coord α β f) (β.symm d) (α.symm x)

def D (f : A → B) : A → B := lift α β (u.D (coord α β f))

def integral (f : A → B) (a b : A) : B :=
  β (u.integral (coord α β f) (α.symm a) (α.symm b))

def average (f : A → B) (a b : A) : B :=
  β (u.average (coord α β f) (α.symm a) (α.symm b))

def uniform (m k : ℝ) : A → B := lift α β (u.uniform m k)

theorem mass_pos (hab : lt α a b) : lt β (β 0) (mass α β u a b) := by
  simpa [lt, mass] using u.mass_pos (a := α.symm a) (b := α.symm b) hab

theorem gradient_eq (f : A → B) (a b : A) :
    gradient α β u f a b = div β (sub β (f b) (f a)) (mass α β u a b) := by
  simp [gradient, Weight.gradient, div, sub, mass]

theorem hasD_iff (d : B) :
    HasD α β u f d x ↔ GK.HasD α β f (mul β (density α β u x) d) x := by
  simp [HasD, Weight.HasD, GK.HasD, density, lift, mul]

theorem D_eq (f : A → B) (x : A) :
    D α β u f x = div β (GK.D α β f x) (density α β u x) := by
  simp [D, Weight.D, GK.D, density, lift, div]

theorem HasD.value {α : Scale A} {β : Scale B} {u : Weight} {d : B}
    (h : HasD α β u f d x) : D α β u f x = d := by
  unfold HasD at h
  rw [D, lift, h.value, Equiv.apply_symm_apply]

theorem hasD_uniform (m k : ℝ) (x : A) :
    HasD α β u (uniform α β u m k) (β m) x := by
  rw [HasD, uniform, coord_lift, Equiv.symm_apply_apply]
  exact u.hasD_uniform m k _

theorem integral_eq (f : A → B) (a b : A) :
    integral α β u f a b = GK.integral α β (fun t => mul β (density α β u t) (f t)) a b := by
  simp [integral, Weight.integral, GK.integral, density, lift, coord, mul]

theorem average_eq (f : A → B) (a b : A) :
    average α β u f a b = div β (integral α β u f a b) (mass α β u a b) := by
  simp [average, Weight.average, integral, mass, div]

theorem integral_eq_mass_mul_average (f : A → B) (a b : A) :
    integral α β u f a b = mul β (mass α β u a b) (average α β u f a b) := by
  simp only [integral, mass, average, mul, Equiv.symm_apply_apply,
    Weight.integral_eq_mass_mul_average]

theorem firstFTC (hf : Continuous (coord α β f)) (a x : A) :
    HasD α β u (integral α β u f a) (f x) x := by
  have he : integral α β u f a =
      lift α β (u.integral (coord α β f) (α.symm a)) := rfl
  rw [HasD, he, coord_lift, ← coord_symm α β f x]
  exact u.firstFTC hf _ _

theorem secondFTC (hd : ∀ t ∈ uIcc (α.symm a) (α.symm b), HasD α β u f (g (α t)) (α t))
    (hg : ContinuousOn (coord α β g) (uIcc (α.symm a) (α.symm b))) :
    integral α β u g a b = sub β (f b) (f a) := by
  have hh : ∀ t ∈ uIcc (α.symm a) (α.symm b),
      u.HasD (coord α β f) (coord α β g t) t := by
    intro t ht
    simpa only [HasD, Equiv.symm_apply_apply] using hd t ht
  rw [integral, u.secondFTC hh hg, coord_symm, coord_symm, sub]

theorem basic (hd : ∀ t ∈ uIcc (α.symm a) (α.symm b), HasD α β u f (g (α t)) (α t))
    (hg : ContinuousOn (coord α β g) (uIcc (α.symm a) (α.symm b))) :
    average α β u g a b = gradient α β u f a b := by
  rw [average_eq, secondFTC α β u hd hg, gradient_eq]

theorem average_meanValue (hab : lt α a b)
    (hf : ContinuousOn (coord α β f) (Icc (α.symm a) (α.symm b))) :
    ∃ c, lt α a c ∧ lt α c b ∧ f c = average α β u f a b := by
  obtain ⟨t, ht, he⟩ := u.average_meanValue hab hf
  refine ⟨α t, ?_, ?_, ?_⟩
  · simpa [lt] using ht.1
  · simpa [lt] using ht.2
  · simpa [coord, average] using congrArg β he

/-- A coordinate density equal to one gives the ordinary star calculus. -/
@[simp] theorem gradient_unit (f : A → B) (a b : A) :
    gradient α β Weight.unit f a b = GK.gradient α β f a b := by
  simp [gradient, Weight.gradient, Weight.mass, Weight.unit, GK.gradient]

@[simp] theorem D_unit (f : A → B) : D α β Weight.unit f = GK.D α β f := by
  funext t
  simp [D, lift, Weight.D, Weight.unit, GK.D]

@[simp] theorem integral_unit (f : A → B) (a b : A) :
    integral α β Weight.unit f a b = GK.integral α β f a b := by
  simp [integral, Weight.integral, Weight.unit, GK.integral]

@[simp] theorem average_unit (f : A → B) (a b : A) :
    average α β Weight.unit f a b = GK.average α β f a b := by
  simp [average, Weight.average, Weight.integral, Weight.unit, Weight.mass, GK.average]

end Weighted

/-! ### Absorbing a weight into the input scale (§§2.11 and 3.12)

The cumulative mass need not map onto ℝ. In this section `hu` is the
precise extra assumption used in the book to exhibit a *global* generator.
The integral and average equalities only need continuity on the segment.
-/

namespace Weight
variable (u : Weight) (hu : Function.Surjective u.primitive)

/-- The cumulative mass, promoted to an order isomorphism. -/
def primitiveIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective u.primitive u.strictMono_primitive hu

@[simp] theorem primitiveIso_apply (x : ℝ) : u.primitiveIso hu x = u.primitive x := rfl

@[simp] theorem primitive_inverse (x : ℝ) :
    u.primitive ((u.primitiveIso hu).symm x) = x := (u.primitiveIso hu).apply_symm_apply x

@[simp] theorem inverse_primitive (x : ℝ) :
    (u.primitiveIso hu).symm (u.primitive x) = x := (u.primitiveIso hu).symm_apply_apply x

theorem hasDerivAt_inverse (x : ℝ) :
    HasDerivAt (u.primitiveIso hu).symm (u x)⁻¹ (u.primitive x) := by
  have h := HasDerivAt.of_local_left_inverse
    ((u.primitiveIso hu).symm.continuous.continuousAt (x := u.primitive x))
    (u.hasDerivAt_primitive _) (u.pos _).ne' (Eventually.of_forall (u.primitive_inverse hu))
  simpa using h

theorem hasD_iff_reparam {f : ℝ → ℝ} {d x : ℝ} :
    u.HasD f d x ↔ HasDerivAt (f ∘ (u.primitiveIso hu).symm) d (u.primitive x) := by
  unfold HasD
  constructor
  · intro h
    have h' := h.comp_of_eq (u.primitive x) (u.hasDerivAt_inverse hu x)
      (u.inverse_primitive hu x).symm
    rw [mul_comm (u x) d, ← div_eq_mul_inv, mul_div_cancel_right₀ _ (u.pos x).ne'] at h'
    exact h'
  · intro h
    have h' := h.comp x (u.hasDerivAt_primitive x)
    have he : (f ∘ (u.primitiveIso hu).symm) ∘ u.primitive = f := by
      funext t
      simp
    rw [he, mul_comm] at h'
    exact h'

theorem integral_reparam {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (uIcc a b)) :
    u.integral f a b =
      ∫ t in u.primitive a..u.primitive b, (f ∘ (u.primitiveIso hu).symm) t := by
  have hc : ContinuousOn (f ∘ (u.primitiveIso hu).symm) (u.primitive '' uIcc a b) := by
    apply hf.comp (u.primitiveIso hu).symm.continuous.continuousOn
    rintro y ⟨x, hx, rfl⟩
    simpa using hx
  rw [← intervalIntegral.integral_comp_mul_deriv' (f' := u.w)
    (fun t _ => u.hasDerivAt_primitive t) u.cont.continuousOn hc]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Function.comp_apply, inverse_primitive]
  exact mul_comm _ _

end Weight

namespace Weighted

variable {A B : Type*} (α : Scale A) (β : Scale B) (u : Weight)
  (hu : Function.Surjective u.primitive) {a b x : A} {f : A → B}

/-- Apply the inverse cumulative mass before the old input generator. -/
def reparam : Scale A := (u.primitiveIso hu).symm.toEquiv.trans α

@[simp] theorem reparam_symm (x : A) :
    (reparam α u hu).symm x = u.primitive (α.symm x) := rfl

theorem coord_reparam (f : A → B) :
    coord (reparam α u hu) β f = coord α β f ∘ (u.primitiveIso hu).symm := rfl

theorem gradient_reparam (f : A → B) (a b : A) :
    gradient α β u f a b = GK.gradient (reparam α u hu) β f a b := by
  simp [gradient, Weight.gradient, Weight.mass_eq, GK.gradient]

theorem hasD_iff_reparam (d : B) :
    HasD α β u f d x ↔ GK.HasD (reparam α u hu) β f d x := by
  rw [HasD, GK.HasD, coord_reparam, reparam_symm, u.hasD_iff_reparam hu]

theorem D_reparam (hf : DifferentiableAt ℝ (coord α β f) (α.symm x)) :
    D α β u f x = GK.D (reparam α u hu) β f x := by
  have hd := (u.hasD_iff_reparam hu).mp (u.hasD_D hf)
  rw [GK.D, coord_reparam, reparam_symm, hd.deriv]
  rfl

theorem integral_reparam (hf : ContinuousOn (coord α β f) (uIcc (α.symm a) (α.symm b))) :
    integral α β u f a b = GK.integral (reparam α u hu) β f a b := by
  rw [integral, GK.integral, coord_reparam, reparam_symm, reparam_symm,
    u.integral_reparam hu hf]

theorem average_reparam (hf : ContinuousOn (coord α β f) (uIcc (α.symm a) (α.symm b))) :
    average α β u f a b = GK.average (reparam α u hu) β f a b := by
  rw [average, Weight.average, GK.average, coord_reparam, reparam_symm, reparam_symm,
    u.integral_reparam hu hf, Weight.mass_eq]

theorem uniform_reparam (m k : ℝ) :
    uniform α β u m k = GK.uniform (reparam α u hu) β m k := rfl

end Weighted

namespace Weighted

section Generated
variable {A B : Type*} (α : Scale A) (β : Scale B) (u : Weight)
  {a b x : A} {f g : A → B}

theorem hasD_iff_tendsto_gradient (d : B) :
    HasD α β u f d x ↔
      Tendsto (fun t => β.symm (gradient α β u f x (α t)))
        (𝓝[≠] (α.symm x)) (𝓝 (β.symm d)) := by
  simp only [HasD, Weight.hasD_iff_tendsto_gradient, gradient, Equiv.symm_apply_apply]

theorem meanValue (hab : lt α a b)
    (hf : ContinuousOn (coord α β f) (Icc (α.symm a) (α.symm b)))
    (hd : ∀ t ∈ Ioo (α.symm a) (α.symm b), HasD α β u f (g (α t)) (α t)) :
    ∃ c, lt α a c ∧ lt α c b ∧ g c = gradient α β u f a b := by
  have hh : ∀ t ∈ Ioo (α.symm a) (α.symm b),
      u.HasD (coord α β f) (coord α β g t) t := by
    intro t ht
    simpa only [HasD, Equiv.symm_apply_apply] using hd t ht
  obtain ⟨t, ht, he⟩ := u.meanValue hab hf hh
  refine ⟨α t, ?_, ?_, ?_⟩
  · simpa [lt] using ht.1
  · simpa [lt] using ht.2
  · simpa [coord, gradient] using congrArg β he

theorem firstFTC_interior
    (hf : ContinuousOn (coord α β f) (Icc (α.symm a) (α.symm b)))
    (hx : α.symm x ∈ Ioo (α.symm a) (α.symm b)) :
    HasD α β u (integral α β u f a) (f x) x := by
  have he : integral α β u f a =
      lift α β (u.integral (coord α β f) (α.symm a)) := rfl
  rw [HasD, he, coord_lift, ← coord_symm α β f x]
  exact u.firstFTC_interior hf hx

theorem reconstruct
    (hd : ∀ t ∈ uIcc (α.symm a) (α.symm b), HasD α β u f (g (α t)) (α t))
    (hg : ContinuousOn (coord α β g) (uIcc (α.symm a) (α.symm b))) :
    f b = add β (f a) (mul β (mass α β u a b) (average α β u g a b)) := by
  rw [← integral_eq_mass_mul_average, secondFTC α β u hd hg]
  simp [add, sub]

theorem HasD.add {α : Scale A} {β : Scale B} {u : Weight} {d e : B}
    (hf : HasD α β u f d x) (hg : HasD α β u g e x) :
    HasD α β u (fun t => add β (f t) (g t)) (add β d e) x := by
  unfold HasD Weight.HasD coord at *
  simpa [GK.add, mul_add] using HasDerivAt.add hf hg

theorem HasD.mul_const {α : Scale A} {β : Scale B} {u : Weight} {d : B}
    (hf : HasD α β u f d x) (k : B) :
    HasD α β u (fun t => mul β (f t) k) (mul β d k) x := by
  unfold HasD Weight.HasD coord at *
  simpa [GK.mul, mul_assoc] using HasDerivAt.mul_const hf (β.symm k)

theorem integral_add
    (hf : ContinuousOn (coord α β f) (uIcc (α.symm a) (α.symm b)))
    (hg : ContinuousOn (coord α β g) (uIcc (α.symm a) (α.symm b))) :
    integral α β u (fun t => add β (f t) (g t)) a b =
      add β (integral α β u f a b) (integral α β u g a b) := by
  have he : coord α β (fun t => add β (f t) (g t)) =
      fun t => coord α β f t + coord α β g t := by
    funext t
    simp [coord, add]
  rw [integral, he, u.integral_add hf hg]
  simp [integral, add]

theorem average_add
    (hf : ContinuousOn (coord α β f) (uIcc (α.symm a) (α.symm b)))
    (hg : ContinuousOn (coord α β g) (uIcc (α.symm a) (α.symm b))) :
    average α β u (fun t => add β (f t) (g t)) a b =
      add β (average α β u f a b) (average α β u g a b) := by
  rw [average_eq, integral_add α β u hf hg, average_eq, average_eq]
  simp [div, add, add_div]

end Generated

/-! ### Weighted geometric calculus (§3.13)

The original function `w` must take values above **1** because geometric
zero is 1. In real coordinates it becomes the positive density `log ∘ w`.
-/
section Geometric
variable (w : ℝ → Pos) (hc : Continuous (fun x => (w x).val))
  (hp : ∀ x, 1 < (w x).val) (f : ℝ → Pos) (a b : ℝ)

def logWeight : Weight where
  w x := Real.log (w x).val
  cont := hc.log (fun x => (w x).property.ne')
  pos x := Real.log_pos (hp x)

theorem geometric_density : density classical geometric (logWeight w hc hp) = w := by
  funext t
  exact Subtype.ext (Real.exp_log (w t).property)

theorem geometric_mass :
    (mass classical geometric (logWeight w hc hp) a b).val =
      Real.exp (∫ t in a..b, Real.log (w t).val) := rfl

theorem geometric_average :
    (average classical geometric (logWeight w hc hp) f a b).val =
      Real.exp ((∫ t in a..b, Real.log (w t).val * Real.log (f t).val) /
        (∫ t in a..b, Real.log (w t).val)) := rfl

theorem geometric_integral :
    (integral classical geometric (logWeight w hc hp) f a b).val =
      Real.exp (∫ t in a..b, Real.log (w t).val * Real.log (f t).val) := rfl

theorem geometric_gradient :
    (gradient classical geometric (logWeight w hc hp) f a b).val =
      ((f b).val / (f a).val) ^ (∫ t in a..b, Real.log (w t).val)⁻¹ := by
  rw [Real.rpow_def_of_pos (div_pos (f b).property (f a).property),
    Real.log_div (f b).property.ne' (f a).property.ne', ← div_eq_mul_inv]
  rfl

theorem geometric_D :
    (D classical geometric (logWeight w hc hp) f a).val =
      Real.exp (deriv (fun t => Real.log (f t).val) a / Real.log (w a).val) := rfl

/-- Use a classical derivative certificate to compute the weighted geometric rate. -/
theorem geometric_hasD {d : ℝ} (hf : HasDerivAt (fun t => (f t).val) d a) :
    HasD classical geometric (logWeight w hc hp) f
      (geometric (d / (f a).val / Real.log (w a).val)) a := by
  rw [HasD, Equiv.symm_apply_apply]
  exact (logWeight w hc hp).hasD_of_hasDerivAt (hf.log (f a).property.ne')

end Geometric

/-- The worked integral on printed p. 28. -/
def quadraticWeight : Weight :=
  ⟨fun x => x^2 + 1, by fun_prop, fun x => by positivity⟩

theorem quadratic_example : quadraticWeight.integral (fun x => 4 * x) 0 1 = 3 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      quadraticWeight.HasD (fun x => x^4 + 2 * x^2 + 2) (4 * t) t := by
    intro t _
    have ht := hasDerivAt_id' t
    unfold Weight.HasD
    convert ((ht.pow 4).add ((ht.pow 2).const_mul 2)).add_const 2 using 1
    simp [quadraticWeight]
    ring
  rw [quadraticWeight.secondFTC (g := fun t => 4 * t) hd (by fun_prop)]
  norm_num

end Weighted
end GK
