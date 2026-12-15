import GrossmanKatz.Base

/-!
# Averages and means

Jane Grossman, Michael Grossman and Robert Katz, *Averages* (1983),
§§1.2–1.5, 2.2–2.4, 3.5–3.8, 4.2–4.6, 5.2 and 6.2–6.4.

Samples are indexed by a finite set of *indices*, so repeated values count
with multiplicity. `weighted` accepts real weights in decoded coordinates.
`weightedOf` accepts weights in the same arithmetic as the observations.
The intended case is positive total mass with nonnegative individual weights.
All finite-sample inequalities are in the generated order unless indicated.

The two-input star-mean averages the identity function over an interval.
When the argument and value realms differ, use a map that acts as the
identity on the interval, e.g. `Subtype.val` or `positivePart` below.
-/

noncomputable section
open MeasureTheory Set Topology Filter
namespace GK.Means

variable {A B ι : Type*}

section Samples

variable (β : Scale B) (s : Finset ι) (w : ι → ℝ) (y : ι → B)

/-- Weighted average with real weights in decoded coordinates. -/
def weighted : B :=
  β ((∑ i ∈ s, w i * β.symm (y i)) / ∑ i ∈ s, w i)

/-- All weights and observations live in the generated arithmetic. -/
def weightedOf (v : ι → B) (y : ι → B) : B :=
  weighted β s (fun i => β.symm (v i)) y

/-- The finite natural average of §3.5. Use nonempty index sets. -/
def mean : B := weighted β s (fun _ => 1) y

@[simp] theorem decode_weighted :
    β.symm (weighted β s w y) = (∑ i ∈ s, w i * β.symm (y i)) / ∑ i ∈ s, w i := by
  simp [weighted]

@[simp] theorem decode_mean :
    β.symm (mean β s y) = (∑ i ∈ s, β.symm (y i)) / s.card := by
  simp [mean]

@[simp] theorem weightedOf_encode :
    weightedOf β s (fun i => β (w i)) y = weighted β s w y := by
  simp [weightedOf]

@[simp] theorem weightedOf_one :
    weightedOf β s (fun _ => β 1) y = mean β s y := by
  simp [weightedOf, mean]

theorem weighted_const (h : (∑ i ∈ s, w i) ≠ 0) (b : B) :
    weighted β s w (fun _ => b) = b := by
  apply β.symm.injective
  rw [decode_weighted, ← Finset.sum_mul, mul_div_cancel_left₀ _ h]

theorem mean_const (hs : s.Nonempty) (b : B) : mean β s (fun _ => b) = b := by
  apply weighted_const
  simpa using (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs) : (s.card : ℝ) ≠ 0)

theorem weighted_scale (c : ℝ) (hc : c ≠ 0) :
    weighted β s (fun i => c * w i) y = weighted β s w y := by
  apply β.symm.injective
  simp only [decode_weighted, mul_assoc, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hc]

theorem weighted_add (z : ι → B) :
    weighted β s w (fun i => add β (y i) (z i)) =
      add β (weighted β s w y) (weighted β s w z) := by
  apply β.symm.injective
  simp [add, mul_add, Finset.sum_add_distrib, add_div]

theorem weighted_sub (z : ι → B) :
    weighted β s w (fun i => sub β (y i) (z i)) =
      sub β (weighted β s w y) (weighted β s w z) := by
  apply β.symm.injective
  simp [sub, mul_sub, Finset.sum_sub_distrib, sub_div]

theorem weighted_mul_const (b : B) :
    weighted β s w (fun i => mul β (y i) b) = mul β (weighted β s w y) b := by
  apply β.symm.injective
  simp only [mul, decode_weighted, Equiv.symm_apply_apply, ← mul_assoc, ← Finset.sum_mul]
  ring

theorem weighted_mem_Icc (hw : ∀ i ∈ s, 0 ≤ w i) (hm : 0 < ∑ i ∈ s, w i)
    {l u : ℝ} (hy : ∀ i ∈ s, β.symm (y i) ∈ Icc l u) :
    β.symm (weighted β s w y) ∈ Icc l u := by
  rw [decode_weighted, Set.mem_Icc, le_div_iff₀ hm, div_le_iff₀ hm]
  rw [mul_comm l, mul_comm u, Finset.sum_mul, Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hy i hi).1 (hw i hi),
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hy i hi).2 (hw i hi)⟩

theorem mean_mem_Icc (hs : s.Nonempty) {l u : ℝ} (hy : ∀ i ∈ s, β.symm (y i) ∈ Icc l u) :
    β.symm (mean β s y) ∈ Icc l u :=
  weighted_mem_Icc β s (fun _ => 1) y (fun _ _ => zero_le_one)
    (Finset.sum_pos (fun _ _ => one_pos) hs) hy

/-- The weighted center is the unique value with vanishing summed residual. -/
theorem weighted_iff_balance (h : (∑ i ∈ s, w i) ≠ 0) (b : B) :
    b = weighted β s w y ↔ ∑ i ∈ s, w i * (β.symm b - β.symm (y i)) = 0 := by
  rw [← β.symm.injective.eq_iff, decode_weighted, eq_div_iff h, mul_comm]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_eq_zero]

/-- Weighted sum of squared distances in real coordinates. -/
def squaredLoss (b : B) : ℝ :=
  ∑ i ∈ s, w i * (β.symm b - β.symm (y i)) ^ 2

/-- Exact excess loss of an arbitrary candidate over the center. -/
theorem squaredLoss_decomposition (h : (∑ i ∈ s, w i) ≠ 0) (b : B) :
    squaredLoss β s w y b =
      squaredLoss β s w y (weighted β s w y) +
        (∑ i ∈ s, w i) * (β.symm b - β.symm (weighted β s w y)) ^ 2 := by
  let m := weighted β s w y
  have hz := (weighted_iff_balance β s w y h m).mp rfl
  calc
    _ = squaredLoss β s w y m + (∑ i ∈ s, w i) * (β.symm b - β.symm m) ^ 2 +
        (2 * (β.symm b - β.symm m)) * ∑ i ∈ s, w i * (β.symm m - β.symm (y i)) := by
          unfold squaredLoss
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hz, mul_zero, add_zero]

/-- The minimizer of squared distances is unique. Positive total mass suffices. -/
theorem weighted_iff_minimizes (hm : 0 < ∑ i ∈ s, w i) (b : B) :
    b = weighted β s w y ↔ ∀ c : B, squaredLoss β s w y b ≤ squaredLoss β s w y c := by
  constructor
  · rintro rfl c
    rw [squaredLoss_decomposition β s w y hm.ne' c]
    exact le_add_of_nonneg_right (mul_nonneg hm.le (sq_nonneg _))
  · intro h
    specialize h (weighted β s w y)
    rw [squaredLoss_decomposition β s w y hm.ne' b] at h
    by_contra hb
    have hp := mul_pos hm (sq_pos_of_ne_zero (sub_ne_zero.mpr (β.symm.injective.ne hb)))
    exact (not_lt_of_ge h) (lt_add_of_pos_right _ hp)

end Samples

section Geometric

variable (s : Finset ι) (w : ι → ℝ) (x : ι → Pos)

theorem weighted_geometric_log :
    Real.log (weighted geometric s w x).val =
      (∑ i ∈ s, w i * Real.log (x i).val) / ∑ i ∈ s, w i :=
  decode_weighted geometric s w x

/-- For supplied geometric weights v > 1 the classical weights are log v. -/
theorem weightedOf_geometric (v : ι → Pos) :
    (weightedOf geometric s v x).val =
      Real.exp ((∑ i ∈ s, Real.log (v i).val * Real.log (x i).val) /
        ∑ i ∈ s, Real.log (v i).val) := rfl

theorem weighted_geometric_eq_prod :
    (weighted geometric s w x).val =
      (∏ i ∈ s, (x i).val ^ w i) ^ (∑ i ∈ s, w i)⁻¹ := by
  have hp (i : ι) := Real.rpow_pos_of_pos (x i).property (w i)
  rw [Real.rpow_def_of_pos (Finset.prod_pos fun i _ => hp i),
    Real.log_prod (fun i _ => (hp i).ne')]
  have hl (i : ι) := Real.log_rpow (x i).property (w i)
  simp only [weighted, geometric_apply, geometric_symm, hl, div_eq_mul_inv]

theorem mean_geometric_eq_prod :
    (mean geometric s x).val = (∏ i ∈ s, (x i).val) ^ (s.card : ℝ)⁻¹ := by
  simp [mean, weighted_geometric_eq_prod]

theorem weighted_geometric_le_arithmetic
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : 0 < ∑ i ∈ s, w i) :
    (weighted geometric s w x).val ≤ weighted classical s w (fun i => (x i).val) := by
  rw [weighted_geometric_eq_prod]
  exact Real.geom_mean_le_arith_mean s w (fun i => (x i).val) hw hm
    (fun i _ => (x i).property.le)

theorem mean_geometric_le_arithmetic (hs : s.Nonempty) :
    (mean geometric s x).val ≤ mean classical s (fun i => (x i).val) :=
  weighted_geometric_le_arithmetic s _ x (fun _ _ => zero_le_one)
    (Finset.sum_pos (fun _ _ => one_pos) hs)

/-- The rectangle example of §5.2 extends to arbitrary weights. -/
theorem geometric_products (y : ι → Pos) :
    (weighted geometric s w
      (fun i => ⟨(x i).val * (y i).val, mul_pos (x i).property (y i).property⟩)).val =
      (weighted geometric s w x).val * (weighted geometric s w y).val := by
  simp only [weighted, geometric_apply, geometric_symm]
  have hl (i : ι) := Real.log_mul (x i).property.ne' (y i).property.ne'
  simp_rw [hl]
  simp [mul_add, Finset.sum_add_distrib, add_div, Real.exp_add]

/-- Weighted power means tend to the weighted geometric mean as the
usual power-mean exponent tends to zero from either side. The expression
in parentheses equals one at zero, so it stays positive locally. -/
theorem tendsto_weighted_power_zero (hm : (∑ i ∈ s, w i) ≠ 0) :
    Filter.Tendsto
      (fun q : ℝ => ((∑ i ∈ s, w i * (x i).val ^ q) / ∑ i ∈ s, w i) ^ q⁻¹)
      (𝓝[≠] 0) (𝓝 (weighted geometric s w x).val) := by
  let g (q : ℝ) := (∑ i ∈ s, w i * (x i).val ^ q) / ∑ i ∈ s, w i
  have h0 : g 0 = 1 := by simp [g, hm]
  have hterm (i : ι) : HasDerivAt (fun q : ℝ => w i * (x i).val ^ q)
      (w i * Real.log (x i).val) 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).const_mul (Real.log (x i).val)).exp).const_mul (w i)
    simpa [Real.rpow_def_of_pos (x i).property] using h
  have hd : HasDerivAt g ((∑ i ∈ s, w i * Real.log (x i).val) / ∑ i ∈ s, w i) 0 :=
    (HasDerivAt.fun_sum (u := s) (A := fun i (q : ℝ) => w i * (x i).val ^ q)
      (fun i _ => hterm i)).div_const _
  have hs := hasDerivAt_iff_tendsto_slope.mp (hd.log (by simp [h0]))
  rw [h0, div_one] at hs
  have hh := (Real.continuous_exp.continuousAt.tendsto.comp hs)
  have hp : ∀ᶠ q in 𝓝[≠] (0 : ℝ), 0 < g q :=
    (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by simp [h0] : 0 < g 0))
  refine hh.congr' ?_
  filter_upwards [hp] with q hq
  change Real.exp (slope (fun t => Real.log (g t)) 0 q) = g q ^ q⁻¹
  rw [slope_def_field, h0, Real.log_one, sub_zero, sub_zero, div_eq_mul_inv,
    Real.rpow_def_of_pos hq]

/-- The parameter in *Averages* §3.8 is the exponent of the generator.
Thus the ordinary exponent inside the average is its reciprocal. -/
theorem tendsto_power_mean (hs : s.Nonempty) :
    Filter.Tendsto
      (fun p : ℝ => ((∑ i ∈ s, (x i).val ^ (1 / p)) / s.card) ^ p)
      Filter.atTop (𝓝 (mean geometric s x).val) := by
  have hm : (∑ _i ∈ s, (1 : ℝ)) ≠ 0 := (Finset.sum_pos (fun _ _ => one_pos) hs).ne'
  have h := (tendsto_weighted_power_zero s _ x hm).comp
    (tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsGT_le_nhdsNE 0))
  simpa [Function.comp_def, mean, one_div] using h

end Geometric

section Intervals

variable (α : Scale A) (β : Scale B) (f : A → B) {a b : A}

theorem average_symm (a b : A) : average α β f a b = average α β f b a := by
  unfold average
  rw [intervalIntegral.integral_symm (α.symm b) (α.symm a),
    ← neg_sub (α.symm a) (α.symm b), neg_div_neg_eq]

/-- The average is attained in the strict interior. Continuity is required
only on the closed interval in real coordinates. -/
theorem average_exists (hab : lt α a b)
    (hf : ContinuousOn (coord α β f) (Icc (α.symm a) (α.symm b))) :
    ∃ c : A, lt α a c ∧ lt α c b ∧ average α β f a b = f c := by
  unfold lt at hab
  let g := coord α β f
  let G (x : ℝ) := ∫ t in α.symm a..x, g t
  have hc : ContinuousOn G (Icc (α.symm a) (α.symm b)) := by
    rw [← uIcc_of_le hab.le] at hf ⊢
    exact intervalIntegral.continuousOn_primitive_interval hf.integrableOn_uIcc
  have hd : ∀ x ∈ Ioo (α.symm a) (α.symm b), HasDerivAt G (g x) x := by
    intro x hx
    have hn := Icc_mem_nhds hx.1 hx.2
    exact intervalIntegral.integral_hasDerivAt_right
      ((hf.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
      ⟨_, hn, hf.aestronglyMeasurable measurableSet_Icc⟩ (hf.continuousAt hn)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope G g hab hc hd
  refine ⟨α t, by simpa [lt] using ht.1, by simpa [lt] using ht.2, ?_⟩
  apply β.symm.injective
  simpa only [average, Equiv.symm_apply_apply, G, intervalIntegral.integral_same,
    sub_zero, g, coord] using he.symm

end Intervals

section Star

variable (α β : Scale A) {a b : A}

/-- The two-input star-mean of §6.3 on a common realm. Its intended
domain consists of distinct arguments. -/
def starMean (a b : A) := average α β id a b

theorem starMean_symm (a b : A) : starMean α β a b = starMean α β b a :=
  average_symm α β id a b

theorem starMean_strict (hab : lt α a b)
    (hc : ContinuousOn (coord α β id) (Icc (α.symm a) (α.symm b))) :
    lt α a (starMean α β a b) ∧ lt α (starMean α β a b) b := by
  obtain ⟨c, ha, hb, he⟩ := average_exists α β id hab hc
  unfold starMean
  rw [he]
  exact ⟨ha, hb⟩

/-- A mixed-realm form of §6.3. If both decoded maps are continuous on
the original interval, the average is attained in its *ordinary* interior,
even when the input generator reverses the order there. -/
theorem average_exists_original [ConditionallyCompleteLinearOrder A]
    [TopologicalSpace A] [OrderTopology A] [DenselyOrdered A]
    (γ : Scale B) (f : A → B) (hab : a < b)
    (hα : ContinuousOn α.symm (Icc a b)) (hf : ContinuousOn (γ.symm ∘ f) (Icc a b)) :
    ∃ c ∈ Ioo a b, average α γ f a b = f c := by
  have hcomp : ContinuousOn (coord α γ f) (α.symm '' Icc a b) := by
    have hres : Continuous (α.symm.image (Icc a b)) :=
      hα.restrict.subtype_mk fun x => ⟨x.val, x.property, rfl⟩
    have hinv : ContinuousOn α (α.symm '' Icc a b) :=
      continuousOn_iff_continuous_restrict.mpr
        hres.continuous_symm_of_equiv_compact_to_t2.subtype_val
    exact hf.comp hinv (by rintro _ ⟨x, hx, rfl⟩; simpa using hx)
  rcases lt_or_gt_of_ne (α.symm.injective.ne hab.ne) with hp | hp
  · obtain ⟨c, h₁, h₂, he⟩ := average_exists α γ f hp
      (hcomp.mono (intermediate_value_Icc hab.le hα))
    obtain ⟨t, ht, heq⟩ := intermediate_value_Ioo hab.le hα
      (show α.symm c ∈ Ioo (α.symm a) (α.symm b) from ⟨h₁, h₂⟩)
    exact ⟨t, ht, (α.symm.injective heq).symm ▸ he⟩
  · obtain ⟨c, h₁, h₂, he⟩ := average_exists α γ f hp
      (hcomp.mono (intermediate_value_Icc' hab.le hα))
    obtain ⟨t, ht, heq⟩ := intermediate_value_Ioo' hab.le hα
      (show α.symm c ∈ Ioo (α.symm b) (α.symm a) from ⟨h₁, h₂⟩)
    rw [average_symm]
    exact ⟨t, ht, (α.symm.injective heq).symm ▸ he⟩

/-- Strict internality in the ordinary order with the continuity
assumptions of §6.3 restricted to the interval of interest. -/
theorem starMean_mem_Ioo [ConditionallyCompleteLinearOrder A]
    [TopologicalSpace A] [OrderTopology A] [DenselyOrdered A]
    (hab : a < b) (hα : ContinuousOn α.symm (Icc a b))
    (hβ : ContinuousOn β.symm (Icc a b)) :
    starMean α β a b ∈ Ioo a b := by
  obtain ⟨c, hc, he⟩ := average_exists_original α β id hab hα hβ
  unfold starMean
  rw [he]
  exact hc

theorem starMean_same (hab : a ≠ b) :
    starMean α α a b = α ((α.symm a + α.symm b) / 2) := by
  have hn := sub_ne_zero.mpr (α.symm.injective.ne hab.symm)
  have hid : coord α α id = fun t => t := by funext t; simp [coord]
  unfold starMean average
  rw [hid, integral_id]
  congr 1
  field_simp
  ring

end Star

section Pairs

/-- Arithmetic mean as an average of the identity in linear coordinates. -/
theorem arithmetic_pair {x y : ℝ} (h : x ≠ y) :
    starMean classical classical x y = (x + y) / 2 :=
  starMean_same classical h

/-- Geometric mean as an average of the identity in log-log coordinates. -/
theorem bigeometric_pair {x y : Pos} (h : x ≠ y) :
    (starMean geometric geometric x y).val = Real.sqrt (x.val * y.val) := by
  rw [starMean_same geometric h, geometric_apply, geometric_symm, geometric_symm,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos (mul_pos x.property y.property),
    Real.log_mul x.property.ne' y.property.ne']
  congr 1
  ring

/-- Logarithmic mean from the anageometric average. -/
theorem logarithmic_pair (x y : Pos) :
    average geometric classical Subtype.val x y =
      (y.val - x.val) / (Real.log y.val - Real.log x.val) := by
  change (∫ t in Real.log x.val..Real.log y.val, Real.exp t) / (Real.log y.val - Real.log x.val) = _
  rw [integral_exp, Real.exp_log x.property, Real.exp_log y.property]

/-- Total extension of the identity on the positive half-line. -/
def positivePart (x : ℝ) : Pos := if h : 0 < x then ⟨x, h⟩ else ⟨1, one_pos⟩

@[simp] theorem positivePart_val {x : ℝ} (h : 0 < x) : (positivePart x).val = x := by
  simp [positivePart, h]

/-- Identric mean from the geometric average of the identity. -/
theorem identric_pair {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≠ y) :
    (average classical geometric positivePart x y).val =
      Real.exp ((y * Real.log y - x * Real.log x) / (y - x) - 1) := by
  have he : EqOn (coord classical geometric positivePart) Real.log (uIcc x y) := by
    intro t ht
    have hp : 0 < t := (lt_min hx hy).trans_le ht.1
    simp [coord, hp]
  unfold average
  rw [geometric_apply, classical_symm, classical_symm,
    intervalIntegral.integral_congr he, integral_log]
  congr 1
  have hn : y - x ≠ 0 := sub_ne_zero.mpr h.symm
  field_simp
  ring

end Pairs

/-! ## Characterization by constants, monotonicity and concatenation

The three postulates in §§1.2, 1.5, 4.2 and 4.5 determine the average.
In coordinates, the proof works for any positive additive interval mass.
Uniform continuity compares two candidates on short intervals. Bisection
then transfers that bound back to an arbitrary interval. No linearity or
regularity of the candidates is assumed.
-/

section Characterization

abbrev Operator := (ℝ → ℝ) → ℝ → ℝ → ℝ

/-- The three laws on nondegenerate, positively oriented intervals. -/
structure IsAverage (μ : ℝ → ℝ → ℝ) (M : Operator) : Prop where
  constant : ∀ {a b : ℝ}, a < b → ∀ k : ℝ, M (fun _ => k) a b = k
  monotone : ∀ {a b : ℝ} {f g : ℝ → ℝ}, a < b →
    ContinuousOn f (Icc a b) → ContinuousOn g (Icc a b) →
    (∀ t ∈ Icc a b, f t ≤ g t) → M f a b ≤ M g a b
  paste : ∀ {a b c : ℝ} {f : ℝ → ℝ}, a < b → b < c → ContinuousOn f (Icc a c) →
    μ a b * M f a b + μ b c * M f b c = μ a c * M f a c

variable {μ : ℝ → ℝ → ℝ} {M N : Operator} {a b : ℝ} {f : ℝ → ℝ}

theorem IsAverage.bounds (hM : IsAverage μ M) (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) {l u : ℝ}
    (h : ∀ t ∈ Icc a b, f t ∈ Icc l u) : M f a b ∈ Icc l u := by
  have hl := hM.monotone (f := fun _ => l) hab continuousOn_const hf
    (fun t ht => (h t ht).1)
  have hu := hM.monotone (g := fun _ => u) hab hf continuousOn_const
    (fun t ht => (h t ht).2)
  rw [hM.constant hab] at hl hu
  exact ⟨hl, hu⟩

private theorem IsAverage.compare (hM : IsAverage μ M) (hN : IsAverage μ N)
    (hp : ∀ {r s}, r < s → 0 < μ r s)
    (ha : ∀ {r t s}, r < t → t < s → μ r t + μ t s = μ r s)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    M f a b ≤ N f a b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / 2) (half_pos hε)
  have step (n : ℕ) : ∀ r s : ℝ, a ≤ r → r < s → s ≤ b → s - r < 2 ^ n * δ →
      M f r s ≤ N f r s + ε := by
    induction n with
    | zero =>
      intro r s har hrs hsb hlen
      rw [pow_zero, one_mul] at hlen
      have hsub := Icc_subset_Icc har hsb
      have hlocal : ∀ t ∈ Icc r s, f t ∈ Icc (f r - ε / 2) (f r + ε / 2) := by
        intro t ht
        have hdist : dist t r < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          exact (sub_le_sub_right ht.2 r).trans_lt hlen
        have hdiff := hu t (hsub ht) r (hsub (left_mem_Icc.mpr hrs.le)) hdist
        rw [Real.dist_eq, abs_lt] at hdiff
        constructor <;> linarith
      have hm := (hM.bounds hrs (hf.mono hsub) hlocal).2
      have hn := (hN.bounds hrs (hf.mono hsub) hlocal).1
      linarith
    | succ n ih =>
      intro r s har hrs hsb hlen
      let t := (r + s) / 2
      have hrt : r < t := by unfold t; linarith
      have hts : t < s := by unfold t; linarith
      rw [pow_succ] at hlen
      have hleft := ih r t har hrt (hts.le.trans hsb) (by unfold t; linarith)
      have hright := ih t s (har.trans hrt.le) hts hsb (by unfold t; linarith)
      have hc := hf.mono (Icc_subset_Icc har hsb)
      apply le_of_mul_le_mul_left _ (hp hrs)
      rw [mul_add, ← hM.paste hrt hts hc, ← hN.paste hrt hts hc, ← ha hrt hts]
      linear_combination (mul_le_mul_of_nonneg_left hleft (hp hrt).le) +
        (mul_le_mul_of_nonneg_left hright (hp hts).le)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((b - a) / δ) (by norm_num : (1 : ℝ) < 2)
  exact step n a b le_rfl hab le_rfl ((div_lt_iff₀ hδ).mp hn)

theorem IsAverage.unique (hM : IsAverage μ M) (hN : IsAverage μ N)
    (hp : ∀ {r s}, r < s → 0 < μ r s)
    (ha : ∀ {r t s}, r < t → t < s → μ r t + μ t s = μ r s)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    M f a b = N f a b :=
  le_antisymm (hM.compare hN hp ha hab hf) (hN.compare hM hp ha hab hf)

private theorem mass_positive (u : Weight) (hab : a < b) : 0 < u.mass a b :=
  intervalIntegral.integral_pos hab u.cont.continuousOn (fun x _ => (u.pos x).le)
    ⟨a, left_mem_Icc.mpr hab.le, u.pos a⟩

theorem weighted_average_laws (u : Weight) : IsAverage u.mass u.average where
  constant {a b} hab k := by
    unfold Weight.average Weight.integral
    rw [intervalIntegral.integral_mul_const]
    exact mul_div_cancel_left₀ k (mass_positive u hab).ne'
  monotone {a b f g} hab hf hg hfg := by
    apply div_le_div_of_nonneg_right _ (mass_positive u hab).le
    exact intervalIntegral.integral_mono_on hab.le
      ((u.cont.continuousOn.mul hf).intervalIntegrable_of_Icc hab.le)
      ((u.cont.continuousOn.mul hg).intervalIntegrable_of_Icc hab.le)
      (fun t ht => mul_le_mul_of_nonneg_left (hfg t ht) (u.pos t).le)
  paste {a b c f} hab hbc hf := by
    unfold Weight.average
    rw [mul_div_cancel₀ _ (mass_positive u hab).ne',
      mul_div_cancel₀ _ (mass_positive u hbc).ne',
      mul_div_cancel₀ _ (mass_positive u (hab.trans hbc)).ne']
    have hc := u.cont.continuousOn.mul hf
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono (Icc_subset_Icc_right hbc.le)).intervalIntegrable_of_Icc hab.le)
      ((hc.mono (Icc_subset_Icc_left hab.le)).intervalIntegrable_of_Icc hbc.le)

theorem weighted_average_unique (u : Weight) (hM : IsAverage u.mass M)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) : M f a b = u.average f a b :=
  hM.unique (weighted_average_laws u) (mass_positive u)
    (fun {_ _ _} _ _ => intervalIntegral.integral_add_adjacent_intervals
      (u.cont.intervalIntegrable _ _) (u.cont.intervalIntegrable _ _)) hab hf

theorem arithmetic_average_unique (hM : IsAverage (fun r s => s - r) M)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    M f a b = (∫ t in a..b, f t) / (b - a) := by
  have hu : Weight.unit.mass = fun r s => s - r := by
    funext r s
    simp [Weight.mass, Weight.unit, smul_eq_mul]
  rw [← hu] at hM
  simpa [Weight.average, Weight.integral, hu, Weight.unit, Weight.mass, smul_eq_mul] using
    weighted_average_unique Weight.unit hM hab hf

/-- Decode an arbitrary candidate averaging rule for comparison with the
three laws. The operator is probed on functions obtained by lifting real data. -/
def decodeOperator (α : Scale A) (β : Scale B) (T : (A → B) → A → A → B) : Operator :=
  fun g r s => β.symm (T (lift α β g) (α r) (α s))

theorem generated_average_unique (α : Scale A) (β : Scale B)
    (T : (A → B) → A → A → B)
    (hT : IsAverage (fun r s => s - r) (decodeOperator α β T))
    {g : A → B} {r s : A} (hrs : lt α r s)
    (hg : ContinuousOn (coord α β g) (Icc (α.symm r) (α.symm s))) :
    T g r s = average α β g r s := by
  apply β.symm.injective
  simpa [decodeOperator, average] using arithmetic_average_unique hT hrs hg

theorem generated_weighted_average_unique (α : Scale A) (β : Scale B)
    (u : Weight) (T : (A → B) → A → A → B)
    (hT : IsAverage u.mass (decodeOperator α β T))
    {g : A → B} {r s : A} (hrs : lt α r s)
    (hg : ContinuousOn (coord α β g) (Icc (α.symm r) (α.symm s))) :
    T g r s = β (u.average (coord α β g) (α.symm r) (α.symm s)) := by
  apply β.symm.injective
  simpa [decodeOperator] using weighted_average_unique u hT hrs hg

end Characterization

end GK.Means
