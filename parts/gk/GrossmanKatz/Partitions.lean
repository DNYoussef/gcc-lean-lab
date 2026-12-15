import GrossmanKatz.Base

/-!
# The partition limits behind generated integration and averaging

References: Grossman & Katz, *Non-Newtonian Calculus* §§6.4, 6.6,
Grossman, Grossman & Katz, *Averages* §§4.2–4.6 and *The First Systems
of Weighted Differential and Integral Calculus* §§2.1–2.2, 2.9, 3.1–3.2, 3.9,
and Jane Grossman, *Meta-Calculus* §§2.3–2.4, 2.9, 2.12.

Here `n` counts cells, so the book's partition has `n + 1` points.
The left sums omit the final endpoint. The averages include both endpoints.
The estimates use continuity only on the interval under consideration.
-/
noncomputable section
open MeasureTheory Set Filter Topology

namespace GK.Partitions

variable {a b : ℝ} {n : ℕ} {s : ℕ → ℝ} {f g : ℝ → ℝ}

/-- Only indices from zero through `n` matter. -/
structure IsGrid (a b : ℝ) (n : ℕ) (s : ℕ → ℝ) : Prop where
  start : s 0 = a
  finish : s n = b
  mono : ∀ {i j}, i ≤ j → j ≤ n → s i ≤ s j

theorem IsGrid.mem (hs : IsGrid a b n s) {i : ℕ} (hi : i ≤ n) :
    s i ∈ Icc a b :=
  ⟨hs.start ▸ hs.mono (Nat.zero_le i) hi, hs.finish ▸ hs.mono hi le_rfl⟩

theorem IsGrid.cell (hs : IsGrid a b n s) {i : ℕ} (hi : i < n) :
    Icc (s i) (s (i+1)) ⊆ Icc a b :=
  Icc_subset_Icc (hs.mem hi.le).1 (hs.mem hi).2

theorem IsGrid.integrable (hs : IsGrid a b n s) (hf : ContinuousOn f (Icc a b))
    {i : ℕ} (hi : i < n) : IntervalIntegrable f volume (s i) (s (i+1)) :=
  (hf.mono (hs.cell hi)).intervalIntegrable_of_Icc (hs.mono (Nat.le_succ i) hi)

/-- A weighted left sum. The density `g` may change sign. -/
def cellSum (g f : ℝ → ℝ) (n : ℕ) (s : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (∫ x in s i..s (i+1), g x) * f (s i)

/-- One cell contributes at most its length times the density bound
times the oscillation of the sampled function. -/
theorem cell_error {p q C η : ℝ} (hpq : p ≤ q)
    (hg : ContinuousOn g (Icc p q)) (hf : ContinuousOn f (Icc p q))
    (hC : ∀ x ∈ Icc p q, |g x| ≤ C)
    (hη : ∀ x ∈ Icc p q, |f p - f x| ≤ η) :
    |(∫ x in p..q, g x) * f p - (∫ x in p..q, g x * f x)| ≤ C * η * (q - p) := by
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub
    (f := fun x => g x * f p) (g := fun x => g x * f x)
    ((hg.mul continuousOn_const).intervalIntegrable_of_Icc hpq)
    ((hg.mul hf).intervalIntegrable_of_Icc hpq)]
  rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hpq)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le hpq] at hx
  have h : x ∈ Icc p q := Ioc_subset_Icc_self hx
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact mul_le_mul (hC x h) (hη x h) (abs_nonneg _) ((abs_nonneg _).trans (hC x h))

/-- A global error estimate valid also for nonuniform grids. -/
theorem error_bound (hs : IsGrid a b n s)
    (hg : ContinuousOn g (Icc a b)) (hf : ContinuousOn f (Icc a b))
    {C η : ℝ} (hC : ∀ x ∈ Icc a b, |g x| ≤ C)
    (hη : ∀ i < n, ∀ x ∈ Icc (s i) (s (i+1)), |f (s i) - f x| ≤ η) :
    |cellSum g f n s - (∫ x in a..b, g x * f x)| ≤ C * η * (b - a) := by
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x => g x * f x) (a := s) (n := n) (fun _ hi => hs.integrable (hg.mul hf) hi)
  rw [hs.start, hs.finish] at hsplit
  rw [cellSum, ← hsplit, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum : C * η * (b - a) =
      ∑ i ∈ Finset.range n, C * η * (s (i+1) - s i) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub, hs.start, hs.finish]
  rw [hsum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact cell_error (hs.mono (Nat.le_succ i) hi') (hg.mono (hs.cell hi'))
    (hf.mono (hs.cell hi')) (fun x hx => hC x (hs.cell hi' hx)) (hη i hi')

/-- The largest cell tends to zero, with no hypothesis on the relative
lengths of neighboring cells. -/
def VanishingMesh (S : ℕ → ℕ → ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ i < n, S n (i+1) - S n i < δ

theorem tendsto_cellSum (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hf : ContinuousOn f (Icc a b))
    {S : ℕ → ℕ → ℝ} (hs : ∀ n > 0, IsGrid a b n (S n)) (hm : VanishingMesh S) :
    Tendsto (fun n => cellSum g f n (S n)) atTop (𝓝 (∫ x in a..b, g x * f x)) := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let C := |K| + 1
  have hC : 0 < C := by unfold C; positivity
  have hcb : ∀ x ∈ Icc a b, |g x| ≤ C := by
    intro x hx
    rw [← Real.norm_eq_abs]
    exact (hK x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hw : 0 < b - a := sub_pos.mpr hab
  let η := ε / 2 / (C * (b - a))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
  filter_upwards [eventually_gt_atTop 0, hm δ hδ] with n hn hnδ
  have hgrid := hs n hn
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (error_bound hgrid hg hf hcb (η := η) ?_) ?_
  · intro i hi x hx
    rw [← Real.dist_eq]
    apply le_of_lt
    apply huc _ (hgrid.mem hi.le) _ (hgrid.cell hi hx)
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact lt_of_le_of_lt (sub_le_sub_right hx.2 _) (hnδ i hi)
  · calc
      C * η * (b - a) = ε / 2 := by unfold η; field_simp
      _ < ε := half_lt_self hε

/-- Equally spaced partition in real coordinates. -/
def node (a b : ℝ) (n i : ℕ) : ℝ := a + i * ((b - a) / n)

@[simp] theorem node_zero : node a b n 0 = a := by simp [node]

theorem node_end (hn : 0 < n) : node a b n n = b := by
  have h : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [node, mul_div_cancel₀ _ h, add_sub_cancel]

theorem node_step (a b : ℝ) (n i : ℕ) :
    node a b n (i+1) - node a b n i = (b - a) / n := by
  simp only [node, Nat.cast_add, Nat.cast_one]
  ring

theorem node_isGrid (hab : a < b) (hn : 0 < n) : IsGrid a b n (node a b n) where
  start := node_zero
  finish := node_end hn
  mono h _ := add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h) (div_nonneg (sub_nonneg.mpr hab.le) (Nat.cast_nonneg _))) _

theorem node_mesh (a b : ℝ) : VanishingMesh (node a b) := by
  intro δ hδ
  have h : Tendsto (fun n : ℕ => (b - a) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_lt_const hδ] with n hn i _
  rw [node_step]
  exact hn

/-- The sum of left samples times the common cell width. -/
def leftSum (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ((b - a) / n) * f (node a b n i)

/-- The mean of the `n+1` samples including both endpoints of a grid. -/
def sampleMean (f : ℝ → ℝ) (n : ℕ) (s : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range (n+1), f (s i)) / ((n : ℝ) + 1)

theorem tendsto_leftSum (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (leftSum f a b) atTop (𝓝 (∫ t in a..b, f t)) := by
  have h := tendsto_cellSum hab (g := fun _ => 1) continuousOn_const hf
    (fun _ hn => node_isGrid hab hn) (node_mesh a b)
  simpa [cellSum, intervalIntegral.integral_const, smul_eq_mul, node_step, leftSum] using h

/-- Sampling a density on an ordinary grid recovers the interval mass. -/
theorem tendsto_mass (u : Weight) (hab : a < b) :
    Tendsto (leftSum u a b) atTop (𝓝 (u.mass a b)) :=
  tendsto_leftSum hab u.cont.continuousOn

/-- Sampling the product on an ordinary grid recovers the weighted integral. -/
theorem tendsto_weightedSum (u : Weight) (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (leftSum (fun x => u x * f x) a b) atTop (𝓝 (u.integral f a b)) :=
  tendsto_leftSum hab (u.cont.continuousOn.mul hf)

open scoped NNReal in
/-- A finite error guarantee, in the real coordinates used by the calculus.
The estimate is valid for any supplied Lipschitz bound; it need not be sharp. -/
theorem leftSum_error {K : ℝ≥0} (hab : a < b) (hf : LipschitzOnWith K f (Icc a b))
    (hn : 0 < n) :
    |leftSum f a b n - (∫ t in a..b, f t)| ≤ (K : ℝ) * (b - a) ^ 2 / n := by
  have grid := node_isGrid hab hn
  have hlocal : ∀ i < n, ∀ x ∈ Icc (node a b n i) (node a b n (i+1)),
      |f (node a b n i) - f x| ≤ K * ((b - a) / n) := by
    intro i hi x hx
    rw [← Real.dist_eq]
    refine (hf.dist_le_mul _ (grid.mem hi.le) x (grid.cell hi hx)).trans ?_
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact (sub_le_sub_right hx.2 _).trans_eq (node_step a b n i)
  have h := error_bound grid (g := fun _ => 1) continuousOn_const hf.continuousOn
    (C := 1) (fun _ _ => by simp) hlocal
  rw [show (K : ℝ) * (b - a) ^ 2 / n = K * ((b - a) / n) * (b - a) by ring]
  simpa [cellSum, intervalIntegral.integral_const, smul_eq_mul, node_step, leftSum] using h

/-- Passing from `n` left samples to `n+1` samples, with equal cell masses
`m/n`, preserves the limiting mean. -/
theorem tendsto_sampleMean_of_cellSum {S : ℕ → ℕ → ℝ} {m L : ℝ}
    (hm : m ≠ 0) (hend : ∀ n > 0, S n n = b)
    (heq : ∀ n > 0, ∀ i < n, (∫ x in S n i..S n (i+1), g x) = m / n)
    (h : Tendsto (fun n => cellSum g f n (S n)) atTop (𝓝 L)) :
    Tendsto (fun n => sampleMean f n (S n)) atTop (𝓝 (L / m)) := by
  have h' := ((h.div_const m).mul (tendsto_natCast_div_add_atTop (1 : ℝ))).add
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (f b))
  rw [mul_one, mul_zero, add_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum : cellSum g f n (S n) = m / n * ∑ i ∈ Finset.range n, f (S n i) := by
    rw [cellSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [heq n hn i (Finset.mem_range.mp hi)]
  rw [hsum, sampleMean, Finset.sum_range_succ, hend n hn]
  field_simp

/-- Averages taken over all the points of an arithmetic partition. -/
theorem tendsto_sampleMean (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => sampleMean f n (node a b n)) atTop
      (𝓝 ((∫ t in a..b, f t) / (b - a))) := by
  apply tendsto_sampleMean_of_cellSum (g := fun _ => 1) (b := b)
    (sub_pos.mpr hab).ne' (fun _ hn => node_end hn)
  · intro n _ i _
    simp [intervalIntegral.integral_const, smul_eq_mul, node_step]
  · simpa only [one_mul] using tendsto_cellSum hab (g := fun _ => 1) continuousOn_const hf
      (fun _ hn => node_isGrid hab hn) (node_mesh a b)

/-- Left sums recover changes measured against a differentiable path.
Set `f = v`, `p = h`, and `g = deriv h` for *Meta-Calculus* §2.4. -/
theorem tendsto_stieltjes (hab : a < b) (hf : ContinuousOn f (Icc a b))
    {p : ℝ → ℝ} (hp : ∀ x ∈ Icc a b, HasDerivAt p (g x) x)
    (hg : ContinuousOn g (Icc a b)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n,
      f (node a b n i) * (p (node a b n (i+1)) - p (node a b n i))) atTop
      (𝓝 (∫ x in a..b, f x * g x)) := by
  have h := tendsto_cellSum hab hg hf (fun _ hn => node_isGrid hab hn) (node_mesh a b)
  simp_rw [mul_comm (g _) (f _)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have grid := node_isGrid hab hn
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have dh : ∀ x ∈ uIcc (node a b n i) (node a b n (i+1)), HasDerivAt p (g x) x := by
    rw [uIcc_of_le (grid.mono (Nat.le_succ i) hi')]
    exact fun x hx => hp x (grid.cell hi' hx)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dh (grid.integrable hg hi'), mul_comm]

/-- A positive continuous density supplies the weights for all `n+1` samples. -/
def weightedMean (u : Weight) (f : ℝ → ℝ) (n : ℕ) (s : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range (n+1), u (s i) * f (s i)) / (∑ i ∈ Finset.range (n+1), u (s i))

private theorem lower_bound (u : Weight) (hab : a < b) :
    ∃ c > 0, ∀ p q, a ≤ p → q ≤ b → p ≤ q → c * (q-p) ≤ u.mass p q := by
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) u.cont.continuousOn
  refine ⟨u x, u.pos x, fun p q hp hq hpq => ?_⟩
  have h := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => u x) hpq
    intervalIntegrable_const (u.cont.intervalIntegrable p q)
    (fun _ hy => hx (Icc_subset_Icc hp hq hy))
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
  exact h

private theorem mass_ne (u : Weight) (hab : a < b) : u.mass a b ≠ 0 := by
  obtain ⟨c, hc, h⟩ := lower_bound u hab
  exact ((mul_pos hc (sub_pos.mpr hab)).trans_le (h a b le_rfl le_rfl hab.le)).ne'

theorem tendsto_weightedMean (u : Weight) (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => weightedMean u f n (node a b n)) atTop (𝓝 (u.average f a b)) := by
  have hw : (∫ t in a..b, u t) / (b - a) ≠ 0 :=
    div_ne_zero (mass_ne u hab) (sub_pos.mpr hab).ne'
  have h := (tendsto_sampleMean hab (u.cont.continuousOn.mul hf)).div
    (tendsto_sampleMean hab u.cont.continuousOn) hw
  rw [div_div_div_cancel_right₀ (sub_pos.mpr hab).ne'] at h
  refine h.congr ?_
  intro n
  simp only [Pi.div_apply, sampleMean, weightedMean]
  apply div_div_div_cancel_right₀
  positivity

/-- Equal mass cells, which need not have equal Euclidean length.
The value of each mass is forced by additivity of the integral. -/
structure IsMassGrid (u : Weight) (a b : ℝ) (n : ℕ) (s : ℕ → ℝ) : Prop
    extends IsGrid a b n s where
  equal : ∀ i < n, u.mass (s i) (s (i+1)) = u.mass a b / n

private theorem primitive_diff (u : Weight) (a x y : ℝ) :
    u.mass a y - u.mass a x = u.mass x y := by
  rw [sub_eq_iff_eq_add, add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (u.cont.intervalIntegrable a x) (u.cont.intervalIntegrable x y)).symm

private theorem primitive_strict (u : Weight) (a : ℝ) : StrictMono (u.mass a) := by
  intro x y hxy
  obtain ⟨c, hc, h⟩ := lower_bound u hxy
  rw [← sub_pos, primitive_diff]
  exact (mul_pos hc (sub_pos.mpr hxy)).trans_le (h x y le_rfl le_rfl hxy.le)

/-- Existence needs no global surjectivity of the cumulative mass function.
Only its image on the given interval is used. -/
theorem exists_massGrid (u : Weight) (hab : a < b) (hn : 0 < n) :
    ∃ s, IsMassGrid u a b n s := by
  have hmono := primitive_strict u a
  have hc : Continuous (u.mass a) :=
    intervalIntegral.continuous_primitive (fun p q => u.cont.intervalIntegrable p q) a
  let t := node (u.mass a a) (u.mass a b) n
  have ht : IsGrid (u.mass a a) (u.mass a b) n t := node_isGrid (hmono hab) hn
  have hpre : ∀ i : ℕ, ∃ x : ℝ, i ≤ n → u.mass a x = t i := by
    intro i
    by_cases hi : i ≤ n
    · obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab.le hc.continuousOn (ht.mem hi)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨b, fun h => (hi h).elim⟩
  choose s hs using hpre
  refine ⟨s, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · exact hmono.injective ((hs 0 (Nat.zero_le n)).trans ht.start)
  · exact hmono.injective ((hs n le_rfl).trans ht.finish)
  · intro i j hij hj
    rw [← hmono.le_iff_le, hs i (hij.trans hj), hs j hj]
    exact ht.mono hij hj
  · intro i hi
    rw [← primitive_diff u a, hs (i+1) hi, hs i hi.le]
    unfold t
    rw [node_step]
    simp [Weight.mass]

/-- The book only requires the cell masses to coincide; summation
recovers their common value. -/
theorem IsMassGrid.of_equal {u : Weight} (hs : IsGrid a b n s) (hn : 0 < n)
    {k : ℝ} (heq : ∀ i < n, u.mass (s i) (s (i+1)) = k) : IsMassGrid u a b n s := by
  have hsum : ∑ i ∈ Finset.range n, u.mass (s i) (s (i+1)) = u.mass a b := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := s) (n := n)
      (fun i hi => hs.integrable u.cont.continuousOn hi)
    rw [hs.start, hs.finish] at h
    exact h
  rw [Finset.sum_congr rfl (g := fun _ => k) (fun i hi => heq i (Finset.mem_range.mp hi)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] at hsum
  exact ⟨hs, fun i hi => (heq i hi).trans
    ((eq_div_iff (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne').mpr hsum)⟩

theorem IsMassGrid.strict {u : Weight} (hs : IsMassGrid u a b n s)
    (hab : a < b) {i : ℕ} (hi : i < n) : s i < s (i+1) := by
  have hpos : 0 < u.mass a b :=
    intervalIntegral.integral_pos hab u.cont.continuousOn (fun x _ => (u.pos x).le)
      ⟨a, left_mem_Icc.mpr hab.le, u.pos a⟩
  rw [← (primitive_strict u a).lt_iff_lt, ← sub_pos, primitive_diff, hs.equal i hi]
  exact div_pos hpos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi))

/-- A canonical family of equal-mass grids. Only positive cell counts
and strictly increasing endpoints are used by the limit theorems. -/
def massGrid (u : Weight) (a b : ℝ) (n : ℕ) : ℕ → ℝ :=
  if h : a < b ∧ 0 < n then (exists_massGrid u h.1 h.2).choose else fun _ => a

theorem massGrid_spec (u : Weight) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    IsMassGrid u a b n (massGrid u a b n) := by
  rw [massGrid, dif_pos ⟨hab, hn⟩]
  exact (exists_massGrid u hab hn).choose_spec

/-- All equal-mass grids agree through the final index. -/
theorem IsMassGrid.unique {u : Weight} {t : ℕ → ℝ} (hs : IsMassGrid u a b n s)
    (ht : IsMassGrid u a b n t) {i : ℕ} (hi : i ≤ n) : s i = t i := by
  induction i with
  | zero => exact hs.start.trans ht.start.symm
  | succ i ih =>
    have h := (hs.equal i hi).trans (ht.equal i hi).symm
    rw [ih (Nat.le_of_succ_le hi)] at h
    exact (primitive_strict u (t i)).injective h

/-- On a compact interval a positive continuous density has a positive
minimum. Hence a small mass also forces a small cell width. -/
theorem massGrid_mesh {u : Weight} (hab : a < b) {S : ℕ → ℕ → ℝ}
    (hs : ∀ n > 0, IsMassGrid u a b n (S n)) : VanishingMesh S := by
  obtain ⟨c, hc, h⟩ := lower_bound u hab
  intro δ hδ
  have hm : Tendsto (fun n : ℕ => u.mass a b / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hm.eventually_lt_const (mul_pos hc hδ)]
    with n hn hnδ i hi
  have grid := hs n hn
  have hcell := h _ _ (grid.mem hi.le).1 (grid.mem hi).2 (grid.mono (Nat.le_succ i) hi)
  rw [grid.equal i hi] at hcell
  exact lt_of_mul_lt_mul_left (hcell.trans_lt hnδ) hc.le

theorem tendsto_massGrid_sum {u : Weight} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    {S : ℕ → ℕ → ℝ} (hs : ∀ n > 0, IsMassGrid u a b n (S n)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, u.mass a b / n * f (S n i)) atTop
      (𝓝 (u.integral f a b)) := by
  have h := tendsto_cellSum hab u.cont.continuousOn hf
    (fun _ hn => (hs _ hn).toIsGrid) (massGrid_mesh hab hs)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply Finset.sum_congr rfl
  intro i hi
  exact congrArg (fun w => w * f (S n i)) ((hs n hn).equal i (Finset.mem_range.mp hi))

/-- The unweighted sample mean on equal-mass grids has the very same
limit as the weighted sample mean on equal-width grids. -/
theorem tendsto_massGrid_mean {u : Weight} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    {S : ℕ → ℕ → ℝ} (hs : ∀ n > 0, IsMassGrid u a b n (S n)) :
    Tendsto (fun n => sampleMean f n (S n)) atTop (𝓝 (u.average f a b)) := by
  exact tendsto_sampleMean_of_cellSum (g := u) (b := b) (mass_ne u hab)
    (fun n hn => (hs n hn).finish) (fun n hn => (hs n hn).equal)
    (tendsto_cellSum hab u.cont.continuousOn hf (fun _ hn => (hs _ hn).toIsGrid)
      (massGrid_mesh hab hs))

/-- The same continuous weighted average can be obtained in two ways.
The first sequence weights the samples, while the second moves the nodes. -/
theorem two_weighted_limits (u : Weight) (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => weightedMean u f n (node a b n)) atTop (𝓝 (u.average f a b)) ∧
    Tendsto (fun n => sampleMean f n (massGrid u a b n)) atTop (𝓝 (u.average f a b)) :=
  ⟨tendsto_weightedMean u hab hf, tendsto_massGrid_mean hab hf (massGrid_spec u hab)⟩

/-- The original left-sample definition of meta-change, with `v`
evaluated at the left argument (not the path value). -/
theorem tendsto_metaChange (v : Weight) (hab : a < b)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hc : ContinuousOn (deriv f) (Icc a b)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n,
      v (node a b n i) * (f (node a b n (i+1)) - f (node a b n i))) atTop
      (𝓝 (v.integral (deriv f) a b)) :=
  tendsto_stieltjes hab v.cont.continuousOn (fun x hx => (hd x hx).hasDerivAt) hc

/-! ### Generated scales

Convergence on the value scale means convergence after decoding with `β.symm`.
There is no ambient continuity requirement on the generators themselves.
-/
section Generated

variable {A B : Type*} (α : Scale A) (β : Scale B) (F : A → B) (r t : A)

/-- The points of the α-partition of the α-interval from `r` to `t`. -/
def point (n i : ℕ) : A := α (node (α.symm r) (α.symm t) n i)

@[simp] theorem point_start (n : ℕ) : point α r t n 0 = r := by simp [point]

theorem point_end (hn : 0 < n) : point α r t n n = t := by simp [point, node_end hn]

theorem point_step (n i : ℕ) :
    sub α (point α r t n (i+1)) (point α r t n i) =
      α ((α.symm t - α.symm r) / n) := by simp [point, sub, node_step]

/-- Sum of β-products of transferred cell width and left sample. -/
def starSum (n : ℕ) : B :=
  β (∑ i ∈ Finset.range n,
    ((α.symm t - α.symm r) / n) * β.symm (F (point α r t n i)))

/-- The β-average of all values, including the last one. -/
def starMean (n : ℕ) : B :=
  β ((∑ i ∈ Finset.range (n+1), β.symm (F (point α r t n i))) / ((n : ℝ) + 1))

/-- *Non-Newtonian Calculus* §6.6. -/
theorem tendsto_integral (hrt : lt α r t)
    (hc : ContinuousOn (coord α β F) (Icc (α.symm r) (α.symm t))) :
    Tendsto (fun n => β.symm (starSum α β F r t n)) atTop (𝓝 (β.symm (integral α β F r t))) := by
  simp only [starSum, integral, Equiv.symm_apply_apply]
  exact tendsto_leftSum hrt hc

/-- *Non-Newtonian Calculus* §6.4 and *Averages* §4.2. -/
theorem tendsto_average (hrt : lt α r t)
    (hc : ContinuousOn (coord α β F) (Icc (α.symm r) (α.symm t))) :
    Tendsto (fun n => β.symm (starMean α β F r t n)) atTop (𝓝 (β.symm (average α β F r t))) := by
  simp only [starMean, average, Equiv.symm_apply_apply]
  simpa only [sampleMean, point, coord] using tendsto_sampleMean hrt hc

/-- *Averages* §4.5. The hypothesis on a weight `W` says exactly
that its coordinates form a positive continuous density `u`. -/
theorem tendsto_weighted_average (W : A → B) (u : Weight)
    (hu : coord α β W = u.w) (hrt : lt α r t)
    (hc : ContinuousOn (coord α β F) (Icc (α.symm r) (α.symm t))) :
    Tendsto (fun n =>
      (∑ i ∈ Finset.range (n+1), β.symm (W (point α r t n i)) * β.symm (F (point α r t n i))) /
      (∑ i ∈ Finset.range (n+1), β.symm (W (point α r t n i)))) atTop
      (𝓝 (u.average (coord α β F) (α.symm r) (α.symm t))) := by
  have h := tendsto_weightedMean u hrt hc
  unfold weightedMean at h
  rw [← hu] at h
  exact h

theorem tendsto_weighted_integral (W : A → B) (u : Weight)
    (hu : coord α β W = u.w) (hrt : lt α r t)
    (hc : ContinuousOn (coord α β F) (Icc (α.symm r) (α.symm t))) :
    Tendsto (fun n => β.symm (starSum α β (fun x => mul β (W x) (F x)) r t n)) atTop
      (𝓝 (u.integral (coord α β F) (α.symm r) (α.symm t))) := by
  have h := tendsto_weightedSum u hrt hc
  rw [← hu] at h
  simpa only [starSum, point, mul, Equiv.symm_apply_apply, leftSum, coord] using h

end Generated

/-! ### Characterization by three laws

An alternative interval rule need only integrate constants correctly,
preserve order and paste adjacent intervals. No linearity or continuity
of the rule is required. The proof forces it to be the limit of the same
left sums as the ordinary weighted integral.
-/

section Uniqueness

abbrev Operator := (ℝ → ℝ) → ℝ → ℝ → ℝ

structure IsIntegral (μ : ℝ → ℝ → ℝ) (Q : Operator) : Prop where
  constant : ∀ {a b : ℝ}, a < b → ∀ k : ℝ, Q (fun _ => k) a b = μ a b * k
  monotone : ∀ {a b : ℝ} {f g : ℝ → ℝ}, a < b →
    ContinuousOn f (Icc a b) → ContinuousOn g (Icc a b) →
    (∀ x ∈ Icc a b, f x ≤ g x) → Q f a b ≤ Q g a b
  paste : ∀ {a b c : ℝ} {f : ℝ → ℝ}, a < b → b < c → ContinuousOn f (Icc a c) →
    Q f a b + Q f b c = Q f a c

variable {μ : ℝ → ℝ → ℝ} {Q : Operator}

theorem IsIntegral.sum_grid (hQ : IsIntegral μ Q) (hf : ContinuousOn f (Icc a b))
    (hs : IsGrid a b n s) (hn : 0 < n) (hstep : ∀ i < n, s i < s (i+1)) :
    ∑ i ∈ Finset.range n, Q f (s i) (s (i+1)) = Q f a b := by
  have aux (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
      ∑ i ∈ Finset.range k, Q f (s i) (s (i+1)) = Q f (s 0) (s k) := by
    induction k with
    | zero => exact absurd hk (lt_irrefl _)
    | succ k ih =>
      rw [Finset.sum_range_succ]
      rcases k.eq_zero_or_pos with rfl | hk'
      · simp
      · rw [ih hk' (Nat.le_of_succ_le hkn)]
        have h0k := (hstep 0 hn).trans_le (hs.mono hk' (Nat.le_of_succ_le hkn))
        exact hQ.paste h0k (hstep _ hkn) (hf.mono
          (Icc_subset_Icc (hs.mem (Nat.zero_le n)).1 (hs.mem hkn).2))
  simpa only [hs.start, hs.finish] using aux n hn le_rfl

theorem IsIntegral.cell_bound (hQ : IsIntegral μ Q) (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) {η : ℝ} (hη : ∀ x ∈ Icc a b, |f a - f x| ≤ η) :
    |μ a b * f a - Q f a b| ≤ μ a b * η := by
  have hl := hQ.monotone (f := fun _ => f a - η) hab continuousOn_const hf
    (fun x hx => sub_le_comm.mp (abs_sub_le_iff.mp (hη x hx)).1)
  have hu := hQ.monotone (g := fun _ => f a + η) hab hf continuousOn_const
    (fun x hx => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hη x hx)).2)
  rw [hQ.constant hab, mul_sub] at hl
  rw [hQ.constant hab, mul_add] at hu
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem IsIntegral.tendsto_sum (u : Weight) (hQ : IsIntegral u.mass Q)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n => cellSum u f n (node a b n)) atTop (𝓝 (Q f a b)) := by
  have hpos : 0 < u.mass a b :=
    intervalIntegral.integral_pos hab u.cont.continuousOn (fun x _ => (u.pos x).le)
      ⟨a, left_mem_Icc.mpr hab.le, u.pos a⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / 2 / u.mass a b
  have hη : 0 < η := div_pos (half_pos hε) hpos
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
  filter_upwards [eventually_gt_atTop 0, node_mesh a b δ hδ] with n hn hmesh
  let p := node a b n
  have hp : IsGrid a b n p := node_isGrid hab hn
  have hs (i : ℕ) (_ : i < n) : p i < p (i+1) := by
    rw [← sub_pos, node_step]
    exact div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
  have hsum : ∑ i ∈ Finset.range n, u.mass (p i) (p (i+1)) = u.mass a b := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := n)
      (fun i hi => hp.integrable u.cont.continuousOn hi)
    rw [hp.start, hp.finish] at h
    exact h
  rw [Real.dist_eq, ← hQ.sum_grid hf hp hn hs, cellSum, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun i => u.mass (p i) (p (i+1)) * η) ?_)) ?_
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    apply hQ.cell_bound (hs i hi') (hf.mono (hp.cell hi'))
    intro x hx
    rw [← Real.dist_eq]
    apply le_of_lt
    apply huc _ (hp.mem hi'.le) _ (hp.cell hi' hx)
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact lt_of_le_of_lt (sub_le_sub_right hx.2 _) (hmesh i hi')
  · rw [← Finset.sum_mul, hsum, show u.mass a b * η = ε / 2 from
      mul_div_cancel₀ _ hpos.ne']
    exact half_lt_self hε

theorem weighted_integral_laws (u : Weight) : IsIntegral u.mass u.integral where
  constant _ k := intervalIntegral.integral_mul_const k u.w
  monotone {a b f g} hab hf hg hfg :=
    intervalIntegral.integral_mono_on hab.le
      ((u.cont.continuousOn.mul hf).intervalIntegrable_of_Icc hab.le)
      ((u.cont.continuousOn.mul hg).intervalIntegrable_of_Icc hab.le)
      (fun x hx => mul_le_mul_of_nonneg_left (hfg x hx) (u.pos x).le)
  paste {a b c f} hab hbc hf := by
    have hc := u.cont.continuousOn.mul hf
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono (Icc_subset_Icc_right hbc.le)).intervalIntegrable_of_Icc hab.le)
      ((hc.mono (Icc_subset_Icc_left hab.le)).intervalIntegrable_of_Icc hbc.le)

theorem weighted_integral_unique (u : Weight) (hQ : IsIntegral u.mass Q)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) : Q f a b = u.integral f a b :=
  tendsto_nhds_unique (hQ.tendsto_sum u hab hf) (tendsto_cellSum hab u.cont.continuousOn hf
    (fun _ hn => node_isGrid hab hn) (node_mesh a b))

theorem ordinary_integral_unique (hQ : IsIntegral (fun r t => t - r) Q)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) : Q f a b = ∫ x in a..b, f x := by
  have hu : Weight.unit.mass = fun r t => t - r := by
    funext r t
    simp [Weight.mass, Weight.unit, smul_eq_mul]
  rw [← hu] at hQ
  simpa [Weight.integral, Weight.unit] using weighted_integral_unique Weight.unit hQ hab hf

variable {A B : Type*}

def decodeIntegral (α : Scale A) (β : Scale B) (T : (A → B) → A → A → B) : Operator :=
  fun g r t => β.symm (T (lift α β g) (α r) (α t))

theorem generated_integral_unique (α : Scale A) (β : Scale B)
    (T : (A → B) → A → A → B)
    (hT : IsIntegral (fun r t => t - r) (decodeIntegral α β T))
    {F : A → B} {r t : A} (hrt : lt α r t)
    (hc : ContinuousOn (coord α β F) (Icc (α.symm r) (α.symm t))) :
    T F r t = integral α β F r t := by
  apply β.symm.injective
  simpa [decodeIntegral, integral] using ordinary_integral_unique hT hrt hc

theorem generated_weighted_integral_unique (α : Scale A) (β : Scale B) (u : Weight)
    (T : (A → B) → A → A → B) (hT : IsIntegral u.mass (decodeIntegral α β T))
    {F : A → B} {r t : A} (hrt : lt α r t)
    (hc : ContinuousOn (coord α β F) (Icc (α.symm r) (α.symm t))) :
    T F r t = β (u.integral (coord α β F) (α.symm r) (α.symm t)) := by
  apply β.symm.injective
  simpa [decodeIntegral] using weighted_integral_unique u hT hrt hc

end Uniqueness

end GK.Partitions
