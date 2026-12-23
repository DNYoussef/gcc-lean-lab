import GrossmanKatz
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Volterra product integration

A coefficient A on [a,b] takes values in a real Banach algebra. Earlier factors
act first on column vectors, hence later factors multiply on the left. We construct
the propagator by the Peano–Baker series, then prove convergence of tagged
products of 1 + Δt • A(τ) on arbitrary grids. No commutativity hypothesis is needed.

The series and the finite products address different questions.
The series gives a solution starting at the identity. A bound by
the exponential series justifies integrating it term by term.
[BaakeSchlagel2025], Theorem 1, uses iterated integrals of the
coefficient norm for matrices. We bound the norm by a constant
on a compact interval and keep the factor given by the norm of one.

To see why fine products converge, compare one Euler step with the
increment of that solution. Existing error is amplified by at most
one plus the cell width times a coefficient bound. Each cell adds
its own error times its width. Exponential growth bounds the total.
[Slavik2007], Theorem 3.1.11, compares matrix products by common refinement.
See also Definition 5.2.1 and Theorems 5.2.3, 5.5.10 and 5.5.11 for the ordered
Banach algebra product, its series and commuting case. We use continuous
coefficients. A Lipschitz bound gives an explicit rate linear in mesh size.

References
* [Slavik2007] Antonin Slavik, "Product Integration, Its History and Applications", Matfyzpress, Prague,
  2007, ISBN:80-7378-006-2.
* [BaakeSchlagel2025] Michael Baake and Ulrike Schlagel, "The Peano-Baker series", arXiv revision 3,
  2025, arXiv:1011.1775v3.
-/

noncomputable section
open Filter Set Topology MeasureTheory
namespace GK.Volterra

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] {A Y : ℝ → E}
  {a b c : ℝ}

/-- The n-fold time-ordered integral, with most recent time outermost. -/
def term (A : ℝ → E) (a : ℝ) : ℕ → ℝ → E
  | 0 => fun _ => 1
  | n+1 => fun t => ∫ s in a..t, A s * term A a n s

/-- The propagator on [a,b]. See `hasProductIntegral` for its defining limit. -/
def productIntegral (A : ℝ → E) (a b : ℝ) := ∑' n, term A a n b

/-- The zeroth term is constant. At each induction step, the next term integrates a continuous product.
-/
theorem term_continuous (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) (n : ℕ) :
    ContinuousOn (term A a n) (Icc a b) := by
  -- The zeroth term is constant.
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    -- At the next order continuity of the previous term makes the integrand integrable on the interval.
    have hi : IntervalIntegrable (fun x => A x * term A a n x) volume a b :=
      (hA.mul ih).intervalIntegrable_of_Icc hab
    simpa only [term, uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc

/-- Factorial bound, valid even when the norm of one is not one. -/
theorem norm_term_le {K : ℝ} (hK : 0 ≤ K) (hA : ∀ x ∈ Icc a b, ‖A x‖ ≤ K)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖term A a n t‖ ≤ ‖(1:E)‖ * ((K * (t-a))^n / (n.factorial:ℝ)) := by
  -- Keep the endpoint variable free since each recursive integral uses all earlier endpoints.
  induction n generalizing t with
  | zero => simp [term]
  | succ n ih =>
    -- Collect the constant factors in the scalar majorant of the next integrand.
    let C := K * ‖(1:E)‖ * K^n / (n.factorial:ℝ)
    have hc : Continuous (fun s : ℝ => C * (s-a)^n) := by fun_prop
    -- Integrating a power of elapsed time raises the exponent and supplies the next factorial factor.
    have hi : (∫ s in a..t, C * (s-a)^n) =
        ‖(1:E)‖ * ((K * (t-a))^(n+1) / ((n+1).factorial:ℝ)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun s => s^n) a, sub_self, integral_pow,
        zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, mul_pow, pow_succ K]
      -- Expand the coefficient. The factors of K combine to the next power.
      dsimp [C]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [term]
    -- The integral norm is bounded by the integral of that continuous scalar majorant.
    apply le_trans (intervalIntegral.norm_integral_le_abs_of_norm_le _
      (hc.intervalIntegrable a t))
    -- Its value is nonnegative because the time is no earlier than a.
    · rw [hi, abs_of_nonneg (by have := sub_nonneg.mpr ht.1; positivity)]
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      -- Every integration point stays in the interval of the coefficient bound.
      rw [uIoc_of_le ht.1] at hs
      have hm : s ∈ Icc a b := ⟨hs.1.le, hs.2.trans ht.2⟩
      -- Submultiplicativity bounds a product by the product of norms. Apply the inductive bound there.
      apply le_trans (norm_mul_le _ _)
      apply le_trans (mul_le_mul (hA s hm) (ih hm) (norm_nonneg _) hK)
      dsimp [C]
      apply le_of_eq
      rw [mul_pow]
      ring

/-- The exponential series at the full interval length bounds the terms uniformly in the endpoint. -/
theorem summable_majorant (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ x ∈ Icc a b, ‖term A a n x‖ ≤ u n := by
  -- Continuity on the compact interval supplies a finite norm bound.
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hk := (norm_nonneg _).trans (hK a (left_mem_Icc.mpr hab))
  -- Use the exponential series with the norm of the identity kept outside.
  refine ⟨_, (Real.summable_pow_div_factorial (K * (b-a))).mul_left ‖(1:E)‖, ?_⟩
  intro n x hx
  refine (norm_term_le hk hK n hx).trans ?_
  -- Replacing elapsed time by the entire nonnegative length can only increase each power.
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (mul_nonneg hk (sub_nonneg.mpr hx.1))
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 _) hk) n

variable [CompleteSpace E]

/-- The summable uniform bound makes the series of continuous terms continuous. -/
theorem continuous_productIntegral (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) :
    ContinuousOn (productIntegral A a) (Icc a b) := by
  obtain ⟨u, hu, h⟩ := summable_majorant hab hA
  exact continuousOn_tsum (term_continuous hab hA) hu h

/-- In a complete algebra the scalar bound implies convergence at the final endpoint. -/
theorem summable_term (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) :
    Summable (fun n => term A a n b) := by
  obtain ⟨u, hu, h⟩ := summable_majorant hab hA
  exact Summable.of_norm_bounded (g := u) hu (fun n => h n b (right_mem_Icc.mpr hab))

/-- The Peano–Baker sum satisfies the Volterra integral equation. -/
theorem integral_equation (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) :
    productIntegral A a b = 1 + ∫ t in a..b, A t * productIntegral A a t := by
  -- Bound the coefficient separately so multiplication preserves the summable majorant.
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hk := (norm_nonneg _).trans (hK a (left_mem_Icc.mpr hab))
  obtain ⟨u, hu, h⟩ := summable_majorant hab hA
  -- The tail consists of integrals. Interchange summation and integration by dominated convergence.
  have hs : HasSum (fun n => term A a (n+1) b)
      (∫ t in a..b, A t * productIntegral A a t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun n t => A t * term A a n t) (fun n _ => K * u n) ?_ ?_
      (ae_of_all _ (fun _ _ => hu.mul_left K)) intervalIntegrable_const ?_
    · intro n
      -- Continuity on the closed interval gives the required measurability on its half-open part.
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_uIoc
      rw [uIoc_of_le hab]
      exact (hA.mul (term_continuous hab hA n)).mono Ioc_subset_Icc_self
    · intro n
      -- Bound each integrand by the coefficient bound times the corresponding scalar majorant.
      filter_upwards with x hx
      rw [uIoc_of_le hab] at hx
      have hm := Ioc_subset_Icc_self hx
      exact (norm_mul_le _ _).trans (mul_le_mul (hK x hm) (h n x hm) (norm_nonneg _) hk)
    · filter_upwards with x hx
      rw [uIoc_of_le hab] at hx
      -- At each endpoint the series already converges, so multiplication on the left preserves the sum.
      have ht := summable_term hx.1.le (hA.mono (Icc_subset_Icc_right hx.2))
      exact ht.hasSum.mul_left (A x)
  -- The omitted term of order zero is the identity.
  exact ((summable_term hab hA).tsum_eq_zero_add).trans (congrArg (1 + ·) hs.tsum_eq)

/-- Over a zero-length interval the integral term disappears and the propagator is one. -/
@[simp] theorem productIntegral_self (A : ℝ → E) (a : ℝ) :
    productIntegral A a a = 1 := by
  rw [integral_equation le_rfl (by simp [Icc_self])]
  simp

/-- The associated linear evolution acts on the left. -/
structure IsSolution (A : ℝ → E) (a b : ℝ) (Y : ℝ → E) : Prop where
  cont : ContinuousOn Y (Icc a b)
  deriv : ∀ t ∈ Ioo a b, HasDerivAt Y (A t * Y t) t

/-- The series solves the differential equation by differentiating its integral equation in the
    interior. -/
theorem solves (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) :
    IsSolution A a b (productIntegral A a) := by
  have hY := continuous_productIntegral hab hA
  refine ⟨hY, ?_⟩
  intro t ht
  -- The integrand is continuous because both the coefficient and the series sum are.
  have hc := hA.mul hY
  -- Use the fundamental theorem of calculus at an interior endpoint.
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hc.continuousAt (Icc_mem_nhds ht.1 ht.2))
  -- The primitive plus one agrees with the series nearby, where the integral equation applies.
  apply (hd.const_add 1).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
  exact integral_equation hu.1 (hA.mono (Icc_subset_Icc_right hu.2))

/-- The fundamental theorem of calculus expresses the change of any solution as the integral of its
    derivative. -/
theorem IsSolution.increment (hY : IsSolution A a b Y) (hA : ContinuousOn A (Icc a b))
    {p q : ℝ} (hap : a ≤ p) (hpq : p ≤ q) (hqb : q ≤ b) :
    (∫ t in p..q, A t * Y t) = Y q - Y p :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
    (hY.cont.mono (Icc_subset_Icc hap hqb))
    (fun t ht => hY.deriv t (Ioo_subset_Ioo hap hqb ht))
    (((hA.mul hY.cont).mono (Icc_subset_Icc hap hqb)).intervalIntegrable_of_Icc hpq)

/-! ## Tagged products and the discretization estimate -/

/-- The first n factors, applied in increasing index order. -/
def ordered {R : Type*} [Monoid R] (F : ℕ → R) : ℕ → R
  | 0 => 1
  | n+1 => F n * ordered F n

/-- Split an ordered product after m steps. The later block multiplies on the left. -/
theorem ordered_append {R : Type*} [Monoid R] (F : ℕ → R) (m n : ℕ) :
    ordered F (m+n) = ordered (fun i => F (m+i)) n * ordered F m := by
  -- Append one late factor at a time. Only associativity is needed.
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    rw [← Nat.add_assoc, ordered, ih, ordered, mul_assoc]

/-- Tags, one in each closed cell. -/
def IsTagged (s τ : ℕ → ℝ) (n : ℕ) : Prop := ∀ i < n, τ i ∈ Icc (s i) (s (i+1))

/-- Euler product for the coefficient A and a tagged grid. -/
def euler (A : ℝ → E) (s τ : ℕ → ℝ) (n : ℕ) : E :=
  ordered (fun i => 1 + (s (i+1) - s i) • A (τ i)) n

omit [CompleteSpace E] in
/-- An extra Euler step multiplies the previous product on the left by the next tagged factor. -/
theorem euler_succ (A : ℝ → E) (s τ : ℕ → ℝ) (n : ℕ) :
    euler A s τ (n+1) = (1 + (s (n+1) - s n) • A (τ n)) * euler A s τ n := rfl

/-- One step combines amplified incoming error and an integrated defect from freezing the coefficient
    and state. -/
private theorem one_step {p q τ K η : ℝ} (X : E) (hY : IsSolution A a b Y)
    (hA : ContinuousOn A (Icc a b)) (hp : a ≤ p) (hpq : p ≤ q) (hq : q ≤ b)
    (hK : ‖A τ‖ ≤ K) (hη : ∀ t ∈ Icc p q, ‖A τ * Y p - A t * Y t‖ ≤ η) :
    ‖(1 + (q-p) • A τ) * X - Y q‖ ≤ (1 + (q-p)*K) * ‖X-Y p‖ + η * (q-p) := by
  have hd := sub_nonneg.mpr hpq
  -- The exact derivative is integrable on the cell.
  have hi : IntervalIntegrable (fun t => A t * Y t) volume p q :=
    ((hA.mul hY.cont).mono (Icc_subset_Icc hp hq)).intervalIntegrable_of_Icc hpq
  have hlocal : ‖(q-p) • (A τ * Y p) - (Y q - Y p)‖ ≤ η * (q-p) := by
    -- Compare the true increment to the integral of the frozen derivative.
    rw [← hY.increment hA hp hpq hq, ← intervalIntegral.integral_const,
      ← intervalIntegral.integral_sub intervalIntegrable_const hi,
      ← abs_of_nonneg hd]
    -- The cellwise error bound integrates to at most the given tolerance times the cell width.
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
      hη x (Ioc_subset_Icc_self (uIoc_of_le hpq ▸ hx))
  -- Split the error at the Euler step starting from the exact left endpoint.
  have hstep : (1 + (q-p) • A τ) * X - Y q =
      (X - Y p + (q-p) • (A τ * (X-Y p))) +
        ((q-p) • (A τ * Y p) - (Y q - Y p)) := by
    rw [add_mul, one_mul, smul_mul_assoc, mul_sub, smul_sub]
    abel
  rw [hstep]
  -- Use the triangle inequality and the bound on multiplication by the sampled coefficient.
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) hlocal)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd, add_mul, one_mul, mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))) hd)

/-- An exponential envelope propagates the previous error while absorbing the new contribution. -/
private theorem growth {u d K η : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) (hk : 0 ≤ K)
    (hη : 0 ≤ η) :
    (1 + d*K) * (η*u * Real.exp (K*u)) + η*d ≤ η*(u+d)*Real.exp (K*(u+d)) := by
  -- The exponential lies above its tangent at zero, so it dominates the amplification factor.
  have he : 1 + d*K ≤ Real.exp (K*d) := by linarith [Real.add_one_le_exp (K*d)]
  have h₁ : 1 ≤ Real.exp (K*(u+d)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hk (add_nonneg hu hd))
  -- It also dominates one because time and the coefficient bound are nonnegative.
  refine (add_le_add (mul_le_mul_of_nonneg_right he (by positivity))
    (le_mul_of_one_le_right (show 0 ≤ η*d by positivity) h₁)).trans_eq ?_
  -- Multiplying exponentials adds the two elapsed times.
  rw [mul_add K, Real.exp_add]
  ring

/-- Global endpoint error controlled by an oscillation bound on each cell. -/
theorem euler_error {K η : ℝ} (hY : IsSolution A a b Y) (hA : ContinuousOn A (Icc a b))
    {n : ℕ} {s τ : ℕ → ℝ} (hs : Partitions.IsGrid a b n s) (ht : IsTagged s τ n)
    (hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ K) (hη : 0 ≤ η)
    (hcell : ∀ i < n, ∀ t ∈ Icc (s i) (s (i+1)), ‖A (τ i) * Y (s i) - A t * Y t‖ ≤ η) :
    ‖euler A s τ n * Y a - Y b‖ ≤ η * (b-a) * Real.exp (K*(b-a)) := by
  have hk := (norm_nonneg _).trans (hK _ (hs.mem (Nat.zero_le n)))
  -- Prove the estimate at every node, starting with zero error for the empty product.
  have hi (i : ℕ) (hin : i ≤ n) :
      ‖euler A s τ i * Y a - Y (s i)‖ ≤
        η * (s i-a) * Real.exp (K*(s i-a)) := by
    induction i with
    | zero => simp [euler, ordered, hs.start]
    | succ i ih =>
      -- Monotonicity places the next cell after the start and gives a nonnegative width.
      have hh := hs.mono (Nat.le_succ i) hin
      have hh' := (hs.mem (Nat.le_of_succ_le hin)).1
      rw [euler_succ, mul_assoc]
      -- Use the single-step estimate at the state produced by the preceding factors.
      refine (one_step _ hY hA hh' hh (hs.mem hin).2 (hK _ (hs.cell hin (ht i hin)))
        (hcell i hin)).trans ?_
      have hd := sub_nonneg.mpr hh
      -- Its multiplier is nonnegative, so insert the preceding bound and extend the exponential
      -- envelope.
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hin))
        (by positivity)) le_rfl).trans ?_
      simpa only [show s i - a + (s (i+1)-s i) = s (i+1)-a by ring] using
        growth (sub_nonneg.mpr hh') hd hk hη
  -- At the last node the elapsed time is the interval length.
  simpa only [hs.finish] using hi n le_rfl

/-- The epsilon-delta definition ranges over all finite partitions and all legal tags. -/
def HasProductIntegral (A : ℝ → E) (a b : ℝ) (L : E) : Prop :=
  a ≤ b ∧ ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ n s τ,
    Partitions.IsGrid a b n s → IsTagged s τ n →
    (∀ i < n, s (i+1) - s i < δ) → ‖euler A s τ n - L‖ < ε

/-- Fine tagged products transport the initial value of any solution close to its endpoint, uniformly in
    the tags. -/
theorem IsSolution.fine_products (hY : IsSolution A a b Y) (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ n s τ, Partitions.IsGrid a b n s → IsTagged s τ n →
      (∀ i < n, s (i+1) - s i < δ) → ‖euler A s τ n * Y a - Y b‖ < ε := by
  -- Compute the amplification over the entire interval.
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let M := (b-a) * Real.exp (K*(b-a))
  have hM : 0 ≤ M := mul_nonneg (sub_nonneg.mpr hab) (Real.exp_pos _).le
  -- Add one in the denominator to get a strict tolerance even for a zero-length interval.
  let η := ε / (M + 1)
  have hη : 0 < η := by unfold η; positivity
  -- The coefficient and state may be sampled at different times. Use continuity on the product of two
  -- intervals.
  have hf : ContinuousOn (fun z : ℝ × ℝ => A z.1 * Y z.2) (Icc a b ×ˢ Icc a b) :=
    (hA.comp continuousOn_fst (fun _ hx => hx.1)).mul
      (hY.cont.comp continuousOn_snd (fun _ hx => hx.2))
  -- Compactness gives one tolerance for every such pair of times.
  obtain ⟨δ,hδ,hfδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf) η hη
  refine ⟨δ, hδ, ?_⟩
  intro n s τ hs ht hm
  -- Apply the global estimate with this cell tolerance.
  refine lt_of_le_of_lt (euler_error hY hA hs ht hK hη.le ?_) ?_
  · intro i hi t hx
    have hy := hs.cell hi hx
    rw [← dist_eq_norm]
    apply le_of_lt
    -- Each of the two times lies within one mesh width of the integration point.
    apply hfδ (τ i,s i) ⟨hs.cell hi (ht i hi), hs.mem hi.le⟩ (t,t) ⟨hy,hy⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp only
    have h := ht i hi
    -- Both distances are small in either order, so their maximum is small.
    exact max_lt (abs_lt.mpr ⟨by linarith [h.1,hx.2,hm i hi],
      by linarith [h.2,hx.1,hm i hi]⟩)
      (abs_lt.mpr ⟨by linarith [hx.2,hm i hi], by linarith [hx.1]⟩)
  · rw [mul_assoc]
    change η * M < ε
    -- Multiplying the local tolerance by M leaves one positive tolerance to spare.
    have he : η * (M+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith

/-- Existence for continuous coefficients in a possibly noncommutative Banach algebra. -/
theorem hasProductIntegral (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) :
    HasProductIntegral A a b (productIntegral A a b) := by
  -- Apply the previous estimate to the series solution, whose starting value is one.
  refine ⟨hab, fun ε he => ?_⟩
  simpa only [productIntegral_self, mul_one] using
    (solves hab hA).fine_products hab hA he

/-! ## Limits, uniqueness and concatenation -/

omit [CompleteSpace E] in
/-- Along tagged grids of vanishing mesh the defining uniform estimate gives convergence. -/
theorem HasProductIntegral.tendsto {L : E} (h : HasProductIntegral A a b L)
    {S T : ℕ → ℕ → ℝ} (hs : ∀ n > 0, Partitions.IsGrid a b n (S n))
    (ht : ∀ n > 0, IsTagged (S n) (T n) n) (hm : Partitions.VanishingMesh S) :
    Tendsto (fun n => euler A (S n) (T n) n) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  -- Obtain a single mesh threshold and pass to positive indices whose cells all meet it.
  obtain ⟨δ, hδ, hsmall⟩ := h.2 ε he
  filter_upwards [eventually_gt_atTop 0, hm δ hδ] with n hn hmesh
  rw [dist_eq_norm]
  exact hsmall n _ _ (hs n hn) (ht n hn) hmesh

/-- The equally spaced nodes form a grid also when both endpoints coincide. -/
private theorem grid (hab : a ≤ b) (n : ℕ) (hn : 0 < n) :
    Partitions.IsGrid a b n (Partitions.node a b n) := by
  -- With equal endpoints all nodes coincide. Otherwise use the strictly ordered interval construction.
  rcases hab.eq_or_lt with he | he
  · subst b
    refine ⟨Partitions.node_zero, Partitions.node_end hn, ?_⟩
    intro i j _ _
    simp [Partitions.node]
  · exact Partitions.node_isGrid he hn

/-- The left endpoint is a legal tag by monotonicity of the nodes. -/
private theorem tagged (hab : a ≤ b) (n : ℕ) (hn : 0 < n) :
    IsTagged (Partitions.node a b n) (Partitions.node a b n) n :=
  fun i hi => ⟨le_rfl, (grid hab n hn).mono (Nat.le_succ i) hi⟩

/-- Ordinary left endpoint products on the GK equal-spacing grid. -/
def leftProduct (A : ℝ → E) (a b : ℝ) (n : ℕ) : E :=
  euler A (Partitions.node a b n) (Partitions.node a b n) n

omit [CompleteSpace E] in
/-- Choose uniform grids and left endpoints in the general convergence test. -/
theorem HasProductIntegral.left_limit {L : E} (h : HasProductIntegral A a b L) :
    Tendsto (leftProduct A a b) atTop (𝓝 L) :=
  h.tendsto (grid h.1) (tagged h.1) (Partitions.node_mesh a b)

omit [CompleteSpace E] in
/-- A single sequence of left products cannot have two distinct limits. -/
theorem HasProductIntegral.unique {L M : E} (h : HasProductIntegral A a b L)
    (k : HasProductIntegral A a b M) : L = M :=
  tendsto_nhds_unique h.left_limit k.left_limit

/-- For continuous coefficients the series sum is exactly the value certified by the tagged product
    test. -/
theorem hasProductIntegral_iff (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) {L : E} :
    HasProductIntegral A a b L ↔ productIntegral A a b = L :=
  ⟨(hasProductIntegral hab hA).unique, fun h => h ▸ hasProductIntegral hab hA⟩

/-- Every solution at the endpoint is the ordered propagator times its initial state. -/
theorem IsSolution.endpoint (hY : IsSolution A a b Y) (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) : productIntegral A a b * Y a = Y b := by
  -- The left products applied to the initial state already converge to the left side.
  apply tendsto_nhds_unique ((hasProductIntegral hab hA).left_limit.mul_const (Y a))
  rw [Metric.tendsto_nhds]
  intro ε he
  -- The same products approach the true endpoint by the uniform estimate for solutions.
  obtain ⟨δ,hδ,hsmall⟩ := hY.fine_products hab hA he
  filter_upwards [eventually_gt_atTop 0, Partitions.node_mesh a b δ hδ] with n hn hm
  rw [dist_eq_norm]
  exact hsmall n _ _ (grid hab n hn) (tagged hab n hn) hm

omit [CompleteSpace E] in
/-- Restriction preserves both closed-interval continuity and the differential equation in the interior.
-/
theorem IsSolution.restrict (hY : IsSolution A a b Y) {p q : ℝ}
    (hp : a ≤ p) (hq : q ≤ b) : IsSolution A p q Y :=
  ⟨hY.cont.mono (Icc_subset_Icc hp hq), fun t ht => hY.deriv t (Ioo_subset_Ioo hp hq ht)⟩

omit [CompleteSpace E] in
/-- A fixed multiplier on the right passes through the equation because the coefficient acts on the
    left. -/
theorem IsSolution.mul_right (hY : IsSolution A a b Y) (X : E) :
    IsSolution A a b (fun t => Y t * X) := by
  refine ⟨hY.cont.mul continuousOn_const, fun t ht => ?_⟩
  simpa only [mul_assoc] using (hY.deriv t ht).mul_const X

/-- Solutions with the same starting value coincide by the endpoint formula on each shorter interval. -/
theorem IsSolution.unique {Z : ℝ → E} (hY : IsSolution A a b Y) (hZ : IsSolution A a b Z)
    (hA : ContinuousOn A (Icc a b)) (h0 : Y a = Z a) : EqOn Y Z (Icc a b) := by
  intro t ht
  have hAt := hA.mono (Icc_subset_Icc_right ht.2)
  rw [← (hY.restrict le_rfl ht.2).endpoint ht.1 hAt,
      ← (hZ.restrict le_rfl ht.2).endpoint ht.1 hAt, h0]

/-- Chronological concatenation. The later interval always acts on the left. -/
theorem adjacent (hab : a ≤ b) (hbc : b ≤ c) (hA : ContinuousOn A (Icc a c)) :
    productIntegral A b c * productIntegral A a b = productIntegral A a c :=
  ((solves (hab.trans hbc) hA).restrict hab le_rfl).endpoint hbc
    (hA.mono (Icc_subset_Icc_left hab))

/-- Reverse the time parameter and the sign of the generator together. -/
def backward (A : ℝ → E) (a b t : ℝ) := -A (a+b-t)

omit [CompleteSpace E] [NormedAlgebra ℝ E] in
/-- Reflection preserves the interval. Composing with it and changing sign preserves continuity. -/
theorem continuous_backward (hA : ContinuousOn A (Icc a b)) :
    ContinuousOn (backward A a b) (Icc a b) :=
  (hA.comp (show ContinuousOn (fun t => a+b-t) (Icc a b) by fun_prop)
    (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)).neg

/-- The propagator for the time-reversed negative coefficient is a right inverse. -/
theorem mul_backward (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) :
    productIntegral A a b * productIntegral (backward A a b) a b = 1 := by
  -- Construct the backward solution with initial value one.
  let X := productIntegral (backward A a b) a
  have hX : IsSolution (backward A a b) a b X := solves hab (continuous_backward hA)
  -- Reflect the time variable again to obtain a forward solution.
  have hY : IsSolution A a b (fun t => X (a+b-t)) := by
    refine ⟨hX.cont.comp (show ContinuousOn (fun t => a+b-t) (Icc a b) by fun_prop)
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩), ?_⟩
    intro t ht
    -- The reflection preserves the interior and its derivative cancels the negative sign.
    have ht' : a+b-t ∈ Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h := (hX.deriv _ ht').scomp t ((hasDerivAt_id' t).const_sub (a+b))
    simpa [backward, Function.comp_def] using h
  -- The reflected solution starts at the backward endpoint and ends at one.
  simpa [X] using hY.endpoint hab hA

/-- Apply the right inverse identity to the backward coefficient. Reversing twice gives the left
    inverse. -/
theorem backward_mul (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) :
    productIntegral (backward A a b) a b * productIntegral A a b = 1 := by
  have hi : backward (backward A a b) a b = A := by funext t; simp [backward]
  simpa only [hi] using mul_backward hab (continuous_backward hA)

/-- The backward propagator supplies both inverse identities, even without determinants. -/
theorem isUnit_productIntegral (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) :
    IsUnit (productIntegral A a b) :=
  ⟨⟨_, _, mul_backward hab hA, backward_mul hab hA⟩, rfl⟩

/-! ## Solvable coefficients -/

/-- Commuting with each integrand value implies commuting with the integral, by linearity on both sides.
-/
private theorem commute_integral {M : E} (hi : IntervalIntegrable A volume a b)
    (hc : ∀ s ∈ uIcc a b, Commute M (A s)) :
    Commute M (∫ s in a..b, A s) := by
  -- View multiplication on either side as a continuous linear map.
  let μ := ContinuousLinearMap.mul ℝ E
  change μ M (∫ s in a..b, A s) = μ.flip M (∫ s in a..b, A s)
  -- Pass the maps through the integral and use equality on the interval.
  rw [← (μ M).intervalIntegral_comp_comm hi, ← (μ.flip M).intervalIntegral_comp_comm hi]
  exact intervalIntegral.integral_congr (fun s hs => (hc s hs).eq)

/-- Pairwise commuting coefficients satisfy the ordinary exponential formula.
The proof differentiates the exponential at zero using commuting increments. -/
theorem commuting (hab : a ≤ b) (hA : ContinuousOn A (Icc a b))
    (hc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, Commute (A s) (A t)) :
    productIntegral A a b = NormedSpace.exp (∫ s in a..b, A s) := by
  letI : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℝ E
  -- Test the exponential of the ordinary primitive as a candidate solution.
  let J := fun x => ∫ s in a..x, A s
  let Y := fun t => NormedSpace.exp (J t)
  -- Every shorter primitive integrates over a subinterval where A is continuous.
  have hi (t : ℝ) (ht : t ∈ Icc a b) : IntervalIntegrable A volume a t :=
    (hA.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have sub (t : ℝ) (ht : t ∈ Icc a b) : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  -- The primitive is continuous, hence so is the candidate.
  have hj : ContinuousOn J (Icc a b) := by
    simpa only [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval'
      (hi b (right_mem_Icc.mpr hab)) left_mem_uIcc
  have hs : IsSolution A a b Y := by
    refine ⟨NormedSpace.exp_continuous.comp_continuousOn hj, ?_⟩
    intro t ht
    have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
    -- Its inner derivative at an interior point is the current coefficient.
    have hJ : HasDerivAt J (A t) t := intervalIntegral.integral_hasDerivAt_right
      (hi _ ht') ((hA.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hA.continuousAt (Icc_mem_nhds ht.1 ht.2))
    -- Differentiate the exponential of an increment at zero, where its derivative is the identity.
    have h0 : HasFDerivAt (NormedSpace.exp) (1 : E →L[ℝ] E) (J t - J t) := by
      rw [sub_self]
      exact hasFDerivAt_exp_zero
    -- Multiply on the right by the fixed exponential at the base point.
    apply ((h0.comp_hasDerivAt t (hJ.sub_const (J t))).mul_const (Y t)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
    -- Commutation passes through both integrations, so nearby primitive values commute with the fixed
    -- one.
    have hcomm : Commute (J u) (J t) := by
      apply commute_integral (hi _ ht')
      intro s hs'
      exact (commute_integral (hi _ hu)
        (fun x hx => hc s (sub _ ht' hs') x (sub _ hu hx))).symm
    -- The exponential addition law for commuting elements recovers the candidate near the base point.
    change NormedSpace.exp (J u) = NormedSpace.exp (J u - J t) * NormedSpace.exp (J t)
    rw [← NormedSpace.exp_add_of_commute (hcomm.sub_left (Commute.refl _)), sub_add_cancel]
  -- Apply the solution endpoint formula, using the identity initial value.
  simpa [Y, J] using hs.endpoint hab hA

/-- A varying scalar rate along a fixed algebra element still integrates exactly. -/
theorem ray (M : E) {f : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    productIntegral (fun t => f t • M) a b =
      NormedSpace.exp ((∫ s in a..b, f s) • M) := by
  rw [commuting hab (hf.smul continuousOn_const), intervalIntegral.integral_smul_const]
  exact fun s _ t _ => ((Commute.refl M).smul_left (f s)).smul_right (f t)

/-- Constant coefficient formula for arbitrary real Banach algebras. -/
theorem constant (M : E) (hab : a ≤ b) :
    productIntegral (fun _ => M) a b = NormedSpace.exp ((b-a) • M) := by
  rw [commuting hab continuousOn_const (fun _ _ _ _ => Commute.refl _),
    intervalIntegral.integral_const]

/-- Standard Euler approximation of the exponential, including matrix exponentials. -/
theorem euler_exp (M : E) :
    Tendsto (fun n : ℕ => (1 + (1/(n:ℝ)) • M)^n) atTop (𝓝 (NormedSpace.exp M)) := by
  -- On an equally spaced unit grid the constant factor is the same at every step.
  have heq (n i : ℕ) :
      euler (fun _ => M) (Partitions.node 0 1 n) (Partitions.node 0 1 n) i =
        (1 + (1/(n:ℝ)) • M)^i := by
    induction i with
    | zero => simp [euler, ordered]
    -- Appending that factor raises its power by one.
    | succ i ih => rw [euler_succ, ih, Partitions.node_step, sub_zero, pow_succ']
  -- Take the left-product limit and identify it by the constant coefficient formula.
  have h := (hasProductIntegral (A := fun _ => M) zero_le_one continuousOn_const).left_limit
  rw [show leftProduct (fun _ => M) 0 1 = (fun n : ℕ => (1 + (1/(n:ℝ)) • M)^n) from
    funext (fun n => heq n n)] at h
  simpa only [constant M zero_le_one, sub_zero, one_smul] using h

/-- Linear endpoint expression when the constant coefficient squares to zero. -/
theorem square_zero {M : E} (hm : M*M = 0) (hab : a ≤ b) :
    productIntegral (fun _ => M) a b = 1 + (b-a) • M := by
  -- Try the linear function starting at one.
  let Y := fun t => 1 + (t-a) • M
  have hs : IsSolution (fun _ => M) a b Y := by
    refine ⟨by unfold Y; fun_prop, ?_⟩
    intro t _
    -- Its derivative is M. Multiplying the candidate by M gives the same result since its quadratic
    -- term vanishes.
    simpa [Y, mul_add, mul_smul_comm, hm] using
      (((hasDerivAt_id' t).sub_const a).smul_const M).const_add 1
  simpa [Y] using hs.endpoint hab continuousOn_const

/-- Each real coefficient is a real multiple of one. The product integral therefore
    equals the exponential of the ordinary integral. -/
theorem scalar {f : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    productIntegral f a b = Real.exp (∫ s in a..b, f s) := by
  simpa only [smul_eq_mul, mul_one, Real.exp_eq_exp_ℝ] using ray (1:ℝ) hab hf

/-- The Volterra coefficient is the logarithm of the positive GK integrand. -/
theorem scalar_log {f : ℝ → Pos} (hab : a ≤ b) (hf : ContOn classical geometric f a b) :
    productIntegral (fun t => Real.log (f t).val) a b =
      (integral classical geometric f a b).val := by
  change ContinuousOn (fun t => Real.log (f t).val) (uIcc a b) at hf
  rw [uIcc_of_le hab] at hf
  exact scalar hab hf

omit [CompleteSpace E] in
/-- A reusable exponential growth bound for the exact propagator. -/
theorem norm_productIntegral_le {K : ℝ} (hab : a ≤ b)
    (hA : ∀ x ∈ Icc a b, ‖A x‖ ≤ K) :
    ‖productIntegral A a b‖ ≤ ‖(1:E)‖ * Real.exp (K * (b-a)) := by
  -- Evaluate the scalar exponential bound at the final time.
  have hK := (norm_nonneg _).trans (hA a (left_mem_Icc.mpr hab))
  have hd := (NormedSpace.expSeries_div_hasSum_exp (K * (b-a))).mul_left ‖(1:E)‖
  have h (n : ℕ) := norm_term_le hK hA n (right_mem_Icc.mpr hab)
  -- The term norms have summable majorants. Bound the norm of the series by their sum.
  have hs := Summable.of_nonneg_of_le (fun n => norm_nonneg _) h hd.summable
  rw [Real.exp_eq_exp_ℝ, ← hd.tsum_eq]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum h hd.summable)

/-- An explicit first-order estimate for any tagged grid of mesh at most δ.
Only coefficient bounds enter on the right, so the estimate can be used
without knowing the solution. -/
theorem euler_error_lipschitz (hab : a ≤ b) (hA : ContinuousOn A (Icc a b))
    {K L δ : ℝ} (hK : ∀ t ∈ Icc a b, ‖A t‖ ≤ K)
    (hL : 0 ≤ L) (hlip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖A s - A t‖ ≤ L * |s-t|)
    {n : ℕ} {s τ : ℕ → ℝ} (hs : Partitions.IsGrid a b n s) (ht : IsTagged s τ n)
    (hd : 0 ≤ δ) (hm : ∀ i < n, s (i+1) - s i ≤ δ) :
    ‖euler A s τ n - productIntegral A a b‖ ≤
      ((L + K^2) * ‖(1:E)‖ * Real.exp (2*K*(b-a)) * (b-a)) * δ := by
  -- Keep a single norm bound C for the exact solution at every intermediate time.
  let Y := productIntegral A a
  let C := ‖(1:E)‖ * Real.exp (K * (b-a))
  have hk := (norm_nonneg _).trans (hK _ (left_mem_Icc.mpr hab))
  have hc : 0 ≤ C := by unfold C; positivity
  have hY : IsSolution A a b Y := solves hab hA
  have hC (u : ℝ) (hu : u ∈ Icc a b) : ‖Y u‖ ≤ C := by
    -- Replace the shorter elapsed time by the full interval length in the exponential bound.
    apply (norm_productIntegral_le (A := A) hu.1 (fun t ht' =>
      hK t (Icc_subset_Icc_right hu.2 ht'))).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hu.2 a) hk)) (norm_nonneg _)
  -- Compare a frozen Euler derivative to the true derivative anywhere on the cell.
  have hstep (i : ℕ) (hi : i < n) (t : ℝ) (hx : t ∈ Icc (s i) (s (i+1))) :
      ‖A (τ i) * Y (s i) - A t * Y t‖ ≤ (L + K^2) * C * δ := by
    have hsi := hs.mem hi.le
    have htx := hs.cell hi hx
    -- Integrate the true derivative over the partial cell to bound the state change.
    have hinc : ‖Y (s i) - Y t‖ ≤ K * C * δ := by
      rw [norm_sub_rev, ← hY.increment hA hsi.1 hx.1 htx.2]
      refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := K*C) ?_) ?_
      · intro u hu
        have hu' := Icc_subset_Icc hsi.1 htx.2 (Ioc_subset_Icc_self (uIoc_of_le hx.1 ▸ hu))
        -- The two factors have norms at most K and C, and the partial length is at most the mesh.
        exact (norm_mul_le _ _).trans (mul_le_mul (hK u hu') (hC u hu') (norm_nonneg _) hk)
      · rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
        exact mul_le_mul_of_nonneg_left ((sub_le_sub_right hx.2 _).trans (hm i hi)) (by positivity)
    -- The coefficient change costs at most the Lipschitz constant times the mesh, whichever point is
    -- later.
    have hdif : ‖A (τ i) - A t‖ ≤ L * δ := by
      apply (hlip _ (hs.cell hi (ht i hi)) t htx).trans
      apply mul_le_mul_of_nonneg_left _ hL
      exact abs_le.mpr ⟨by linarith [(ht i hi).1, hx.2, hm i hi],
        by linarith [(ht i hi).2, hx.1, hm i hi]⟩
    -- Separate coefficient variation from state variation without interchanging either factor.
    rw [show A (τ i) * Y (s i) - A t * Y t =
        (A (τ i) - A t) * Y (s i) + A t * (Y (s i) - Y t) by rw [sub_mul, mul_sub]; abel]
    -- Their bounds contribute L and K squared after removing the common solution and mesh factors.
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul hdif (hC _ hsi) (norm_nonneg _) (by positivity)))
      ((norm_mul_le _ _).trans (mul_le_mul (hK _ htx) hinc (norm_nonneg _) hk))).trans_eq ?_)
    ring
  -- Insert the cell bound into the global estimate. The initial state is one.
  have h := euler_error hY hA hs ht hK (by positivity) hstep
  simp only [Y, productIntegral_self, mul_one] at h
  refine h.trans_eq ?_
  -- One exponential comes from bounding the solution and the other from propagating errors.
  rw [show 2*K*(b-a) = K*(b-a) + K*(b-a) by ring, Real.exp_add]
  unfold C
  ring

/-! ## Matrix API

This section selects the row-sum operator norm locally. The resulting topology
is the usual matrix topology. To write a matrix-valued Bochner integral directly,
activate the same two instances in the section where it occurs.
-/

section Matrices
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ℝ → Matrix ι ι ℝ}

/-- Use the algebra product integral in the local matrix norm. -/
def matrixIntegral (B : ℝ → Matrix ι ι ℝ) (a b : ℝ) := productIntegral B a b

/-- Fine tagged matrix products converge on continuous coefficients, with later factors on the left. -/
theorem matrix_limit (hab : a ≤ b) (hB : ContinuousOn B (Icc a b))
    {S T : ℕ → ℕ → ℝ} (hs : ∀ n > 0, Partitions.IsGrid a b n (S n))
    (ht : ∀ n > 0, IsTagged (S n) (T n) n) (hm : Partitions.VanishingMesh S) :
    Tendsto (fun n => euler B (S n) (T n) n) atTop (𝓝 (matrixIntegral B a b)) :=
  (hasProductIntegral hab hB).tendsto hs ht hm

/-- Integrating a constant matrix gives the exponential of its elapsed-time multiple. -/
theorem matrix_constant (M : Matrix ι ι ℝ) (hab : a ≤ b) :
    matrixIntegral (fun _ => M) a b = NormedSpace.exp ((b-a) • M) :=
  constant M hab

/-- Pairwise commutation permits the ordinary exponential of the matrix integral. -/
theorem matrix_commuting (hab : a ≤ b) (hB : ContinuousOn B (Icc a b))
    (hc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, Commute (B s) (B t)) :
    matrixIntegral B a b = NormedSpace.exp (∫ s in a..b, B s) :=
  commuting hab hB hc

/-- Splitting a matrix evolution places the later propagator on the left. -/
theorem matrix_adjacent (hab : a ≤ b) (hbc : b ≤ c) (hB : ContinuousOn B (Icc a c)) :
    matrixIntegral B b c * matrixIntegral B a b = matrixIntegral B a c :=
  adjacent hab hbc hB

/-- The backward evolution is the usual matrix inverse because it supplies the inverse of a unit. -/
theorem matrix_inverse (hab : a ≤ b) (hB : ContinuousOn B (Icc a b)) :
    matrixIntegral (backward B a b) a b = (matrixIntegral B a b)⁻¹ := by
  unfold matrixIntegral
  -- Use the ring inverse, which agrees with matrix inversion here.
  rw [Matrix.nonsing_inv_eq_ringInverse]
  calc
    -- Insert the forward matrix times its inverse. Cancel the backward and forward factors on the left.
    _ = productIntegral (backward B a b) a b * 1 := (mul_one _).symm
    _ = productIntegral (backward B a b) a b *
        (productIntegral B a b * Ring.inverse (productIntegral B a b)) := by
      rw [Ring.mul_inverse_cancel _ (isUnit_productIntegral hab hB)]
    _ = _ := by rw [← mul_assoc, backward_mul hab hB, one_mul]

/-- Two nilpotent generators for planar shears. -/
def upper : Matrix (Fin 2) (Fin 2) ℝ := !![0,1; 0,0]
/-- The lower triangular generator moves the first coordinate into the second and squares to zero. -/
def lower : Matrix (Fin 2) (Fin 2) ℝ := !![0,0; 1,0]

/-- Reversing the order of two unit-time evolutions changes the result. -/
theorem matrix_noncommute :
    matrixIntegral (fun _ => upper) 0 1 * matrixIntegral (fun _ => lower) 0 1 ≠
      matrixIntegral (fun _ => lower) 0 1 * matrixIntegral (fun _ => upper) 0 1 := by
  -- Both generators square to zero, as seen by checking the four entries of each square.
  have hu : upper*upper = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [upper, Matrix.mul_apply, Fin.sum_univ_two]
  have hl : lower*lower = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [lower, Matrix.mul_apply, Fin.sum_univ_two]
  -- The linear formulas for the two unit-time propagators now apply.
  unfold matrixIntegral
  rw [square_zero hu zero_le_one, square_zero hl zero_le_one, sub_zero, one_smul, one_smul]
  intro h
  -- Their products differ at the top left entry, where only one ordering adds an extra one.
  have hh := congrArg (fun P : Matrix (Fin 2) (Fin 2) ℝ => P 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, lower, upper] at hh

end Matrices
end GK.Volterra
