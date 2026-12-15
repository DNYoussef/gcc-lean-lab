import GrossmanKatz.Base

/-!
# Geometry, centroids and least squares

Non-Newtonian Calculus §§10.2–10.5, Bigeometric Calculus and The First
Nonlinear System, chapters 6–8. Both axes have their own scale. Distances are
encoded on the second axis. Losses are the sums of *decoded* squared residuals.
Since the square root is strictly increasing on nonnegative reals, these give
the same strict comparisons as the generated distances.

The sample is indexed by any finite type. Repeated abscissas are allowed.
Two distinct abscissas suffice for uniqueness of the fitted curve.
-/

noncomputable section
open Finset
namespace GK.Fit

variable {A B ι : Type*} (α : Scale A) (β : Scale B)

section Geometry

/-- Use the complex plane as a Euclidean coordinate space. -/
def plane (p : A × B) : ℂ := ⟨α.symm p.1, β.symm p.2⟩

theorem plane_injective : Function.Injective (plane α β) := by
  intro p q h
  exact Prod.ext (α.symm.injective (congrArg Complex.re h))
    (β.symm.injective (congrArg Complex.im h))

def distance (p q : A × B) : B := β (dist (plane α β p) (plane α β q))

theorem distance_formula (p q : A × B) :
    distance α β p q = β (Real.sqrt ((α.symm p.1 - α.symm q.1)^2 +
      (β.symm p.2 - β.symm q.2)^2)) := by
  simp [distance, dist_eq_norm, Complex.norm_def, Complex.normSq_apply, plane, sq]

theorem distance_sq (p q : A × B) :
    (β.symm (distance α β p q))^2 =
      (α.symm p.1 - α.symm q.1)^2 + (β.symm p.2 - β.symm q.2)^2 := by
  rw [distance_formula, Equiv.symm_apply_apply, Real.sq_sqrt (by positivity)]

theorem distance_nonneg (p q : A × B) : 0 ≤ β.symm (distance α β p q) := by
  simp only [distance, Equiv.symm_apply_apply]
  exact dist_nonneg

theorem distance_eq_zero_iff (p q : A × B) :
    distance α β p q = β 0 ↔ p = q := by
  rw [distance, β.injective.eq_iff, dist_eq_zero, (plane_injective α β).eq_iff]

theorem distance_comm (p q : A × B) : distance α β p q = distance α β q p := by
  rw [distance, distance, dist_comm]

theorem distance_triangle (p q r : A × B) :
    β.symm (distance α β p r) ≤ β.symm (add β (distance α β p q) (distance α β q r)) := by
  simp only [distance, add, Equiv.symm_apply_apply]
  exact dist_triangle _ _ _

def translate (v p : A × B) : A × B := (add α p.1 v.1, add β p.2 v.2)

@[simp] theorem plane_translate (v p : A × B) :
    plane α β (translate α β v p) = plane α β p + plane α β v := by
  apply Complex.ext <;> simp [plane, translate, add]

theorem distance_translate (v p q : A × B) :
    distance α β (translate α β v p) (translate α β v q) = distance α β p q := by
  simp only [distance, plane_translate, dist_add_right]

/-- Three successive positions of a translated point are collinear in this geometry. -/
theorem translate_twice (v p : A × B) :
    let q := translate α β v p
    let r := translate α β v q
    add β (distance α β p q) (distance α β q r) = distance α β p r := by
  simp only [distance, add, plane_translate, dist_eq_norm, Equiv.symm_apply_apply]
  rw [show plane α β p - (plane α β p + plane α β v) = -plane α β v by abel,
      show plane α β p + plane α β v - (plane α β p + plane α β v + plane α β v)
        = -plane α β v by abel,
      show plane α β p - (plane α β p + plane α β v + plane α β v)
        = -(2 * plane α β v) by ring]
  simp [norm_mul]
  ring

/-- Point on the generated line of coordinate slope m through p. -/
def offset (p : A × B) (m t : ℝ) : A × B :=
  (α (α.symm p.1 + t), β (β.symm p.2 + m * t))

theorem offset_uniform (p : A × B) (m t : ℝ) :
    uniform α β m (β.symm p.2 - m * α.symm p.1) (offset α β p m t).1 =
      (offset α β p m t).2 := by
  simp only [uniform, lift, offset, Equiv.symm_apply_apply]
  congr 1
  ring

/-- Pythagoras for lines through p with negative reciprocal slopes in coordinates. -/
theorem pythagoras (p : A × B) {m n : ℝ} (h : m * n = -1) (s t : ℝ) :
    let q := offset α β p m s
    let r := offset α β p n t
    add β (mul β (distance α β p q) (distance α β p q))
      (mul β (distance α β p r) (distance α β p r)) =
      mul β (distance α β q r) (distance α β q r) := by
  simp only [add, mul, Equiv.symm_apply_apply, ← sq, distance_sq, offset]
  apply β.injective.eq_iff.mpr
  linear_combination (2 * s * t) * h

end Geometry

variable [Fintype ι]

section Center

def mean (z : ι → ℝ) : ℝ := (∑ i, z i) / Fintype.card ι

def center (z : ι → ℝ) (i : ι) : ℝ := z i - mean z

def spread (z : ι → ℝ) : ℝ := ∑ i, (center z i)^2

theorem spread_pos {z : ι → ℝ} (hz : ∃ i j, z i ≠ z j) : 0 < spread z := by
  obtain ⟨i, j, hij⟩ := hz
  apply sum_pos' (fun _ _ => sq_nonneg _)
  by_cases hi : z i = mean z
  · exact ⟨j, mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr (hi ▸ hij.symm))⟩
  · exact ⟨i, mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩

def centroid (x : ι → A) (y : ι → B) : A × B :=
  (α (mean (α.symm ∘ x)), β (mean (β.symm ∘ y)))

def scatter (x : ι → A) (y : ι → B) (p : A × B) : ℝ :=
  ∑ i, (β.symm (distance α β p (x i, y i)))^2

variable [Nonempty ι]

theorem mean_mul_card (z : ι → ℝ) : mean z * Fintype.card ι = ∑ i, z i :=
  div_mul_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne'

theorem sum_center (z : ι → ℝ) : ∑ i, center z i = 0 := by
  simp only [center, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_comm, mean_mul_card, sub_self]

theorem mean_shift (z : ι → ℝ) (t : ℝ) : mean (fun i => z i + t) = mean z + t := by
  apply mul_right_cancel₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := ι)) : 0 < (Fintype.card ι : ℝ)).ne'
  simp only [mean_mul_card, add_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  ring

theorem centroid_translate (x : ι → A) (y : ι → B) (v : A × B) :
    centroid α β (fun i => add α (x i) v.1) (fun i => add β (y i) v.2) =
      translate α β v (centroid α β x y) := by
  simp only [centroid, translate, add, Function.comp_def, Equiv.symm_apply_apply, mean_shift]

theorem sum_sq_shift (z : ι → ℝ) (t : ℝ) :
    ∑ i, (t - z i)^2 = (∑ i, (mean z - z i)^2) + Fintype.card ι * (t - mean z)^2 := by
  calc
    _ = ∑ i, ((mean z - z i)^2 + (t - mean z)^2 - (2 * (t - mean z)) * center z i) := by
      apply sum_congr rfl
      intro i _
      unfold center
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_center]
      simp [nsmul_eq_mul]

/-- The excess sum of squared distances equals the sample size times the
squared distance from the centroid. -/
theorem scatter_identity (x : ι → A) (y : ι → B) (p : A × B) :
    scatter α β x y p = scatter α β x y (centroid α β x y) +
      Fintype.card ι * (β.symm (distance α β p (centroid α β x y)))^2 := by
  simp only [scatter, distance_sq, sum_add_distrib, centroid, Equiv.symm_apply_apply]
  rw [show (∑ i, (α.symm p.1 - α.symm (x i))^2) =
        _ from sum_sq_shift (α.symm ∘ x) (α.symm p.1),
      show (∑ i, (β.symm p.2 - β.symm (y i))^2) =
        _ from sum_sq_shift (β.symm ∘ y) (β.symm p.2)]
  simp only [Function.comp_apply]
  ring

theorem centroid_strict_min (x : ι → A) (y : ι → B) {p : A × B}
    (h : p ≠ centroid α β x y) :
    scatter α β x y (centroid α β x y) < scatter α β x y p := by
  have hn : β.symm (distance α β p (centroid α β x y)) ≠ 0 := by
    intro he
    apply h
    rw [← distance_eq_zero_iff α β]
    exact β.symm_apply_eq.mp he
  rw [scatter_identity α β x y p]
  exact lt_add_of_pos_right _ (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (sq_pos_of_ne_zero hn))

end Center

section Regression

/-- Slope and intercept of the fitted straight line, in real coordinates.
The fit is unique when the sample has two distinct input coordinates. -/
def slope (x y : ι → ℝ) : ℝ := (∑ i, center x i * center y i) / spread x

def intercept (x y : ι → ℝ) : ℝ := mean y - slope x y * mean x

def residual (x y : ι → ℝ) (m c : ℝ) (i : ι) : ℝ := m * x i + c - y i

def sse (x y : ι → ℝ) (m c : ℝ) : ℝ := ∑ i, (residual x y m c i)^2

theorem residual_center (x y : ι → ℝ) (i : ι) :
    residual x y (slope x y) (intercept x y) i =
      slope x y * center x i - center y i := by
  unfold residual intercept center
  ring

theorem sum_residual [Nonempty ι] (x y : ι → ℝ) :
    ∑ i, residual x y (slope x y) (intercept x y) i = 0 := by
  simp only [residual_center, sum_sub_distrib, ← mul_sum, sum_center, mul_zero, sub_zero]

/-- Both normal equations, including the equation for the slope. -/
theorem normal_equations {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y : ι → ℝ) :
    (∑ i, residual x y (slope x y) (intercept x y) i) = 0 ∧
    (∑ i, x i * residual x y (slope x y) (intercept x y) i) = 0 := by
  letI : Nonempty ι := ⟨hx.choose⟩
  refine ⟨sum_residual x y, ?_⟩
  calc
    _ = ∑ i, ((slope x y * (center x i)^2 - center x i * center y i) +
        mean x * residual x y (slope x y) (intercept x y) i) := by
      apply sum_congr rfl
      intro i _
      rw [residual_center]
      unfold center
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_residual,
        mul_zero, add_zero]
      change slope x y * spread x - _ = 0
      rw [slope, div_mul_cancel₀ _ (spread_pos hx).ne', sub_self]

/-- Orthogonal decomposition of the loss at arbitrary trial coefficients. -/
theorem sse_identity {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y : ι → ℝ) (m c : ℝ) :
    sse x y m c = sse x y (slope x y) (intercept x y) +
      ∑ i, ((m - slope x y) * x i + (c - intercept x y))^2 := by
  obtain ⟨h₁, h₂⟩ := normal_equations hx y
  let r := residual x y (slope x y) (intercept x y)
  calc
    _ = ∑ i, ((r i)^2 + ((m - slope x y) * x i + (c - intercept x y))^2 +
        (2 * (m - slope x y)) * (x i * r i) + (2 * (c - intercept x y)) * r i) := by
      unfold sse
      apply sum_congr rfl
      intro i _
      dsimp only [r, residual]
      ring
    _ = _ := by
      dsimp only [r]
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
        h₁, h₂, mul_zero, mul_zero, add_zero, add_zero]
      rfl

/-- The explicit coefficients uniquely minimize squared residuals. -/
theorem sse_strict_min {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y : ι → ℝ) {m c : ℝ}
    (h : (m, c) ≠ (slope x y, intercept x y)) :
    sse x y (slope x y) (intercept x y) < sse x y m c := by
  rw [sse_identity hx y m c]
  apply lt_add_of_pos_right
  apply sum_pos' (fun _ _ => sq_nonneg _)
  have exists_ne : ∃ i, (m - slope x y) * x i + (c - intercept x y) ≠ 0 := by
    by_contra! he
    obtain ⟨i, j, hij⟩ := hx
    have hmul : (m - slope x y) * (x i - x j) = 0 := by
      rw [mul_sub]
      linarith only [he i, he j]
    have hm := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hij))
    have hc : c = intercept x y := by
      simpa [hm, sub_eq_zero] using he i
    exact h (Prod.ext hm hc)
  obtain ⟨i, hi⟩ := exists_ne
  exact ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩

end Regression

section Generated

/-- Squared output errors, summed in output coordinates. -/
def loss (x : ι → A) (y : ι → B) (h : A → B) : ℝ :=
  ∑ i, (β.symm (h (x i)) - β.symm (y i))^2

def deviation (x : ι → A) (y : ι → B) (h : A → B) : B :=
  β (Real.sqrt (loss β x y h))

theorem deviation_lt_iff (x : ι → A) (y : ι → B) (f g : A → B) :
    lt β (deviation β x y f) (deviation β x y g) ↔ loss β x y f < loss β x y g := by
  have h (u : A → B) : 0 ≤ loss β x y u := sum_nonneg fun _ _ => sq_nonneg _
  simp only [lt, deviation, Equiv.symm_apply_apply, Real.sqrt_lt_sqrt_iff (h f)]

/-- A unique best fit among all functions in the given family. -/
def IsBest (x : ι → A) (y : ι → B) (S : Set (A → B)) (f : A → B) : Prop :=
  f ∈ S ∧ ∀ g ∈ S, g ≠ f → loss β x y f < loss β x y g

theorem IsBest.unique {x : ι → A} {y : ι → B} {S : Set (A → B)} {f g : A → B}
    (hf : IsBest β x y S f) (hg : IsBest β x y S g) : f = g := by
  by_contra h
  exact lt_asymm (hf.2 g hg.1 (Ne.symm h)) (hg.2 f hf.1 h)

theorem loss_coord (x : ι → A) (y : ι → B) (h : A → B) :
    loss classical (α.symm ∘ x) (β.symm ∘ y) (coord α β h) = loss β x y h := by
  simp [loss]

/-- The exact transformation principle, even for nonlinear families. -/
theorem isBest_iff_coord (x : ι → A) (y : ι → B) (S : Set (A → B)) (f : A → B) :
    IsBest β x y S f ↔ IsBest classical (α.symm ∘ x) (β.symm ∘ y)
      (coord α β '' S) (coord α β f) := by
  have hi : Function.Injective (coord α β) :=
    Function.LeftInverse.injective (lift_coord α β)
  constructor
  · intro hf
    refine ⟨Set.mem_image_of_mem _ hf.1, ?_⟩
    rintro _ ⟨g, hg, rfl⟩ hn
    rw [loss_coord, loss_coord]
    exact hf.2 g hg (fun h => hn (congrArg (coord α β) h))
  · intro hf
    obtain ⟨g, hg, e⟩ := hf.1
    refine ⟨hi e ▸ hg, ?_⟩
    intro g hg hn
    rw [← loss_coord α β x y f, ← loss_coord α β x y g]
    exact hf.2 _ (Set.mem_image_of_mem _ hg) (fun h => hn (hi h))

def family : Set (A → B) := {h | ∃ m c : ℝ, h = uniform α β m c}

/-- Explicit least-squares estimate in the family of generated lines. -/
def fitted (x : ι → A) (y : ι → B) : A → B :=
  uniform α β (slope (α.symm ∘ x) (β.symm ∘ y)) (intercept (α.symm ∘ x) (β.symm ∘ y))

theorem loss_uniform (x : ι → A) (y : ι → B) (m c : ℝ) :
    loss β x y (uniform α β m c) = sse (α.symm ∘ x) (β.symm ∘ y) m c := by
  simp [loss, sse, residual, uniform, lift]

theorem fitted_isBest {x : ι → A} (hx : ∃ i j, x i ≠ x j) (y : ι → B) :
    IsBest β x y (family α β) (fitted α β x y) := by
  refine ⟨⟨_, _, rfl⟩, ?_⟩
  rintro _ ⟨m, c, rfl⟩ hn
  obtain ⟨i, j, hij⟩ := hx
  have hd : ∃ i j, (α.symm ∘ x) i ≠ (α.symm ∘ x) j :=
    ⟨i, j, fun h => hij (α.symm.injective h)⟩
  rw [fitted, loss_uniform, loss_uniform]
  apply sse_strict_min hd
  intro he
  apply hn
  rw [fitted, (Prod.mk.inj he).1, (Prod.mk.inj he).2]

theorem existsUnique_best {x : ι → A} (hx : ∃ i j, x i ≠ x j) (y : ι → B) :
    ∃! h, IsBest β x y (family α β) h := by
  have h := fitted_isBest α β hx y
  exact ⟨_, h, fun _ hg => IsBest.unique β hg h⟩

theorem fitted_centroid (x : ι → A) (y : ι → B) :
    fitted α β x y (centroid α β x y).1 = (centroid α β x y).2 := by
  simp only [fitted, uniform, lift, centroid, intercept, Equiv.symm_apply_apply]
  congr 1
  ring

theorem fitted_sum_residual [Nonempty ι] (x : ι → A) (y : ι → B) :
    ∑ i, (β.symm (fitted α β x y (x i)) - β.symm (y i)) = 0 := by
  simpa only [fitted, uniform, lift, Equiv.symm_apply_apply, residual, Function.comp_apply]
    using sum_residual (α.symm ∘ x) (β.symm ∘ y)

/-- The objective with geometric output is a sum of squared log ratios. -/
theorem loss_geometric (x : ι → A) (y : ι → Pos) (f : A → Pos) :
    loss geometric x y f = ∑ i, Real.log ((f (x i)).val / (y i).val) ^ 2 := by
  unfold loss
  apply sum_congr rfl
  intro i _
  rw [Real.log_div (f (x i)).property.ne' (y i).property.ne']
  rfl

theorem fitted_ratio_product [Nonempty ι] (x : ι → A) (y : ι → Pos) :
    ∏ i, ((fitted α geometric x y (x i)).val / (y i).val) = 1 := by
  have h := congrArg Real.exp (fitted_sum_residual α geometric x y)
  rw [Real.exp_sum, Real.exp_zero] at h
  exact Eq.trans (prod_congr rfl (fun i _ => by
    rw [geometric_symm, geometric_symm, Real.exp_sub,
        Real.exp_log (fitted α geometric x y (x i)).property, Real.exp_log (y i).property])) h

theorem exponential_model (m c t : ℝ) :
    (uniform classical geometric m c t).val = Real.exp (m * t + c) := rfl

theorem power_model (m c : ℝ) (t : Pos) :
    (uniform geometric geometric m c t).val = Real.exp c * (t.val ^ m) := by
  rw [Real.rpow_def_of_pos t.property, ← Real.exp_add, add_comm, mul_comm (Real.log t.val)]
  rfl

theorem exponential_fit {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y : ι → Pos) :
    IsBest geometric x y (family classical geometric) (fitted classical geometric x y) :=
  fitted_isBest classical geometric hx y

theorem bigeometric_fit {x : ι → Pos} (hx : ∃ i j, x i ≠ x j) (y : ι → Pos) :
    IsBest geometric x y (family geometric geometric) (fitted geometric geometric x y) :=
  fitted_isBest geometric geometric hx y

end Generated

section Trend

/-!
## A weighted trend for equispaced data

Non-Newtonian Calculus §10.5 asks for a trend that recovers the classical
least-squares slope. Allowing a weighted arithmetic average of successive
slopes gives an explicit solution. The weights depend only on position and
sample size. Here n denotes the number of gaps, so there are n + 1 samples.
-/

variable {n : ℕ}

/-- The number of sample pairs spanning gap i. -/
def gapWeight (i : Fin n) : ℝ := (i.val + 1 : ℝ) * (n - (i.val : ℝ))

theorem gapWeight_pos (i : Fin n) : 0 < gapWeight i := by
  unfold gapWeight
  exact mul_pos (by positivity) (sub_pos.mpr (by exact_mod_cast i.isLt))

theorem gapWeight_sum_pos (hn : 0 < n) : 0 < ∑ i : Fin n, gapWeight i :=
  sum_pos (fun i _ => gapWeight_pos i) ⟨⟨0, hn⟩, mem_univ _⟩

/-- Discrete summation by parts. Boundary coefficients vanish. -/
theorem gapWeight_sum (z : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, gapWeight i * (z i.succ - z i.castSucc) =
      ∑ j : Fin (n + 1), (2 * (j.val : ℝ) - n) * z j := by
  let left : Fin (n + 1) → ℝ :=
    fun j => (j.val : ℝ) * ((n : ℝ) + 1 - j.val) * z j
  let right : Fin (n + 1) → ℝ :=
    fun j => ((j.val : ℝ) + 1) * ((n : ℝ) - j.val) * z j
  calc
    _ = (∑ j, left j) - (∑ j, right j) := by
      rw [Fin.sum_univ_succ left, Fin.sum_univ_castSucc right]
      simp only [left, right, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Fin.val_last,
        sub_self, mul_zero, add_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one,
        Fin.coe_castSucc]
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      unfold gapWeight
      ring
    _ = _ := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      dsimp only [left, right]
      ring

def grid (n : ℕ) (a d : ℝ) (i : Fin (n + 1)) : ℝ := a + d * i.val

theorem grid_distinct (hn : 0 < n) (a : ℝ) {d : ℝ} (hd : d ≠ 0) :
    ∃ i j, grid n a d i ≠ grid n a d j := by
  refine ⟨0, Fin.last n, ?_⟩
  simp [grid, hd, hn.ne']

theorem grid_residual_diff (a d : ℝ) (y : Fin (n + 1) → ℝ) (m c : ℝ) (i : Fin n) :
    residual (grid n a d) y m c i.succ - residual (grid n a d) y m c i.castSucc =
      m * d - (y i.succ - y i.castSucc) := by
  simp only [residual, grid, Fin.val_succ, Nat.cast_add, Nat.cast_one, Fin.coe_castSucc]
  ring

/-- The weighted arithmetic average of adjacent slopes equals the slope of
the unique least-squares line. The grid may increase or decrease. -/
theorem slope_eq_weighted_trend (hn : 0 < n) (a : ℝ) {d : ℝ} (hd : d ≠ 0)
    (y : Fin (n + 1) → ℝ) :
    slope (grid n a d) y =
      (∑ i : Fin n, gapWeight i * ((y i.succ - y i.castSucc) / d)) /
      (∑ i : Fin n, gapWeight i) := by
  let x := grid n a d
  let m := slope x y
  let c := intercept x y
  let r := residual x y m c
  obtain ⟨h₀, h₁⟩ := normal_equations (grid_distinct hn a hd) y
  have hr : (∑ i : Fin n, gapWeight i * (r i.succ - r i.castSucc)) = 0 := by
    rw [gapWeight_sum]
    apply mul_left_cancel₀ hd
    rw [mul_zero, mul_sum]
    calc
      _ = ∑ j, (2 * (x j * r j) - (2 * a + d * n) * r j) := by
        apply sum_congr rfl
        intro j _
        dsimp only [x, grid]
        ring
      _ = 0 := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
        change 2 * (∑ j, grid n a d j * r j) - (2 * a + d * n) * (∑ j, r j) = 0
        rw [show (∑ j, grid n a d j * r j) = 0 from h₁,
            show (∑ j, r j) = 0 from h₀]
        ring
  apply (eq_div_iff (gapWeight_sum_pos hn).ne').mpr
  rw [mul_sum, ← sub_eq_zero, ← sum_sub_distrib]
  apply mul_left_cancel₀ hd
  rw [mul_zero, mul_sum, ← hr]
  apply sum_congr rfl
  intro i _
  dsimp only [r, x, m, c]
  rw [grid_residual_diff]
  field_simp

end Trend

/-- The first two slopes cannot be interchanged freely. Thus no symmetric
function of the three consecutive slopes recovers every four-point fit.
The samples (0,1,1,1) and (0,0,1,1) give slopes 3/10 and 4/10. -/
theorem no_symmetric_trend :
    ¬ ∃ M : ℝ → ℝ → ℝ → ℝ, (∀ a b c, M a b c = M b a c) ∧
        ∀ y : Fin 4 → ℝ, M (y 1 - y 0) (y 2 - y 1) (y 3 - y 2) =
          slope (grid 3 0 1) y := by
  rintro ⟨M, hsym, h⟩
  have h₁ := h (fun i => if i.val = 0 then 0 else 1)
  have h₂ := h (fun i => if i.val < 2 then 0 else 1)
  rw [slope_eq_weighted_trend (by decide) _ one_ne_zero] at h₁ h₂
  norm_num [Fin.sum_univ_three, gapWeight, Fin.val_succ, Fin.coe_castSucc] at h₁ h₂
  norm_num (config := { decide := true }) at h₁ h₂
  rw [hsym] at h₁
  linarith

end GK.Fit
