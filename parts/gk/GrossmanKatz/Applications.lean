import GrossmanKatz.Geometric

/-! # Exponential and power-law applications
The First Nonlinear System §§2.5, 9.2, Bigeometric Calculus §§2.5, 2.10,
and Non-Newtonian Calculus, Note 1. The percentage convention gives
fractional growth, so 0.5 represents 50 percent.
-/
noncomputable section
open Set Filter Topology
namespace GK

def relativeGradient (f : ℝ → Pos) (a b : ℝ) : ℝ :=
  ((f b).val / (f a).val) ^ (b-a)⁻¹ - 1

theorem relativeGradient_eq (f : ℝ → Pos) (a b : ℝ) :
    relativeGradient f a b = (gradient classical geometric f a b).val - 1 := by
  rw [geo_gradient]; rfl

def HasRelativeD (f : ℝ → Pos) (d a : ℝ) : Prop :=
  -1 < d ∧ Tendsto (relativeGradient f a) (𝓝[≠] a) (𝓝 d)

theorem relative_iff {f : ℝ → Pos} {a : ℝ} {d : Pos} :
    HasRelativeD f (d.val - 1) a ↔ HasD classical geometric f d a := by
  rw [HasRelativeD, hasD_iff_limit, geo_limit_iff]
  have hp : -1 < d.val - 1 := by linarith [d.property]
  rw [and_iff_right hp]
  have he : relativeGradient f a = fun t => (gradient classical geometric f a t).val - 1 :=
    funext (relativeGradient_eq f a)
  rw [he]
  constructor
  · intro h; simpa using h.add_const 1
  · exact fun h => h.sub_const 1

/-- The printed example is exact and only the two specified prices matter. -/
theorem growth_64_216 (f : ℝ → Pos) (ha : (f 0).val = 64) (hb : (f 3).val = 216) :
    relativeGradient f 0 3 = 1/2 := by
  have h : (216 : ℝ) / 64 = ((3 : ℝ) / 2) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [relativeGradient, hb, ha, sub_zero, h, Real.rpow_rpow_inv (by norm_num) (by norm_num)]
  norm_num

/-- A rate is constant exactly for exponential growth or decay. -/
theorem constant_geometric_iff (f : ℝ → Pos) (m : ℝ) :
    (∀ x, HasD classical geometric f (geometric m) x) ↔
      ∃ c : ℝ, ∀ x, (f x).val = Real.exp (m * x + c) := by
  rw [const_derivative_iff]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, geometric_uniform m c⟩
  · rintro ⟨c, h⟩; exact ⟨c, funext (fun x => Subtype.ext (h x))⟩

/-- All positive power laws, including constants and negative exponents. -/
theorem constant_bigeometric_iff (f : Pos → Pos) (m : ℝ) :
    (∀ x, HasD geometric geometric f (geometric m) x) ↔
      ∃ c : ℝ, ∀ x : Pos, (f x).val = Real.exp c * x.val ^ m := by
  rw [const_derivative_iff]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, bigeometric_uniform m c⟩
  · rintro ⟨c, h⟩
    exact ⟨c, funext (fun x => Subtype.ext ((h x).trans (bigeometric_uniform m c x).symm))⟩

/-- In any calculus the lift of exp is its own derivative. -/
theorem exp_fixed {A B : Type*} (α : Scale A) (β : Scale B) (x : A) :
    HasD α β (lift α β Real.exp) (lift α β Real.exp x) x := by
  rw [HasD, coord_lift, lift, Equiv.symm_apply_apply]
  exact Real.hasDerivAt_exp _

theorem double_exp_geometric (x : ℝ) :
    HasD classical geometric (fun t => geometric (Real.exp t)) (geometric (Real.exp x)) x :=
  exp_fixed classical geometric x

theorem exp_bigeometric (x : Pos) :
    HasD geometric geometric (fun t : Pos => geometric t.val) (geometric x.val) x := by
  have he : lift geometric geometric Real.exp = fun t : Pos => geometric t.val := by
    funext t; simp [lift, Real.exp_log t.property]
  simpa only [he] using exp_fixed geometric geometric x

theorem exp_bigeometric_integral (a b : Pos) :
    (integral geometric geometric (fun t : Pos => geometric t.val) a b).val =
      Real.exp b.val / Real.exp a.val := by
  have hi : ContOn geometric geometric (fun t : Pos => geometric t.val) a b := by
    simp only [ContOn, coord_def, Equiv.symm_apply_apply, geometric_apply]
    exact Real.continuous_exp.continuousOn
  rw [secondFTC (f := fun t : Pos => geometric t.val) (fun t _ => exp_bigeometric _) hi.integrable,
    geo_sub]; rfl

def gaussian (x : ℝ) : Pos := geometric (-(x ^ 2))

theorem gaussian_hasD (x : ℝ) :
    HasD classical geometric gaussian (geometric (-(2 * x))) x := by
  simpa [HasD, coord_def, gaussian] using ((hasDerivAt_id' x).pow 2).neg

theorem gaussian_second (x : ℝ) :
    HasD classical geometric (D classical geometric gaussian) (geometric (-2)) x := by
  have he : D classical geometric gaussian = fun t => geometric (-(2 * t)) :=
    funext fun t => (gaussian_hasD t).D_eq
  rw [he]
  simpa [HasD, coord_def] using ((hasDerivAt_id' x).const_mul 2).neg

theorem gaussian_second_value (x : ℝ) :
    (D classical geometric (D classical geometric gaussian) x).val = 1 / Real.exp 1 ^ 2 := by
  rw [(gaussian_second x).D_eq, geometric_apply, Real.exp_neg, one_div, sq, ← Real.exp_add]
  norm_num

end GK
