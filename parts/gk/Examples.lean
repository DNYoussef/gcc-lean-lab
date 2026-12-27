import GrossmanKatz

/-! # Example client
Run with `lake env lean parts/gk/Examples.lean` after building the library.
These examples use only the public import. -/
noncomputable section
open GK Set

/-- The ordinary law C x^p, represented using the verified power-law scale. -/
def growth (p : ℝ) (C : GK.Pos) (x : GK.Pos) : GK.Pos :=
  uniform geometric geometric p (Real.log C.val) x

example (p : ℝ) (C x : GK.Pos) : (growth p C x).val = C.val * x.val ^ p := by
  rw [growth, bigeometric_uniform, Real.exp_log C.property]

example (p : ℝ) (C x : GK.Pos) :
    HasD geometric geometric (growth p C) (geometric p) x :=
  uniform_hasD _ _ _ _ _

/-- Input and output unit changes leave the same logarithmic rate p. -/
example (p : ℝ) (C x u v : GK.Pos) :
    HasD geometric geometric (shift geometric geometric u v (growth p C))
      (geometric p) (add geometric x u) :=
  (uniform_hasD _ _ _ _ _).shift u v

/-- A new positive function, handled by ordinary calculus in log coordinates. -/
example (k x : ℝ) :
    HasD classical geometric (fun t => geometric (k * t^2))
      (geometric (2 * k * x)) x := by
  rw [HasD, Equiv.symm_apply_apply]
  have he : coord classical geometric (fun t => geometric (k * t^2)) = fun t => k * t^2 := by
    funext t; simp [coord]
  rw [he, classical_symm]
  apply (((hasDerivAt_id' x).pow 2).const_mul k).congr_deriv
  ring

/-- Transfer an existing ordinary proof to any two scales, then evaluate D. -/
example {A B : Type*} (α : Scale A) (β : Scale B) (x : A) :
    D α β (lift α β (fun t => t^2)) x = β (2 * α.symm x) := by
  apply HasD.D_eq
  rw [HasD, coord_lift, Equiv.symm_apply_apply]
  simpa using (hasDerivAt_id' (α.symm x)).pow 2

/-- Integrate a prescribed geometric rate by solving an initial value problem. -/
example (g : ℝ → GK.Pos) (hg : Continuous (fun t => Real.log (g t).val))
    (y : GK.Pos) :
    ∃! f : ℝ → GK.Pos, f 0 = y ∧ ∀ t, HasD classical geometric f (g t) t :=
  solution_unique (α := classical) (β := geometric) (g := g) hg 0 y

/-- A definite geometric integral is a ratio of terminal to initial values. -/
example (a b : ℝ) (f g : ℝ → GK.Pos)
    (hd : ∀ x ∈ uIcc a b, HasD classical geometric f (g x) x)
    (hc : Continuous (fun t => Real.log (g t).val)) :
    (GK.integral classical geometric g a b).val = (f b).val / (f a).val := by
  have he : HasDOn classical geometric f g a b := hd
  rw [secondFTC he (hc.intervalIntegrable a b), geo_sub]

/-- A weighted derivative divides by the density. -/
example (x : ℝ) :
    Weighted.quadraticWeight.HasD (fun t => t^2) (2*x / (x^2+1)) x := by
  apply Weighted.quadraticWeight.hasD_of_hasDerivAt
  simpa using (hasDerivAt_id' x).pow 2

/-- With quadratic second weight and any first weight, every real meta-gradient
occurs for some smooth function vanishing at both endpoints of [0,1]. -/
example (u : Weight) (r : ℝ) :
    ∃ f, GK.Meta.SmoothOn f (uIcc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧
      GK.Meta.gradient u Weighted.quadraticWeight f 0 1 = r := by
  apply GK.Meta.exists_prescribed_gradient u Weighted.quadraticWeight zero_lt_one
  rintro ⟨k, h⟩
  have h₀ := h 0 (by simp)
  have h₁ := h 1 (by simp)
  norm_num [Weighted.quadraticWeight] at h₀ h₁
  linarith

/-- Arithmetic on a tagged realm can use ordinary field tactics. -/
example {A : Type*} (α : Scale A) (x y : Number α) :
    (x+y)^2 = x^2 + 2*x*y + y^2 := by ring

/-- Finite sample means count duplicate observations at distinct indices. -/
example (a b : ℝ) :
    Means.mean classical Finset.univ (fun i : Fin 2 => if i = 0 then a else b) = (a+b)/2 := by
  rw [← classical_symm (Means.mean _ _ _), Means.decode_mean]
  simp [Fin.sum_univ_two]

/-- A direct application of the discrete trend formula. -/
example (y : Fin 4 → ℝ) :
    Fit.slope (Fit.grid 3 0 1) y =
      (3 * (y 1 - y 0) + 4 * (y 2 - y 1) + 3 * (y 3 - y 2)) / 10 := by
  rw [Fit.slope_eq_weighted_trend (by decide) _ one_ne_zero]
  norm_num [Fin.sum_univ_three, Fit.gapWeight, Fin.val_succ, Fin.coe_castSucc,
    show (2 : Fin 3).succ = (3 : Fin 4) by decide,
    show (2 : Fin 3).castSucc = (2 : Fin 4) by decide]
