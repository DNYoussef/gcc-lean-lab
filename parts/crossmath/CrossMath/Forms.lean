import GrossmanKatz.Base

/-!
# Finite polynomial normal forms in catastrophe theory

Reference for the elementary potentials and names: McLachlan and Offen,
*Bifurcation of solutions to Hamiltonian boundary value problems*, arXiv:1710.09991, p. 4.

The equivalences proved below are explicit polynomial identities under
invertible changes of variables. They cover a finite polynomial model.
The stable classification of arbitrary smooth families also requires
finite determinacy, transversality, splitting and versality arguments.
-/

noncomputable section
namespace CrossMath.Thom

/-- One-variable unfoldings with 1 through 4 independent coefficients. -/
inductive AForm where
  | fold (u : ℝ)
  | cusp (u v : ℝ)
  | swallowtail (u v w : ℝ)
  | butterfly (u v w z : ℝ)

def AForm.value : AForm → ℝ → ℝ
  | .fold u, x => x^3 + u*x
  | .cusp u v, x => x^4 + u*x^2 + v*x
  | .swallowtail u v w, x => x^5 + u*x^3 + v*x^2 + w*x
  | .butterfly u v w z, x => x^6 + u*x^4 + v*x^3 + w*x^2 + z*x

/-- Translating the state and applying an invertible affine change of potential. -/
def Normalizes (F : ℝ → ℝ) (G : AForm) : Prop :=
  ∃ t k c : ℝ, k ≠ 0 ∧ ∀ x : ℝ, F (x+t) = k*G.value x+c

theorem fold_normal (a b c d : ℝ) (ha : a ≠ 0) :
    ∃ u, Normalizes (fun x => a*x^3+b*x^2+c*x+d) (.fold u) := by
  let t := -b/(3*a)
  have h : 3*a*t+b = 0 := by dsimp [t]; field_simp; ring
  refine ⟨(3*a*t^2+2*b*t+c)/a, t, a, a*t^3+b*t^2+c*t+d, ha, fun x => ?_⟩
  rw [AForm.value, mul_add a, ← mul_assoc a (_ / a) x, mul_div_cancel₀ _ ha]
  linear_combination x^2*h

theorem cusp_normal (a b c d e : ℝ) (ha : a ≠ 0) :
    ∃ u v, Normalizes (fun x => a*x^4+b*x^3+c*x^2+d*x+e) (.cusp u v) := by
  let t := -b/(4*a)
  have h : 4*a*t+b = 0 := by dsimp [t]; field_simp; ring
  refine ⟨(6*a*t^2+3*b*t+c)/a, (4*a*t^3+3*b*t^2+2*c*t+d)/a,
    t, a, a*t^4+b*t^3+c*t^2+d*t+e, ha, fun x => ?_⟩
  simp only [AForm.value, mul_add a, ← mul_assoc a (_ / a), mul_div_cancel₀ _ ha]
  linear_combination x^3*h

theorem swallowtail_normal (a b c d e f : ℝ) (ha : a ≠ 0) :
    ∃ u v w, Normalizes (fun x => a*x^5+b*x^4+c*x^3+d*x^2+e*x+f)
      (.swallowtail u v w) := by
  let t := -b/(5*a)
  have h : 5*a*t+b = 0 := by dsimp [t]; field_simp; ring
  refine ⟨(10*a*t^2+4*b*t+c)/a, (10*a*t^3+6*b*t^2+3*c*t+d)/a,
    (5*a*t^4+4*b*t^3+3*c*t^2+2*d*t+e)/a,
    t, a, a*t^5+b*t^4+c*t^3+d*t^2+e*t+f, ha, fun x => ?_⟩
  simp only [AForm.value, mul_add a, ← mul_assoc a (_ / a), mul_div_cancel₀ _ ha]
  linear_combination x^4*h

theorem butterfly_normal (a b c d e f g : ℝ) (ha : a ≠ 0) :
    ∃ u v w z, Normalizes (fun x => a*x^6+b*x^5+c*x^4+d*x^3+e*x^2+f*x+g)
      (.butterfly u v w z) := by
  let t := -b/(6*a)
  have h : 6*a*t+b = 0 := by dsimp [t]; field_simp; ring
  refine ⟨(15*a*t^2+5*b*t+c)/a, (20*a*t^3+10*b*t^2+4*c*t+d)/a,
    (15*a*t^4+10*b*t^3+6*c*t^2+3*d*t+e)/a,
    (6*a*t^5+5*b*t^4+4*c*t^3+3*d*t^2+2*e*t+f)/a,
    t, a, a*t^6+b*t^5+c*t^4+d*t^3+e*t^2+f*t+g, ha, fun x => ?_⟩
  simp only [AForm.value, mul_add a, ← mul_assoc a (_ / a), mul_div_cancel₀ _ ha]
  linear_combination x^5*h

abbrev Plane := ℝ × ℝ

/-- The three elementary two-variable principal potentials. The variable
order in the parabolic case exchanges x and y in the cited table. -/
def hyperbolic (p : Plane) : ℝ := p.1^3 + p.1*p.2^2
def elliptic (p : Plane) : ℝ := p.1^3 - p.1*p.2^2
def parabolic (p : Plane) : ℝ := p.1*p.2^2 + p.1^4

/-- The source transformation is an actual linear isomorphism. A nonzero
potential multiplier preserves the critical-point equations. -/
def Equivalent (F G : Plane → ℝ) : Prop :=
  ∃ (e : Plane ≃ₗ[ℝ] Plane) (k : ℝ), k ≠ 0 ∧ ∀ p, F (e p) = k*G p

theorem Equivalent.trans {F G H : Plane → ℝ} (h : Equivalent F G) (h' : Equivalent G H) :
    Equivalent F H := by
  obtain ⟨e, k, hk, he⟩ := h
  obtain ⟨d, b, hb, hd⟩ := h'
  exact ⟨d.trans e, k*b, mul_ne_zero hk hb, fun p => by
    change F (e (d p)) = _
    rw [he, hd, mul_assoc]⟩

/-- A shear followed by an independent change of scale in one coordinate. -/
def changeY (t s : ℝ) (hs : s ≠ 0) : Plane ≃ₗ[ℝ] Plane where
  toFun p := (p.1, t*p.1+s*p.2)
  invFun p := (p.1, (p.2-t*p.1)/s)
  map_add' p q := by ext <;> simp; ring
  map_smul' k p := by ext <;> simp; ring
  left_inv p := by ext <;> simp [hs]
  right_inv p := by ext <;> simp [mul_div_cancel₀ _ hs]

/-- Classify the cubic homogeneous part, including nongeneric strata.
The repeated-factor case admits the D₅ extension below. -/
inductive CubicType where
  | zero | triple | repeated | hyperbolic | elliptic

def CubicType.value : CubicType → Plane → ℝ
  | .zero, _ => 0
  | .triple, p => p.1^3
  | .repeated, p => p.1*p.2^2
  | .hyperbolic, p => Thom.hyperbolic p
  | .elliptic, p => Thom.elliptic p

private theorem diagonal (a c : ℝ) (hc : c ≠ 0) :
    ∃ j : CubicType, Equivalent (fun p => a*p.1^3 + c*p.1*p.2^2) j.value := by
  by_cases ha : a = 0
  · refine ⟨.repeated, LinearEquiv.refl ℝ Plane, c, hc, fun p => ?_⟩
    change a*p.1^3 + c*p.1*p.2^2 = c*(p.1*p.2^2)
    rw [ha]; ring
  rcases lt_or_gt_of_ne (div_ne_zero ha hc) with hn | hp
  · have hs : 0 < -(a/c) := by linarith
    refine ⟨.elliptic, changeY 0 _ (Real.sqrt_pos.mpr hs).ne', a, ha, fun p => ?_⟩
    change a*p.1^3 + c*p.1*(0*p.1+Real.sqrt (-(a/c))*p.2)^2 = a*(p.1^3-p.1*p.2^2)
    rw [zero_mul, zero_add, mul_pow, Real.sq_sqrt hs.le]
    field_simp
    ring
  · refine ⟨.hyperbolic, changeY 0 _ (Real.sqrt_pos.mpr hp).ne', a, ha, fun p => ?_⟩
    change a*p.1^3 + c*p.1*(0*p.1+Real.sqrt (a/c)*p.2)^2 = a*(p.1^3+p.1*p.2^2)
    rw [zero_mul, zero_add, mul_pow, Real.sq_sqrt hp.le]
    field_simp

private theorem factored (a b c : ℝ) :
    ∃ j : CubicType, Equivalent (fun p => a*p.1^3 + b*p.1^2*p.2 + c*p.1*p.2^2) j.value := by
  by_cases hc : c = 0
  · by_cases hb : b = 0
    · by_cases ha : a = 0
      · refine ⟨.zero, LinearEquiv.refl ℝ Plane, 1, one_ne_zero, fun p => ?_⟩
        simp [ha, hb, hc, CubicType.value]
      · refine ⟨.triple, LinearEquiv.refl ℝ Plane, a, ha, fun p => ?_⟩
        simp [hb, hc, CubicType.value]
    · refine ⟨.repeated, (LinearEquiv.prodComm ℝ ℝ ℝ).trans (changeY (-a/b) 1 one_ne_zero),
        b, hb, fun p => ?_⟩
      change a*p.2^3 + b*p.2^2*(-a/b*p.2+1*p.1) + c*p.2*(-a/b*p.2+1*p.1)^2 = b*(p.1*p.2^2)
      rw [hc, zero_mul, zero_mul, add_zero]
      field_simp
      ring
  · let t := -b/(2*c)
    have ht : 2*c*t+b = 0 := by dsimp [t]; field_simp; ring
    obtain ⟨j,hj⟩ := diagonal (a+b*t+c*t^2) c hc
    refine ⟨j, Equivalent.trans ?_ hj⟩
    refine ⟨changeY t 1 one_ne_zero, 1, one_ne_zero, fun p => ?_⟩
    change a*p.1^3 + b*p.1^2*(t*p.1+1*p.2) + c*p.1*(t*p.1+1*p.2)^2 = _
    linear_combination p.1^2*p.2*ht

theorem cubic_root (a b c d : ℝ) (hd : d ≠ 0) :
    ∃ t : ℝ, a+b*t+c*t^2+d*t^3=0 := by
  let u := a/d
  let v := b/d
  let w := c/d
  let R := |u| + |v| + |w| + 1
  have hr : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg u, abs_nonneg v, abs_nonneg w]
  have hr0 : 0 ≤ R := by linarith
  have hr2 : R ≤ R^2 := by nlinarith
  have hb (x : ℝ) (hx : |x| = R) : |u+v*x+w*x^2| ≤ R^3 := by
    calc
      _ ≤ |u|+|v*x|+|w*x^2| := (abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      _ = |u|+|v| * R+|w| * R^2 := by rw [abs_mul, abs_mul, abs_pow, hx]
      _ ≤ |u| * R^2 + |v| * R^2 + |w| * R^2 := by
        have hu := mul_le_mul_of_nonneg_left (hr.trans hr2) (abs_nonneg u)
        have hv := mul_le_mul_of_nonneg_left hr2 (abs_nonneg v)
        linarith
      _ ≤ R^3 := by
        have hR : |u| + |v| + |w| + 1 = R := rfl
        have := mul_le_mul_of_nonneg_right
          (show |u| + |v| + |w| ≤ R by linarith) (sq_nonneg R)
        linarith
  let f (x : ℝ) := u+v*x+w*x^2+x^3
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hl : f (-R) ≤ 0 := by
    dsimp [f]
    linarith [(abs_le.mp (hb (-R) (by rw [abs_neg, abs_of_nonneg hr0]))).2]
  have hu : 0 ≤ f R := by
    dsimp [f]
    linarith [(abs_le.mp (hb R (abs_of_nonneg hr0))).1]
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (neg_le_self hr0) hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f (-R)) (f R) from ⟨hl, hu⟩)
  use t
  dsimp [f, u, v, w] at ht
  field_simp at ht
  linarith

/-- Every real binary cubic reduces to one of five forms under invertible
linear state changes and nonzero output scaling, including both D₄ signs. -/
theorem binary_cubic (a b c d : ℝ) :
    ∃ j : CubicType, Equivalent
      (fun p => a*p.1^3 + b*p.1^2*p.2 + c*p.1*p.2^2 + d*p.2^3) j.value := by
  by_cases hd : d = 0
  · simpa only [hd, zero_mul, add_zero] using factored a b c
  obtain ⟨t, ht⟩ := cubic_root a b c d hd
  obtain ⟨j, hj⟩ := factored d (c+3*d*t) (b+2*c*t+3*d*t^2)
  refine ⟨j, Equivalent.trans ?_ hj⟩
  refine ⟨(LinearEquiv.prodComm ℝ ℝ ℝ).trans (changeY t 1 one_ne_zero), 1, one_ne_zero, fun p => ?_⟩
  change a*p.2^3 + b*p.2^2*(t*p.2+1*p.1) + c*p.2*(t*p.2+1*p.1)^2 + d*(t*p.2+1*p.1)^3 = _
  linear_combination p.2^3*ht

/-- A repeated factor with a nonzero quartic correction in the transverse
direction gives the parabolic umbilic. -/
theorem parabolic_normal (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Equivalent (fun p => a*p.1*p.2^2+b*p.1^4) parabolic := by
  let t := a/b
  have ht : t ≠ 0 := div_ne_zero ha hb
  have h : b*t = a := mul_div_cancel₀ _ hb
  let e := changeY 0 t ht
  let s := LinearEquiv.prodComm ℝ ℝ ℝ
  refine ⟨((e.trans s).trans e).trans s, a*t^3, mul_ne_zero ha (pow_ne_zero _ ht), fun p => ?_⟩
  change a*(0*(0*p.1+t*p.2)+t*p.1)*(0*p.1+t*p.2)^2 +
    b*(0*(0*p.1+t*p.2)+t*p.1)^4 = a*t^3*(p.1*p.2^2+p.1^4)
  linear_combination t^3*p.1^4*h

/-- A single zero line cannot be mapped onto three distinct zero lines. -/
theorem distinct_umbilics : ¬ Equivalent hyperbolic elliptic := by
  rintro ⟨e, k, _, he⟩
  have hy (v : Plane) (hv : hyperbolic v = 0) : v.1 = 0 := by
    have hp : v.1 * (v.1^2 + v.2^2) = 0 := by unfold hyperbolic at hv; linarith
    rcases mul_eq_zero.mp hp with hf | hf
    · exact hf
    · nlinarith [sq_nonneg v.2]
  have hu : (e (0,1)).1 = 0 := hy _ (by rw [he]; norm_num [elliptic])
  have hv : (e (1,1)).1 = 0 := hy _ (by rw [he]; norm_num [elliptic])
  have hw : (e (1,0)).1 = 0 := by
    rw [show ((1,0) : Plane) = (1,1)-(0,1) by ext <;> norm_num, map_sub, Prod.fst_sub, hv, hu,
      sub_zero]
  obtain ⟨⟨x,y⟩, hx⟩ := e.surjective (1,0)
  have eq : ((x,y) : Plane) = x • ((1,0) : Plane) + y • ((0,1) : Plane) := by ext <;> simp
  rw [eq, map_add, map_smul, map_smul] at hx
  have h := congrArg Prod.fst hx
  simp [hw, hu] at h

/-- A cusp potential with conventional factors to simplify the gradient. -/
def cusp (a b x : ℝ) : ℝ := x^4/4 + a*x^2/2 + b*x

theorem cusp_deriv (a b : ℝ) : deriv (cusp a b) = fun x => x^3 + a*x + b := by
  funext x
  have h := (((hasDerivAt_id' x).pow 4).div_const 4).add
    ((((hasDerivAt_id' x).pow 2).const_mul a).div_const 2)
  unfold cusp
  have h' : HasDerivAt (fun x => x^4/4 + a*x^2/2 + b*x) _ x := h.add ((hasDerivAt_id' x).const_mul b)
  rw [h'.deriv]
  ring

theorem cusp_deriv2 (a b : ℝ) : deriv (deriv (cusp a b)) = fun x => 3*x^2+a := by
  rw [cusp_deriv]
  funext x
  have h := (((hasDerivAt_id' x).pow 3).add ((hasDerivAt_id' x).const_mul a)).add_const b
  have h' : HasDerivAt (fun x => x^3 + a*x + b) _ x := h
  rw [h'.deriv]
  ring

/-- Exact elimination in the cusp family, with both necessity and sufficiency. -/
theorem cusp_discriminant (a b : ℝ) :
    (∃ x, deriv (cusp a b) x = 0 ∧ deriv (deriv (cusp a b)) x = 0) ↔
      4*a^3+27*b^2 = 0 := by
  rw [cusp_deriv2, cusp_deriv]
  constructor
  · rintro ⟨x, h, h'⟩
    dsimp only at h h'
    have ha : a = -3*x^2 := by linarith
    have hb : b = 2*x^3 := by rw [ha] at h; linarith
    rw [ha, hb]
    ring
  · intro h
    by_cases ha : a = 0
    · have hb : b = 0 := by rw [ha] at h; nlinarith
      use 0
      simp [ha,hb]
    · use -3*b/(2*a)
      constructor
      · field_simp
        linear_combination -b*h
      · field_simp
        linear_combination h


/-- A general lower-degree perturbation of either D₄ principal part.
When s = ±1, translating both state coordinates leaves just three controls
multiplying the standard x² ∓ y², x, y terms. -/
theorem d4_unfolding (s a b c d e f : ℝ) (hs : s ≠ 0) :
    let F := fun x y : ℝ => x^3 + s*x*y^2 + a*x^2 + b*x*y + c*y^2 + d*x + e*y + f
    ∃ t u l m n : ℝ, ∀ x y : ℝ, F (x+t) (y+u) =
      x^3 + s*x*y^2 + l*(x^2 - s*y^2) + m*x + n*y + F t u := by
  let t := -(s*a+c)/(4*s)
  let u := -b/(2*s)
  have ht : 4*s*t+s*a+c=0 := by dsimp [t]; field_simp; ring
  have hu : 2*s*u+b=0 := by dsimp [u]; field_simp; ring
  refine ⟨t, u, 3*t+a, 3*t^2+s*u^2+2*a*t+b*u+d, 2*s*t*u+b*t+2*c*u+e, fun x y => ?_⟩
  linear_combination y^2*ht + x*y*hu

/-- Perturb the D₅ principal part by a transverse cubic and all terms of
degree at most two. A translation removes the cubic and mixed term. -/
theorem d5_unfolding (a b c d e f g : ℝ) :
    let F := fun x y : ℝ => x^4 + x*y^2 + a*x^3 + b*x^2 + c*x*y + d*y^2 + e*x + f*y + g
    ∃ t u l m n r : ℝ, ∀ x y : ℝ, F (x+t) (y+u) =
      parabolic (x,y) + l*x^2 + m*y^2 + n*x + r*y + F t u := by
  let t := -a/4
  let u := -c/2
  have ht : 4*t+a=0 := by dsimp [t]; ring
  have hu : 2*u+c=0 := by dsimp [u]; ring
  refine ⟨t, u, 6*t^2+3*a*t+b, t+d, 4*t^3+u^2+3*a*t^2+2*b*t+c*u+e,
    2*t*u+c*t+2*d*u+f, fun x y => ?_⟩
  simp only [parabolic]
  linear_combination x^3*ht + x*y*hu

end CrossMath.Thom
