import GrossmanKatz.Base

/-!
# Finite polynomial normal forms in catastrophe theory

Reference for the elementary potentials and names: McLachlan and Offen,
*Bifurcation of solutions to Hamiltonian boundary value problems*, arXiv:1710.09991, p. 4.

The equivalences proved below are explicit polynomial identities under
invertible changes of variables. They cover a finite polynomial model.
The stable classification of arbitrary smooth families also requires
finite determinacy, transversality, splitting and versality arguments.

The seven models in [McLachlanOffen2017], p. 4, give the target polynomials. In one variable,
translating the input removes the term one degree below the leading term. [Olver1999], p. 28,
classifies nonzero cubics by projective root placement. The zero form has its own case.
Here `binary_cubic` finds a real zero direction and reduces the remaining quadratic by a
shear. This gives a representative for every binary cubic. Only the two
umbilic signs are explicitly proved inequivalent here.

The cubic discriminant in [Shintani1970], section 2, gives the negative of the expression in
`cusp_discriminant` on the coefficient list one, zero, a, b. Lean eliminates the critical point
and reconstructs it in the reverse direction. For the umbilics, `distinct_umbilics` uses the
zero lines directly. The two final identities remove terms by translations within the displayed
families.

References
[McLachlanOffen2017] R. I. McLachlan and C. Offen, Bifurcation of solutions to Hamiltonian
boundary value problems, arXiv, 2017, arXiv:1710.09991.
[Shintani1970] T. Shintani, On Dirichlet Series whose Coefficients are Class Numbers of Integral
Binary Cubic Forms, Proc. Japan Acad. 46, 1970, doi:10.3792/pja/1195520156.
[Olver1999] P. J. Olver, Classical Invariant Theory, Cambridge University Press, 1999,
isbn:0-521-55821-2.
-/

noncomputable section
namespace CrossMath.Thom

/-- One-variable unfoldings with 1 through 4 independent coefficients. -/
inductive AForm where
  | fold (u : ℝ)
  | cusp (u v : ℝ)
  | swallowtail (u v w : ℝ)
  | butterfly (u v w z : ℝ)

/-- Evaluate the four monic potentials. The coefficient one degree below the leading term is
zero. -/
def AForm.value : AForm → ℝ → ℝ
  | .fold u, x => x^3 + u*x
  | .cusp u v, x => x^4 + u*x^2 + v*x
  | .swallowtail u v w, x => x^5 + u*x^3 + v*x^2 + w*x
  | .butterfly u v w z, x => x^6 + u*x^4 + v*x^3 + w*x^2 + z*x

/-- Translating the state and applying an invertible affine change of potential. -/
def Normalizes (F : ℝ → ℝ) (G : AForm) : Prop :=
  ∃ t k c : ℝ, k ≠ 0 ∧ ∀ x : ℝ, F (x+t) = k*G.value x+c

/-- Any real cubic with nonzero leading coefficient reduces to the fold after removing its
quadratic term. -/
theorem fold_normal (a b c d : ℝ) (ha : a ≠ 0) :
    ∃ u, Normalizes (fun x => a*x^3+b*x^2+c*x+d) (.fold u) := by
  -- Choose the translation so the quadratic coefficient vanishes.
  let t := -b/(3*a)
  have h : 3*a*t+b = 0 := by dsimp [t]; field_simp; ring
  -- Keep the translated constant separately. Dividing the linear coefficient by a is valid
  -- since a is nonzero.
  refine ⟨(3*a*t^2+2*b*t+c)/a, t, a, a*t^3+b*t^2+c*t+d, ha, fun x => ?_⟩
  rw [AForm.value, mul_add a, ← mul_assoc a (_ / a) x, mul_div_cancel₀ _ ha]
  linear_combination x^2*h

/-- A translation removes the cubic term of a genuine quartic, leaving two controls after output
scaling. -/
theorem cusp_normal (a b c d e : ℝ) (ha : a ≠ 0) :
    ∃ u v, Normalizes (fun x => a*x^4+b*x^3+c*x^2+d*x+e) (.cusp u v) := by
  -- The cubic coefficient changes by four times the leading coefficient times the shift.
  let t := -b/(4*a)
  have h : 4*a*t+b = 0 := by dsimp [t]; field_simp; ring
  -- Normalize the two lower coefficients. The only residual term is the vanishing cubic one.
  refine ⟨(6*a*t^2+3*b*t+c)/a, (4*a*t^3+3*b*t^2+2*c*t+d)/a,
    t, a, a*t^4+b*t^3+c*t^2+d*t+e, ha, fun x => ?_⟩
  simp only [AForm.value, mul_add a, ← mul_assoc a (_ / a), mul_div_cancel₀ _ ha]
  linear_combination x^3*h

/-- A quintic with nonzero leading term reduces to the swallowtail by eliminating the fourth
power. -/
theorem swallowtail_normal (a b c d e f : ℝ) (ha : a ≠ 0) :
    ∃ u v w, Normalizes (fun x => a*x^5+b*x^4+c*x^3+d*x^2+e*x+f)
      (.swallowtail u v w) := by
  -- Solve for the shift using the fourth-degree coefficient in the binomial expansion.
  let t := -b/(5*a)
  have h : 5*a*t+b = 0 := by dsimp [t]; field_simp; ring
  -- Read off the cubic, quadratic and linear coefficients and divide by the leading
  -- coefficient.
  refine ⟨(10*a*t^2+4*b*t+c)/a, (10*a*t^3+6*b*t^2+3*c*t+d)/a,
    (5*a*t^4+4*b*t^3+3*c*t^2+2*d*t+e)/a,
    t, a, a*t^5+b*t^4+c*t^3+d*t^2+e*t+f, ha, fun x => ?_⟩
  -- After restoring the scale, the fourth-degree term vanishes by the shift equation.
  simp only [AForm.value, mul_add a, ← mul_assoc a (_ / a), mul_div_cancel₀ _ ha]
  linear_combination x^4*h

/-- For a sextic of degree exactly six the translated and rescaled potential has four free
controls. -/
theorem butterfly_normal (a b c d e f g : ℝ) (ha : a ≠ 0) :
    ∃ u v w z, Normalizes (fun x => a*x^6+b*x^5+c*x^4+d*x^3+e*x^2+f*x+g)
      (.butterfly u v w z) := by
  -- The fifth power disappears when the shift cancels its coefficient.
  let t := -b/(6*a)
  have h : 6*a*t+b = 0 := by dsimp [t]; field_simp; ring
  -- Choose the lower coefficients from the translated sextic and absorb the constant in the
  -- output.
  refine ⟨(15*a*t^2+5*b*t+c)/a, (20*a*t^3+10*b*t^2+4*c*t+d)/a,
    (15*a*t^4+10*b*t^3+6*c*t^2+3*d*t+e)/a,
    (6*a*t^5+5*b*t^4+4*c*t^3+3*d*t^2+2*e*t+f)/a,
    t, a, a*t^6+b*t^5+c*t^4+d*t^3+e*t^2+f*t+g, ha, fun x => ?_⟩
  -- Multiplying back by a leaves only the fifth-degree coefficient to check.
  simp only [AForm.value, mul_add a, ← mul_assoc a (_ / a), mul_div_cancel₀ _ ha]
  linear_combination x^5*h

/-- Use pairs of real numbers for the two state coordinates. -/
abbrev Plane := ℝ × ℝ

/-- The three elementary two-variable principal potentials. The variable
order in the parabolic case exchanges x and y in the cited table. -/
def hyperbolic (p : Plane) : ℝ := p.1^3 + p.1*p.2^2
/-- The minus sign gives the cubic with three distinct real lines of zeros. -/
def elliptic (p : Plane) : ℝ := p.1^3 - p.1*p.2^2
/-- A fourth power added to the repeated factor model gives the parabolic potential. -/
def parabolic (p : Plane) : ℝ := p.1*p.2^2 + p.1^4

/-- The source transformation is an actual linear isomorphism. A nonzero
potential multiplier preserves the critical-point equations. -/
def Equivalent (F G : Plane → ℝ) : Prop :=
  ∃ (e : Plane ≃ₗ[ℝ] Plane) (k : ℝ), k ≠ 0 ∧ ∀ p, F (e p) = k*G p

/-- Compose the invertible input changes and multiply the nonzero output factors. -/
theorem Equivalent.trans {F G H : Plane → ℝ} (h : Equivalent F G) (h' : Equivalent G H) :
    Equivalent F H := by
  -- The second input transformation acts first. The two nonzero factors then multiply.
  obtain ⟨e, k, hk, he⟩ := h
  obtain ⟨d, b, hb, hd⟩ := h'
  exact ⟨d.trans e, k*b, mul_ne_zero hk hb, fun p => by
    change F (e (d p)) = _
    rw [he, hd, mul_assoc]⟩

/-- Hold x fixed, multiply y by s, then add t times x to the second coordinate. -/
def changeY (t s : ℝ) (hs : s ≠ 0) : Plane ≃ₗ[ℝ] Plane where
  toFun p := (p.1, t*p.1+s*p.2)
  invFun p := (p.1, (p.2-t*p.1)/s)
  -- Linearity comes from distributing the two coefficients. Division by s undoes the second
  -- scaling.
  map_add' p q := by ext <;> simp; ring
  map_smul' k p := by ext <;> simp; ring
  left_inv p := by ext <;> simp [hs]
  right_inv p := by ext <;> simp [mul_div_cancel₀ _ hs]

/-- Classify the cubic homogeneous part, including nongeneric strata.
The repeated-factor case admits the D₅ extension below. -/
inductive CubicType where
  | zero | triple | repeated | hyperbolic | elliptic

/-- Assign each of the five labels its polynomial, including zero and the two repeated-root
cases. -/
def CubicType.value : CubicType → Plane → ℝ
  | .zero, _ => 0
  | .triple, p => p.1^3
  | .repeated, p => p.1*p.2^2
  | .hyperbolic, p => Thom.hyperbolic p
  | .elliptic, p => Thom.elliptic p

/-- For a nonzero mixed coefficient, rescale the second variable to leave equal magnitudes or a
repeated factor. -/
private theorem diagonal (a c : ℝ) (hc : c ≠ 0) :
    ∃ j : CubicType, Equivalent (fun p => a*p.1^3 + c*p.1*p.2^2) j.value := by
  -- A missing pure cube leaves exactly the repeated factor form.
  by_cases ha : a = 0
  · refine ⟨.repeated, LinearEquiv.refl ℝ Plane, c, hc, fun p => ?_⟩
    change a*p.1^3 + c*p.1*p.2^2 = c*(p.1*p.2^2)
    rw [ha]; ring
  -- The ratio of coefficients is nonzero. Its sign decides which square root is real.
  rcases lt_or_gt_of_ne (div_ne_zero ha hc) with hn | hp
  -- A negative ratio requires the minus sign. Squaring the scale restores the desired ratio in
  -- magnitude.
  · have hs : 0 < -(a/c) := by linarith
    refine ⟨.elliptic, changeY 0 _ (Real.sqrt_pos.mpr hs).ne', a, ha, fun p => ?_⟩
    change a*p.1^3 + c*p.1*(0*p.1+Real.sqrt (-(a/c))*p.2)^2 = a*(p.1^3-p.1*p.2^2)
    rw [zero_mul, zero_add, mul_pow, Real.sq_sqrt hs.le]
    field_simp
    ring
  -- For a positive ratio use the positive square root directly to obtain the plus sign.
  · refine ⟨.hyperbolic, changeY 0 _ (Real.sqrt_pos.mpr hp).ne', a, ha, fun p => ?_⟩
    change a*p.1^3 + c*p.1*(0*p.1+Real.sqrt (a/c)*p.2)^2 = a*(p.1^3+p.1*p.2^2)
    rw [zero_mul, zero_add, mul_pow, Real.sq_sqrt hp.le]
    field_simp

/-- If the first coordinate divides the cubic, complete the square in the other coordinate or
handle a missing square term. -/
private theorem factored (a b c : ℝ) :
    ∃ j : CubicType, Equivalent (fun p => a*p.1^3 + b*p.1^2*p.2 + c*p.1*p.2^2) j.value := by
  -- Without the mixed square the remaining terms have a common square factor.
  by_cases hc : c = 0
  · by_cases hb : b = 0
    -- If the mixed term also vanishes only zero or a pure cube remains.
    · by_cases ha : a = 0
      · refine ⟨.zero, LinearEquiv.refl ℝ Plane, 1, one_ne_zero, fun p => ?_⟩
        simp [ha, hb, hc, CubicType.value]
      · refine ⟨.triple, LinearEquiv.refl ℝ Plane, a, ha, fun p => ?_⟩
        simp [hb, hc, CubicType.value]
    -- Exchange coordinates and cancel the pure cube by a shear. The mixed coefficient is nonzero
    -- here.
    · refine ⟨.repeated, (LinearEquiv.prodComm ℝ ℝ ℝ).trans (changeY (-a/b) 1 one_ne_zero),
        b, hb, fun p => ?_⟩
      change a*p.2^3 + b*p.2^2*(-a/b*p.2+1*p.1) + c*p.2*(-a/b*p.2+1*p.1)^2 = b*(p.1*p.2^2)
      rw [hc, zero_mul, zero_mul, add_zero]
      field_simp
      ring
  -- Otherwise complete the square. This shear kills the term linear in the second coordinate.
  · let t := -b/(2*c)
    have ht : 2*c*t+b = 0 := by dsimp [t]; field_simp; ring
    -- Classify the diagonal expression, then compose its input change with the shear.
    obtain ⟨j,hj⟩ := diagonal (a+b*t+c*t^2) c hc
    refine ⟨j, Equivalent.trans ?_ hj⟩
    refine ⟨changeY t 1 one_ne_zero, 1, one_ne_zero, fun p => ?_⟩
    change a*p.1^3 + b*p.1^2*(t*p.1+1*p.2) + c*p.1*(t*p.1+1*p.2)^2 = _
    linear_combination p.1^2*p.2*ht

/-- A real cubic of degree three has a real root because the leading term controls both tails. -/
theorem cubic_root (a b c d : ℝ) (hd : d ≠ 0) :
    ∃ t : ℝ, a+b*t+c*t^2+d*t^3=0 := by
  -- Divide by the leading coefficient. Pick a radius exceeding the sum of the three
  -- coefficient magnitudes.
  let u := a/d
  let v := b/d
  let w := c/d
  let R := |u| + |v| + |w| + 1
  have hr : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg u, abs_nonneg v, abs_nonneg w]
  have hr0 : 0 ≤ R := by linarith
  have hr2 : R ≤ R^2 := by nlinarith
  -- At either endpoint use the triangle inequality to bound the lower terms.
  have hb (x : ℝ) (hx : |x| = R) : |u+v*x+w*x^2| ≤ R^3 := by
    calc
      _ ≤ |u|+|v*x|+|w*x^2| := (abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      _ = |u|+|v| * R+|w| * R^2 := by rw [abs_mul, abs_mul, abs_pow, hx]
      -- The radius is at least one, so its square bounds both one and the radius.
      _ ≤ |u| * R^2 + |v| * R^2 + |w| * R^2 := by
        have hu := mul_le_mul_of_nonneg_left (hr.trans hr2) (abs_nonneg u)
        have hv := mul_le_mul_of_nonneg_left hr2 (abs_nonneg v)
        linarith
      -- The coefficient sum is bounded by the radius, giving the cubic bound after multiplication.
      _ ≤ R^3 := by
        have hR : |u| + |v| + |w| + 1 = R := rfl
        have := mul_le_mul_of_nonneg_right
          (show |u| + |v| + |w| ≤ R by linarith) (sq_nonneg R)
        linarith
  -- At opposite endpoints the cubic terms have opposite signs and dominate the remaining
  -- terms.
  let f (x : ℝ) := u+v*x+w*x^2+x^3
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hl : f (-R) ≤ 0 := by
    dsimp [f]
    linarith [(abs_le.mp (hb (-R) (by rw [abs_neg, abs_of_nonneg hr0]))).2]
  have hu : 0 ≤ f R := by
    dsimp [f]
    linarith [(abs_le.mp (hb R (abs_of_nonneg hr0))).1]
  -- The intermediate value theorem now gives a zero. Restore the original leading coefficient.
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
  -- If the last coefficient vanishes the first coordinate already divides every term.
  by_cases hd : d = 0
  · simpa only [hd, zero_mul, add_zero] using factored a b c
  -- Otherwise find a zero direction in the chart where the first coordinate is one.
  obtain ⟨t, ht⟩ := cubic_root a b c d hd
  obtain ⟨j, hj⟩ := factored d (c+3*d*t) (b+2*c*t+3*d*t^2)
  refine ⟨j, Equivalent.trans ?_ hj⟩
  -- Exchange and shear the variables so this direction kills the pure cube of the second
  -- coordinate.
  refine ⟨(LinearEquiv.prodComm ℝ ℝ ℝ).trans (changeY t 1 one_ne_zero), 1, one_ne_zero, fun p => ?_⟩
  change a*p.2^3 + b*p.2^2*(t*p.2+1*p.1) + c*p.2*(t*p.2+1*p.1)^2 + d*(t*p.2+1*p.1)^3 = _
  linear_combination p.2^3*ht

/-- The cubic term a*x*y^2 has repeated line y = 0. Adding b*x^4 gives the parabolic
umbilic when both coefficients are nonzero. -/
theorem parabolic_normal (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Equivalent (fun p => a*p.1*p.2^2+b*p.1^4) parabolic := by
  -- Choose a common scale that makes the cubic and quartic coefficients equal after rescaling.
  let t := a/b
  have ht : t ≠ 0 := div_ne_zero ha hb
  have h : b*t = a := mul_div_cancel₀ _ hb
  -- Two swaps let the same one-coordinate map scale both axes. The output factor is nonzero.
  let e := changeY 0 t ht
  let s := LinearEquiv.prodComm ℝ ℝ ℝ
  refine ⟨((e.trans s).trans e).trans s, a*t^3, mul_ne_zero ha (pow_ne_zero _ ht), fun p => ?_⟩
  change a*(0*(0*p.1+t*p.2)+t*p.1)*(0*p.1+t*p.2)^2 +
    b*(0*(0*p.1+t*p.2)+t*p.1)^4 = a*t^3*(p.1*p.2^2+p.1^4)
  linear_combination t^3*p.1^4*h

/-- A single zero line cannot be mapped onto three distinct zero lines. -/
theorem distinct_umbilics : ¬ Equivalent hyperbolic elliptic := by
  rintro ⟨e, k, _, he⟩
  -- The hyperbolic cubic factors as the first coordinate times a sum of squares.
  have hy (v : Plane) (hv : hyperbolic v = 0) : v.1 = 0 := by
    have hp : v.1 * (v.1^2 + v.2^2) = 0 := by unfold hyperbolic at hv; linarith
    rcases mul_eq_zero.mp hp with hf | hf
    · exact hf
    · nlinarith [sq_nonneg v.2]
  -- Two independent zeros of the elliptic cubic must map into the same vertical line.
  have hu : (e (0,1)).1 = 0 := hy _ (by rw [he]; norm_num [elliptic])
  have hv : (e (1,1)).1 = 0 := hy _ (by rw [he]; norm_num [elliptic])
  -- By subtraction the other coordinate vector maps there too.
  have hw : (e (1,0)).1 = 0 := by
    rw [show ((1,0) : Plane) = (1,1)-(0,1) by ext <;> norm_num, map_sub, Prod.fst_sub, hv, hu,
      sub_zero]
  -- Surjectivity requires an image with first coordinate one, impossible for a linear
  -- combination of these images.
  obtain ⟨⟨x,y⟩, hx⟩ := e.surjective (1,0)
  have eq : ((x,y) : Plane) = x • ((1,0) : Plane) + y • ((0,1) : Plane) := by ext <;> simp
  rw [eq, map_add, map_smul, map_smul] at hx
  have h := congrArg Prod.fst hx
  simp [hw, hu] at h

/-- A cusp potential with conventional factors to simplify the gradient. -/
def cusp (a b x : ℝ) : ℝ := x^4/4 + a*x^2/2 + b*x

/-- Differentiate the scaled quartic term by term to obtain the cubic equation for a critical
point. -/
theorem cusp_deriv (a b : ℝ) : deriv (cusp a b) = fun x => x^3 + a*x + b := by
  funext x
  -- The denominators cancel the degree factors on differentiating the fourth and second
  -- powers.
  have h := (((hasDerivAt_id' x).pow 4).div_const 4).add
    ((((hasDerivAt_id' x).pow 2).const_mul a).div_const 2)
  unfold cusp
  -- Add the linear contribution and collect the coefficients of the critical equation.
  have h' : HasDerivAt (fun x => x^4/4 + a*x^2/2 + b*x) _ x := h.add ((hasDerivAt_id' x).const_mul b)
  rw [h'.deriv]
  ring

/-- Differentiating again gives the quadratic test for degeneracy at a critical point. -/
theorem cusp_deriv2 (a b : ℝ) : deriv (deriv (cusp a b)) = fun x => 3*x^2+a := by
  -- Differentiate the explicit cubic. The constant disappears and the linear term contributes
  -- a.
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
  -- Reduce both derivative conditions to polynomial equations.
  rw [cusp_deriv2, cusp_deriv]
  constructor
  · rintro ⟨x, h, h'⟩
    dsimp only at h h'
    -- Solve for the parameters in terms of the common root and substitute to obtain the
    -- discriminant equation.
    have ha : a = -3*x^2 := by linarith
    have hb : b = 2*x^3 := by rw [ha] at h; linarith
    rw [ha, hb]
    ring
  · intro h
    -- If a vanishes, the discriminant forces b to vanish and the origin works.
    by_cases ha : a = 0
    · have hb : b = 0 := by rw [ha] at h; nlinarith
      use 0
      simp [ha,hb]
    -- Otherwise the two derivative equations suggest a candidate with denominator twice a.
    · use -3*b/(2*a)
      constructor
      -- Clear this nonzero denominator. Both residuals are multiples of the given discriminant.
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
  -- One translation links the two square coefficients. The other removes the mixed term.
  let t := -(s*a+c)/(4*s)
  let u := -b/(2*s)
  have ht : 4*s*t+s*a+c=0 := by dsimp [t]; field_simp; ring
  have hu : 2*s*u+b=0 := by dsimp [u]; field_simp; ring
  -- Choose the remaining controls by expansion. The two shift equations cancel the residual
  -- terms.
  refine ⟨t, u, 3*t+a, 3*t^2+s*u^2+2*a*t+b*u+d, 2*s*t*u+b*t+2*c*u+e, fun x y => ?_⟩
  linear_combination y^2*ht + x*y*hu

/-- Perturb the parabolic principal part by a*x^3 and terms of degree at most two.
Translation removes the added x^3 and x*y terms and retains x*y^2. -/
theorem d5_unfolding (a b c d e f g : ℝ) :
    let F := fun x y : ℝ => x^4 + x*y^2 + a*x^3 + b*x^2 + c*x*y + d*y^2 + e*x + f*y + g
    ∃ t u l m n r : ℝ, ∀ x y : ℝ, F (x+t) (y+u) =
      parabolic (x,y) + l*x^2 + m*y^2 + n*x + r*y + F t u := by
  -- Translating the first variable removes its cube. Translating the second eliminates the
  -- mixed term of degree two.
  let t := -a/4
  let u := -c/2
  have ht : 4*t+a=0 := by dsimp [t]; ring
  have hu : 2*u+c=0 := by dsimp [u]; ring
  -- Read the square and linear coefficients from the expansion and move the constant into the
  -- output.
  refine ⟨t, u, 6*t^2+3*a*t+b, t+d, 4*t^3+u^2+3*a*t^2+2*b*t+c*u+e,
    2*t*u+c*t+2*d*u+f, fun x y => ?_⟩
  simp only [parabolic]
  linear_combination x^3*ht + x*y*hu

end CrossMath.Thom
