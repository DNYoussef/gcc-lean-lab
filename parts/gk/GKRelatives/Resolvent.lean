import GKRelatives.Operational

/-!
# Inverting the first-order Mikusiński resolvent

The operator field uses polynomial signals, but its quotients may describe
nonpolynomial time functions. Here the convolution equation for a concrete
fraction is equivalent to the initial-value problem among *all* continuous
real functions. We invert it and prove uniqueness by an integrating factor.
The equations and uniqueness are on the real line with oriented integrals from 0. The response formula restricts to nonnegative time. A separate one-sided uniqueness theorem is outside this file.

Here J means integration from zero. A fraction supplies a numerator and
denominator but does not by itself say which continuous function realizes it.
We require convolution by the denominator to give the numerator. For this
fraction that requirement recovers both the differential equation and the
initial value. The argument involves no division by the parameter a.

In the proof of (12) in [Okamoto1979], pp. 3-4, convolving the kernel
1-a*t with exp(a*t) gives t (zero forcing and initial value one). Here the
forcing may be a polynomial signal. We first solve for continuous forcing,
then show which field quotient that solution realizes.

References
* [Okamoto1979] S. Okamoto, "A Simplified Derivation of Mikusinski's Operational Calculus", Proc. Japan
  Acad. Ser. A 55, 1979, doi:10.3792/pjaa.55.1.
-/
noncomputable section
open Polynomial MeasureTheory
namespace GK.Operational

/-- J accumulates the forcing from zero, with the sign of the interval preserved for negative times. -/
def J (f : ℝ → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..t, f u

variable {y f : ℝ → ℝ} {a c : ℝ}

/-- A zero interval gives no accumulated input, so it cannot change the prescribed initial value. -/
@[simp] theorem J_zero (f : ℝ → ℝ) : J f 0 = 0 := by simp [J]

/-- The fundamental theorem of calculus recovers a continuous input from its primitive. -/
theorem J_deriv (h : Continuous f) (t : ℝ) : HasDerivAt (J f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

/-- Differentiability of the primitive ensures that the next integration is allowed. -/
theorem J_cont (h : Continuous f) : Continuous (J f) :=
  continuous_iff_continuousAt.mpr fun t => (J_deriv h t).continuousAt

/-- Scale out the homogeneous exponential, accumulate the scaled input and restore the exponential. -/
def response (a c : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  Real.exp (a*t) * (c + J (fun u => Real.exp (-(a*u))*f u) t)

/-- At zero the scale is one and the integral vanishes, leaving the initial value. -/
@[simp] theorem response_zero (a c : ℝ) (f : ℝ → ℝ) : response a c f 0 = c := by
  simp [response]

/-- The product rule recovers the first-order equation when the forcing is continuous. -/
theorem response_deriv (a c : ℝ) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (response a c f) (a * response a c f t + f t) t := by
  -- The weighted forcing is continuous, so differentiation cancels its integration.
  have hk : Continuous (fun u => Real.exp (-(a*u))*f u) := by fun_prop
  apply ((((hasDerivAt_id' t).const_mul a).exp).mul ((J_deriv hk t).const_add c)).congr_deriv
  -- The two exponential factors are reciprocals. Distributivity leaves a times the response plus f.
  rw [response, ← mul_assoc (Real.exp _) (Real.exp _), Real.exp_neg,
    mul_inv_cancel₀ (Real.exp_pos _).ne']
  ring

/-- Separate the free response from the convolution of the input with the exponential kernel. -/
theorem response_integral (a c t : ℝ) (f : ℝ → ℝ) :
    response a c f t = Real.exp (a*t)*c +
      ∫ u in (0:ℝ)..t, Real.exp (a*(t-u))*f u := by
  -- Move the time-dependent constant inside the integral and combine the exponents.
  rw [response, mul_add, J, ← intervalIntegral.integral_const_mul]
  simp only [mul_sub, Real.exp_sub, div_eq_mul_inv, Real.exp_neg, mul_assoc]

/-- Any solution with the same initial value and continuous forcing equals the integrating-factor
    response. -/
theorem response_unique (h0 : y 0 = c) (hd : ∀ t, HasDerivAt y (a * y t + f t) t)
    (hf : Continuous f) : y = response a c f := by
  have hk : Continuous (fun u => Real.exp (-(a*u))*f u) := by fun_prop
  -- The derivative of the exponential contributes exactly the negative of the feedback term.
  have he (t : ℝ) : HasDerivAt (fun u => Real.exp (-(a*u))*y u) (Real.exp (-(a*t))*f t) t := by
    apply ((((hasDerivAt_id' t).const_mul a).fun_neg.exp).fun_mul (hd t)).congr_deriv
    ring
  funext t
  -- Integrate the weighted derivative from zero to recover the difference of endpoint values.
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s)
    (hk.intervalIntegrable 0 t)
  -- Substitute the initial condition. The exponential is positive, so undoing the scale is valid.
  rw [response, J, hi, h0, mul_zero, neg_zero, Real.exp_zero, one_mul,
    add_sub_cancel, Real.exp_neg, mul_inv_cancel_left₀ (Real.exp_pos _).ne']

/-- The code for the kernel 1-a*t has constant term one and linear coefficient -a. -/
def denomCode (a : ℝ) : ℝ[X] := 1 + C (-a) * X

/-- The numerator integrates the initial constant once and the forcing twice, both from zero. -/
def numerCode (c : ℝ) (p : ℝ[X]) : ℝ[X] := X * (C c + X * p)

/-- At time zero the denominator signal takes value one, which rules out the zero code. -/
theorem denom_ne (a : ℝ) : denomCode a ≠ 0 := by
  intro h
  have he := congrArg (fun p => signal p 0) h
  simp [denomCode, signal_add, signal_C_mul] at he

/-- Clearing the differentiation operator gives a fraction of two genuine signal operators. -/
theorem resolvent_fraction (a c : ℝ) (p : ℝ[X]) :
    op (numerCode c p) / op (denomCode a) = (op p + scalar c) / (s - scalar a) := by
  -- Both denominators are nonzero. Cross-multiply before converting the codes into integrals.
  rw [div_eq_div_iff (op_ne_zero (denom_ne a)) (s_sub_scalar_ne_zero a)]
  have ho : op (C c) = scalar c * op 1 := by simpa only [mul_one] using op_C_mul c 1
  rw [numerCode, op_integral, op_add, ho, op_integral, denomCode, op_add, op_C_mul]
  -- The ramp represents two integrations of the operator unit, so the powers now match.
  have hx : op X = op 1 * op 1 := by simpa only [mul_one] using op_integral 1
  have hn : scalar (-a) = -scalar a := by simp [scalar]
  rw [hx, hn]
  -- Differentiating the integral from zero recovers its input, so the product of the two operators is
  -- one.
  linear_combination (scalar c * op 1 + op 1 * op p) * s_integrator

/-- Convolution by the denominator code is J - a J². -/
theorem denom_convolution (a : ℝ) (hy : Continuous y) (t : ℝ) :
    (∫ u in (0:ℝ)..t, signal (denomCode a) (t-u)*y u) = J y t - a*J (J y) t := by
  -- Choose a primitive whose endpoint term (u-t) vanishes at t.
  let F := fun u => J y u + a*((u-t)*J y u - J (J y) u)
  have he (u : ℝ) : HasDerivAt F (signal (denomCode a) (t-u)*y u) u := by
    -- The product rule gives an extra J y. Subtracting its primitive cancels that term.
    have h := J_deriv hy u
    apply (h.add (((((hasDerivAt_id' u).sub_const t).mul h).sub
      (J_deriv (J_cont hy) u)).const_mul a)).congr_deriv
    -- The remaining multiplier is 1-a*(t-u), exactly the denominator signal at the time lag.
    rw [denomCode, signal_add, signal_one, signal_C_mul, (ramp_solution 0).2.1]
    ring
  -- Continuity allows endpoint evaluation. All primitives vanish at the lower endpoint.
  have hc : Continuous (fun u => signal (denomCode a) (t-u)*y u) :=
    ((continuous_signal _).comp (continuous_const.sub continuous_id)).mul hy
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => he u) (hc.intervalIntegrable 0 t)]
  simp [F, sub_eq_add_neg]

/-- A witnessed quotient acts by convolving the denominator with the sought signal. -/
def Resolves (a c : ℝ) (p : ℝ[X]) (y : ℝ → ℝ) : Prop :=
  Continuous y ∧ ∀ t, (∫ u in (0:ℝ)..t, signal (denomCode a) (t-u)*y u) =
    signal (numerCode c p) t

/-- The convolution identity for continuous y is equivalent to the prescribed value and evolution law.
-/
theorem resolves_iff (a c : ℝ) (p : ℝ[X]) (y : ℝ → ℝ) :
    Resolves a c p y ↔ y 0 = c ∧ ∀ t, HasDerivAt y (a*y t + signal p t) t := by
  -- First differentiate each shifted polynomial once so the input can be recovered in two stages.
  have hs (t : ℝ) : HasDerivAt (signal (numerCode c p)) (c + signal (X*p) t) t := by
    have h := signal_hasDerivAt (numerCode c p) t
    rw [numerCode, divX_X_mul, signal_add, signal_C] at h
    exact h
  have hp (t : ℝ) : HasDerivAt (signal (X*p)) (signal p t) t := by
    have h := signal_hasDerivAt (X*p) t
    rw [divX_X_mul] at h
    exact h
  constructor
  · rintro ⟨hy,h⟩
    -- Replace convolution by the difference of two primitives, even before y is known differentiable.
    have he : (fun t => J y t - a*J (J y) t) = signal (numerCode c p) :=
      funext fun t => (denom_convolution a hy t).symm.trans (h t)
    have hval : y = fun t => a * J y t + (c + signal (X*p) t) := by
      funext t
      -- Compare derivatives of the same function. Solving the resulting scalar equality isolates y.
      have hd := (J_deriv hy t).fun_sub ((J_deriv (J_cont hy) t).const_mul a)
      rw [he] at hd
      linarith [hd.unique (hs t)]
    -- At zero the primitives vanish. At arbitrary times the right side is now differentiable.
    constructor
    · simpa using congrFun hval 0
    · intro t
      have hd := ((J_deriv hy t).const_mul a).fun_add ((hp t).const_add c)
      rw [← hval] at hd
      exact hd
  · rintro ⟨h0,hd⟩
    -- Conversely, a differentiable solution is continuous and can be integrated.
    have hy : Continuous y := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
    have hval (t : ℝ) : y t - a * J y t = c + signal (X*p) t := by
      -- Subtract a times the primitive of y. Its derivative cancels the feedback term.
      have he (s : ℝ) : HasDerivAt (fun u => y u - a * J y u) (signal p s) s := by
        apply ((hd s).sub ((J_deriv hy s).const_mul a)).congr_deriv
        ring
      -- Integrate the forcing and use the initial datum to fix the integration constant.
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s)
        ((continuous_signal p).intervalIntegrable 0 t)
      rw [primitive, h0, J_zero, mul_zero, sub_zero] at hi
      linarith
    refine ⟨hy,fun t => ?_⟩
    rw [denom_convolution a hy t]
    -- The residual has derivative zero by the identity just proved.
    let F := fun s => J y s - a * J (J y) s - signal (numerCode c p) s
    have hz (s : ℝ) : HasDerivAt F 0 s := by
      apply (((J_deriv hy s).sub ((J_deriv (J_cont hy) s).const_mul a)).sub (hs s)).congr_deriv
      rw [hval, sub_self]
    -- Evaluate the constant residual at zero. Each term vanishes there.
    have hh := is_const_of_deriv_eq_zero (fun u => (hz u).differentiableAt)
      (fun u => (hz u).deriv) t 0
    simpa [F, numerCode, sub_eq_zero] using hh

/-- The response is the sole continuous solution to the witnessed quotient equation. -/
theorem resolvent_unique (a c : ℝ) (p : ℝ[X]) :
    ∃! y, Resolves a c p y := by
  -- Existence uses the explicit response for the continuous polynomial signal.
  refine ⟨response a c (signal p), (resolves_iff ..).mpr ⟨response_zero ..,
    response_deriv a c (continuous_signal p)⟩, ?_⟩
  intro y hy
  -- Turn any other witness into a solution of the same initial-value problem and apply uniqueness.
  obtain ⟨h0,hd⟩ := (resolves_iff ..).mp hy
  exact response_unique h0 hd (continuous_signal p)

end GK.Operational
