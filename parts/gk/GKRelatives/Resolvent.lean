import GKRelatives.Operational

/-!
# Inverting the first-order Mikusiński resolvent

The operator field uses polynomial signals, but its quotients may describe
nonpolynomial time functions. Here the convolution equation for a concrete
fraction is equivalent to the initial-value problem among *all* continuous
real functions. We invert it and prove uniqueness by an integrating factor.
We use oriented integrals from 0, so restriction to nonnegative time is immediate.
-/
noncomputable section
open Polynomial MeasureTheory
namespace GK.Operational

def J (f : ℝ → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..t, f u

variable {y f : ℝ → ℝ} {a c : ℝ}

@[simp] theorem J_zero (f : ℝ → ℝ) : J f 0 = 0 := by simp [J]

theorem J_deriv (h : Continuous f) (t : ℝ) : HasDerivAt (J f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem J_cont (h : Continuous f) : Continuous (J f) :=
  continuous_iff_continuousAt.mpr fun t => (J_deriv h t).continuousAt

def response (a c : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  Real.exp (a*t) * (c + J (fun u => Real.exp (-(a*u))*f u) t)

@[simp] theorem response_zero (a c : ℝ) (f : ℝ → ℝ) : response a c f 0 = c := by
  simp [response]

theorem response_deriv (a c : ℝ) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (response a c f) (a * response a c f t + f t) t := by
  have hk : Continuous (fun u => Real.exp (-(a*u))*f u) := by fun_prop
  apply ((((hasDerivAt_id' t).const_mul a).exp).mul ((J_deriv hk t).const_add c)).congr_deriv
  rw [response, ← mul_assoc (Real.exp _) (Real.exp _), Real.exp_neg,
    mul_inv_cancel₀ (Real.exp_pos _).ne']
  ring

theorem response_integral (a c t : ℝ) (f : ℝ → ℝ) :
    response a c f t = Real.exp (a*t)*c +
      ∫ u in (0:ℝ)..t, Real.exp (a*(t-u))*f u := by
  rw [response, mul_add, J, ← intervalIntegral.integral_const_mul]
  simp only [mul_sub, Real.exp_sub, div_eq_mul_inv, Real.exp_neg, mul_assoc]

theorem response_unique (h0 : y 0 = c) (hd : ∀ t, HasDerivAt y (a * y t + f t) t)
    (hf : Continuous f) : y = response a c f := by
  have hk : Continuous (fun u => Real.exp (-(a*u))*f u) := by fun_prop
  have he (t : ℝ) : HasDerivAt (fun u => Real.exp (-(a*u))*y u) (Real.exp (-(a*t))*f t) t := by
    apply ((((hasDerivAt_id' t).const_mul a).fun_neg.exp).fun_mul (hd t)).congr_deriv
    ring
  funext t
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s)
    (hk.intervalIntegrable 0 t)
  rw [response, J, hi, h0, mul_zero, neg_zero, Real.exp_zero, one_mul,
    add_sub_cancel, Real.exp_neg, mul_inv_cancel_left₀ (Real.exp_pos _).ne']

def denomCode (a : ℝ) : ℝ[X] := 1 + C (-a) * X

def numerCode (c : ℝ) (p : ℝ[X]) : ℝ[X] := X * (C c + X * p)

theorem denom_ne (a : ℝ) : denomCode a ≠ 0 := by
  intro h
  have he := congrArg (fun p => signal p 0) h
  simp [denomCode, signal_add, signal_C_mul] at he

theorem resolvent_fraction (a c : ℝ) (p : ℝ[X]) :
    op (numerCode c p) / op (denomCode a) = (op p + scalar c) / (s - scalar a) := by
  rw [div_eq_div_iff (op_ne_zero (denom_ne a)) (s_sub_scalar_ne_zero a)]
  have ho : op (C c) = scalar c * op 1 := by simpa only [mul_one] using op_C_mul c 1
  rw [numerCode, op_integral, op_add, ho, op_integral, denomCode, op_add, op_C_mul]
  have hx : op X = op 1 * op 1 := by simpa only [mul_one] using op_integral 1
  have hn : scalar (-a) = -scalar a := by simp [scalar]
  rw [hx, hn]
  linear_combination (scalar c * op 1 + op 1 * op p) * s_integrator

/-- Convolution by the denominator code is J - a J². -/
theorem denom_convolution (a : ℝ) (hy : Continuous y) (t : ℝ) :
    (∫ u in (0:ℝ)..t, signal (denomCode a) (t-u)*y u) = J y t - a*J (J y) t := by
  let F := fun u => J y u + a*((u-t)*J y u - J (J y) u)
  have he (u : ℝ) : HasDerivAt F (signal (denomCode a) (t-u)*y u) u := by
    have h := J_deriv hy u
    apply (h.add (((((hasDerivAt_id' u).sub_const t).mul h).sub
      (J_deriv (J_cont hy) u)).const_mul a)).congr_deriv
    rw [denomCode, signal_add, signal_one, signal_C_mul, (ramp_solution 0).2.1]
    ring
  have hc : Continuous (fun u => signal (denomCode a) (t-u)*y u) :=
    ((continuous_signal _).comp (continuous_const.sub continuous_id)).mul hy
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => he u) (hc.intervalIntegrable 0 t)]
  simp [F, sub_eq_add_neg]

/-- A witnessed quotient acts by convolving the denominator with the sought signal. -/
def Resolves (a c : ℝ) (p : ℝ[X]) (y : ℝ → ℝ) : Prop :=
  Continuous y ∧ ∀ t, (∫ u in (0:ℝ)..t, signal (denomCode a) (t-u)*y u) =
    signal (numerCode c p) t

theorem resolves_iff (a c : ℝ) (p : ℝ[X]) (y : ℝ → ℝ) :
    Resolves a c p y ↔ y 0 = c ∧ ∀ t, HasDerivAt y (a*y t + signal p t) t := by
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
    have he : (fun t => J y t - a*J (J y) t) = signal (numerCode c p) :=
      funext fun t => (denom_convolution a hy t).symm.trans (h t)
    have hval : y = fun t => a * J y t + (c + signal (X*p) t) := by
      funext t
      have hd := (J_deriv hy t).fun_sub ((J_deriv (J_cont hy) t).const_mul a)
      rw [he] at hd
      linarith [hd.unique (hs t)]
    constructor
    · simpa using congrFun hval 0
    · intro t
      have hd := ((J_deriv hy t).const_mul a).fun_add ((hp t).const_add c)
      rw [← hval] at hd
      exact hd
  · rintro ⟨h0,hd⟩
    have hy : Continuous y := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
    have hval (t : ℝ) : y t - a * J y t = c + signal (X*p) t := by
      have he (s : ℝ) : HasDerivAt (fun u => y u - a * J y u) (signal p s) s := by
        apply ((hd s).sub ((J_deriv hy s).const_mul a)).congr_deriv
        ring
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s)
        ((continuous_signal p).intervalIntegrable 0 t)
      rw [primitive, h0, J_zero, mul_zero, sub_zero] at hi
      linarith
    refine ⟨hy,fun t => ?_⟩
    rw [denom_convolution a hy t]
    let F := fun s => J y s - a * J (J y) s - signal (numerCode c p) s
    have hz (s : ℝ) : HasDerivAt F 0 s := by
      apply (((J_deriv hy s).sub ((J_deriv (J_cont hy) s).const_mul a)).sub (hs s)).congr_deriv
      rw [hval, sub_self]
    have hh := is_const_of_deriv_eq_zero (fun u => (hz u).differentiableAt)
      (fun u => (hz u).deriv) t 0
    simpa [F, numerCode, sub_eq_zero] using hh

theorem resolvent_unique (a c : ℝ) (p : ℝ[X]) :
    ∃! y, Resolves a c p y := by
  refine ⟨response a c (signal p), (resolves_iff ..).mpr ⟨response_zero ..,
    response_deriv a c (continuous_signal p)⟩, ?_⟩
  intro y hy
  obtain ⟨h0,hd⟩ := (resolves_iff ..).mp hy
  exact response_unique h0 hd (continuous_signal p)

end GK.Operational
