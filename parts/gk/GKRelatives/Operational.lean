import GrossmanKatz
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.Localization.FractionRing

/-!
# A Mikusiński field for polynomial signals

A code `p : ℝ[X]` has time-domain signal `∑ pₙ tⁿ/n!`.  The factor `X` in
`convolve p q = X * p * q` is forced by ordinary Volterra convolution.
The corresponding operational field is the fraction field of the polynomial
ring.  Every element is a quotient of two signal operators.  The unit
operator is distinct from the operator of the constant-one signal.

The development is restricted to polynomial signals. It proves the absence
of convolution zero divisors on that class directly. It makes no assumption
about the Titchmarsh theorem for more general functions.
-/

noncomputable section
open Polynomial MeasureTheory
open scoped Nat Polynomial
namespace GK.Operational

/-- Exponential generating polynomial of the initial derivatives. -/
def signal (p : ℝ[X]) (t : ℝ) : ℝ := p.sum fun k a => a * t ^ k / (k ! : ℝ)

theorem signal_monomial (n : ℕ) (a t : ℝ) :
    signal (monomial n a) t = a * t^n / (n ! : ℝ) := by
  unfold signal
  rw [sum_monomial_index _ _ (by simp)]

@[simp] theorem signal_C (a t : ℝ) : signal (C a) t = a := by
  rw [← monomial_zero_left, signal_monomial]
  simp

@[simp] theorem signal_zero (t : ℝ) : signal 0 t = 0 := by simp [signal]

@[simp] theorem signal_one (t : ℝ) : signal 1 t = 1 := by
  rw [← C_1, signal_C]

theorem signal_add (p q : ℝ[X]) (t : ℝ) : signal (p+q) t = signal p t + signal q t := by
  unfold signal
  apply sum_add_index
  · simp
  · intros
    ring

theorem signal_C_mul (a : ℝ) (p : ℝ[X]) (t : ℝ) : signal (C a * p) t = a * signal p t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, signal_add, signal_add, hp, hq, mul_add]
  | monomial n b =>
    rw [← monomial_zero_left, monomial_mul_monomial, zero_add, signal_monomial, signal_monomial]
    ring

@[simp] theorem signal_at_zero (p : ℝ[X]) : signal p 0 = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [signal_add, hp, hq, coeff_add]
  | monomial n b =>
    cases n with
    | zero => simp
    | succ n => simp [signal_monomial, coeff_monomial]

/-- Dropping the first coefficient differentiates the represented function. -/
theorem signal_hasDerivAt (p : ℝ[X]) (t : ℝ) :
    HasDerivAt (signal p) (signal p.divX t) t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [divX_add, signal_add, show signal (p+q) = fun u => signal p u + signal q u from
      funext (signal_add p q)]
    exact hp.add hq
  | monomial n a =>
    cases n with
    | zero =>
      simp only [monomial_zero_left, divX_C, signal_zero]
      rw [show signal (C a) = fun _ => a from funext (signal_C a)]
      exact hasDerivAt_const _ _
    | succ n =>
      have hd : (monomial (n+1) a).divX = monomial n a := by
        rw [← monomial_mul_X]
        ext
        rw [coeff_divX, coeff_mul_X]
      rw [hd, signal_monomial, show signal (monomial (n+1) a) =
        fun u => a * u^(n+1) / ((n+1)! : ℝ) from funext (signal_monomial _ _)]
      apply ((((hasDerivAt_id' t).pow (n+1)).const_mul a).div_const _).congr_deriv
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.add_sub_cancel, mul_one]
      have hf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp <;> ring

theorem continuous_signal (p : ℝ[X]) : Continuous (signal p) :=
  continuous_iff_continuousAt.mpr fun t => (signal_hasDerivAt p t).continuousAt

/-- Signals are determined by their restrictions to nonnegative times. -/
theorem signal_ext {p q : ℝ[X]} (h : ∀ t : ℝ, 0 ≤ t → signal p t = signal q t) : p = q := by
  apply Polynomial.ext
  intro n
  induction n generalizing p q with
  | zero => simpa only [signal_at_zero] using h 0 le_rfl
  | succ n ih =>
    rw [← coeff_divX, ← coeff_divX]
    apply ih
    have hpos (t : ℝ) (ht : 0 < t) : signal p.divX t = signal q.divX t := by
      have he : signal p =ᶠ[nhds t] signal q := by
        filter_upwards [lt_mem_nhds ht] with u hu using h u hu.le
      exact ((signal_hasDerivAt p t).congr_of_eventuallyEq he.symm).unique (signal_hasDerivAt q t)
    exact fun t ht => Set.EqOn.closure (show Set.EqOn (signal p.divX) (signal q.divX)
      (Set.Ioi 0) from fun x hx => hpos x hx)
      (continuous_signal _) (continuous_signal _)
      (show t ∈ closure (Set.Ioi (0:ℝ)) by rw [closure_Ioi]; exact ht)

@[simp] theorem divX_X_mul (p : ℝ[X]) : (X * p).divX = p := by
  ext
  rw [coeff_divX, coeff_X_mul]

theorem primitive (p : ℝ[X]) (t : ℝ) :
    (∫ x in (0:ℝ)..t, signal p x) = signal (X * p) t := by
  have hd (x : ℝ) : HasDerivAt (signal (X*p)) (signal p x) x := by
    have h := signal_hasDerivAt (X*p) x
    rw [divX_X_mul] at h
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((continuous_signal p).intervalIntegrable _ _), signal_at_zero, coeff_X_mul_zero, sub_zero]

/-- Polynomial code for ordinary causal convolution. -/
def convolve (p q : ℝ[X]) : ℝ[X] := X * p * q

/-- The represented operation is the actual convolution integral. -/
theorem signal_convolve (p q : ℝ[X]) (t : ℝ) :
    signal (convolve p q) t = ∫ x in (0:ℝ)..t, signal p (t-x) * signal q x := by
  induction p using Polynomial.induction_on generalizing q with
  | C a =>
    simp only [signal_C, intervalIntegral.integral_const_mul, primitive]
    rw [← signal_C_mul]
    unfold convolve
    ring_nf
  | add p r hp hr =>
    have hint (s : ℝ[X]) : IntervalIntegrable
        (fun x : ℝ => signal s (t-x) * signal q x) volume 0 t :=
      (((continuous_signal s).comp (continuous_const.sub continuous_id')).mul
        (continuous_signal q)).intervalIntegrable _ _
    have he : convolve (p+r) q = convolve p q + convolve r q := by
      unfold convolve
      ring
    simp only [he, signal_add, hp, hr, add_mul]
    rw [intervalIntegral.integral_add (hint p) (hint r)]
  | monomial n a ih =>
    let p := C a * X^n
    have hf (x : ℝ) : HasDerivAt (fun y => signal (X * p) (t-y)) (-signal p (t-x)) x := by
      have hd := (signal_hasDerivAt (X*p) (t-x)).comp x ((hasDerivAt_id' x).const_sub t)
      simpa only [Function.comp_def, divX_X_mul, mul_neg, mul_one] using hd
    have hg (x : ℝ) : HasDerivAt (signal (X*q)) (signal q x) x := by
      have h := signal_hasDerivAt (X*q) x
      rw [divX_X_mul] at h
      exact h
    have ht := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (a := 0) (b := t) (fun x _ => (hf x).hasDerivWithinAt)
      (fun x _ => (hg x).hasDerivWithinAt)
      (((continuous_signal p).comp (continuous_const.sub continuous_id')).neg.intervalIntegrable _ _)
      ((continuous_signal q).intervalIntegrable _ _)
    have hm : C a * X^(n+1) = X * p := by unfold p; ring
    have hc : convolve (X*p) q = convolve p (X*q) := by unfold convolve; ring
    rw [hm, hc, ih (X*q), ht]
    simp only [sub_self, signal_at_zero, coeff_X_mul_zero, zero_mul, mul_zero,
      sub_zero, neg_mul, intervalIntegral.integral_neg, zero_sub, neg_neg]
    rfl

theorem convolve_comm (p q : ℝ[X]) : convolve p q = convolve q p := by
  unfold convolve
  ring

theorem convolve_assoc (p q r : ℝ[X]) :
    convolve (convolve p q) r = convolve p (convolve q r) := by
  unfold convolve
  ring

theorem convolve_eq_zero_iff (p q : ℝ[X]) : convolve p q = 0 ↔ p = 0 ∨ q = 0 := by
  simp [convolve, mul_eq_zero]

/-- No zero divisors for polynomial signals on the positive half-line. -/
theorem no_zero_divisors {p q : ℝ[X]}
    (h : ∀ t : ℝ, 0 ≤ t → (∫ x in (0:ℝ)..t, signal p (t-x) * signal q x) = 0) :
    p = 0 ∨ q = 0 := by
  apply (convolve_eq_zero_iff p q).mp
  exact signal_ext fun t ht => by rw [signal_convolve, signal_zero, h t ht]

/-- Field of fractions of the unital polynomial algebra. -/
abbrev Operators := FractionRing ℝ[X]
def embed : ℝ[X] →+* Operators := algebraMap ℝ[X] Operators

theorem embed_injective : Function.Injective embed :=
  IsFractionRing.injective _ _

theorem embed_X_ne_zero : embed X ≠ 0 :=
  (embed_injective.ne X_ne_zero).trans_eq (map_zero embed)

/-- A scalar operator. Multiplication by it scales the time-domain signal. -/
def scalar (a : ℝ) := embed (C a)

/-- Operator representing a signal, including a leading factor of integration. -/
def op (p : ℝ[X]) := embed X * embed p

theorem op_injective : Function.Injective op := by
  intro p q he
  exact embed_injective (mul_left_cancel₀ embed_X_ne_zero he)

@[simp] theorem op_zero : op 0 = 0 := by simp [op]
@[simp] theorem op_one : op 1 = embed X := by simp [op]

theorem op_ne_zero {p : ℝ[X]} (h : p ≠ 0) : op p ≠ 0 := by
  rw [← op_zero]
  exact op_injective.ne h

theorem op_add (p q : ℝ[X]) : op (p+q) = op p + op q := by
  simp [op, mul_add]

theorem op_C_mul (a : ℝ) (p : ℝ[X]) : op (C a * p) = scalar a * op p := by
  simp only [op, scalar, map_mul]
  ring

theorem op_convolve (p q : ℝ[X]) : op (convolve p q) = op p * op q := by
  simp only [op, convolve, map_mul]
  ring

/-- Every field element really is a quotient of signal operators. -/
theorem quotient_surjective (z : Operators) : ∃ p q : ℝ[X], q ≠ 0 ∧ op p / op q = z := by
  obtain ⟨p, q, hq, he⟩ := IsFractionRing.div_surjective (A := ℝ[X]) z
  exact ⟨p, q, nonZeroDivisors.ne_zero hq, (mul_div_mul_left (embed p) (embed q)
    embed_X_ne_zero).trans he⟩

/-- The equivalence on convolution fractions is cross-convolution. -/
theorem quotient_eq_iff {p q u v : ℝ[X]} (hq : q ≠ 0) (hv : v ≠ 0) :
    op p / op q = op u / op v ↔ convolve p v = convolve u q := by
  rw [div_eq_div_iff (op_ne_zero hq) (op_ne_zero hv), ← op_convolve, ← op_convolve,
    op_injective.eq_iff]

/-- Mikusiński's differentiation operator. -/
def s : Operators := (op 1)⁻¹

theorem s_integrator : s * op 1 = 1 := inv_mul_cancel₀ (op_ne_zero one_ne_zero)

theorem op_integral (p : ℝ[X]) : op (X*p) = op 1 * op p := by
  simpa only [convolve, mul_one] using op_convolve 1 p

/-- The initial value appears as a scalar in the operator field. -/
theorem op_derivative (p : ℝ[X]) : op p.divX = s * op p - scalar (signal p 0) := by
  rw [s, op_one, op, op, inv_mul_cancel_left₀ embed_X_ne_zero, signal_at_zero, scalar]
  rw [← map_mul, eq_sub_iff_add_eq, ← map_add, X_mul_divX_add]

theorem s_sub_scalar_ne_zero (a : ℝ) : s - scalar a ≠ 0 := by
  intro h
  have ht := s_integrator
  rw [sub_eq_zero.mp h, op_one, scalar, ← map_mul, ← map_one embed] at ht
  have he := congrArg (fun u : ℝ[X] => u.coeff 0) (embed_injective ht)
  simp at he

/-- Solve a first-order initial-value problem in the operational field. -/
theorem first_order_iff (p f : ℝ[X]) (a : ℝ) :
    p.divX = C a * p + f ↔
      op p = (op f + scalar (signal p 0)) / (s - scalar a) := by
  rw [← op_injective.eq_iff, op_derivative, op_add, op_C_mul,
    eq_div_iff (s_sub_scalar_ne_zero _)]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- The resolvent determines the polynomial signal uniquely if one exists. -/
theorem first_order_unique {p q f : ℝ[X]} {a : ℝ}
    (hp : p.divX = C a * p + f) (hq : q.divX = C a * q + f)
    (h0 : signal p 0 = signal q 0) : p = q := by
  apply op_injective
  rw [(first_order_iff p f a).mp hp, (first_order_iff q f a).mp hq, h0]

/-- For example, `y'=ay+(1-at)` and `y(0)=0` give `y(t)=t` in this class. -/
theorem ramp_solution (a : ℝ) :
    signal (X : ℝ[X]) 0 = 0 ∧
    (∀ t, signal X t = t) ∧ op X = op (1 - C a * X) / (s - scalar a) := by
  have h : (X : ℝ[X]).divX = C a * X + (1 - C a * X) := by
    have he : (X : ℝ[X]).divX = 1 := by simpa using divX_X_mul 1
    rw [he]
    ring
  refine ⟨by simp, ?_, ?_⟩
  · intro t
    unfold signal
    rw [sum_X_index (by simp)]
    simp
  · simpa [scalar] using (first_order_iff X _ a).mp h

/-- Every ordinary real polynomial admits a signal code. -/
theorem exists_signal (p : ℝ[X]) : ∃ q : ℝ[X], ∀ t : ℝ, signal q t = p.eval t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hq
    exact ⟨u+v, fun t => by rw [signal_add, hu, hv, eval_add]⟩
  | monomial n a =>
    refine ⟨monomial n (a * (n ! : ℝ)), fun t => ?_⟩
    rw [signal_monomial, eval_monomial]
    have hf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp <;> ring

/-- A signal code is the list of initial derivatives, with trailing zeros understood. -/
theorem shifted_coeff (p : ℝ[X]) (n k : ℕ) :
    ((divX^[n]) p).coeff k = p.coeff (k+n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', coeff_divX, ih]
    congr 1
    omega

theorem signal_derivative_iterate (p : ℝ[X]) (n : ℕ) :
    deriv^[n] (signal p) = signal ((divX^[n]) p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact funext fun x => (signal_hasDerivAt _ x).deriv

theorem initial_derivatives (p : ℝ[X]) (n : ℕ) :
    deriv^[n] (signal p) 0 = p.coeff n := by
  rw [signal_derivative_iterate, signal_at_zero, shifted_coeff, zero_add]

/-- Heaviside calculus with every initial-value correction retained. -/
theorem op_derivative_iterate (p : ℝ[X]) (n : ℕ) :
    op ((divX^[n]) p) = s^n * op p -
      ∑ k ∈ Finset.range n, s^k * scalar (p.coeff (n - 1 - k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', op_derivative, ih, signal_at_zero, shifted_coeff,
      zero_add, Finset.sum_range_succ']
    have he : (∑ k ∈ Finset.range n, s^(k+1) * scalar (p.coeff (n+1-1-(k+1)))) =
        s * ∑ k ∈ Finset.range n, s^k * scalar (p.coeff (n-1-k)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [show n+1-1-(k+1) = n-1-k by omega, pow_succ', mul_assoc]
    rw [he, pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_cancel, pow_succ']
    ring

/-- Time-domain and operational statements are equivalent for the encoded signals. -/
theorem ode_iff (p f : ℝ[X]) (a : ℝ) :
    (∀ t : ℝ, 0 ≤ t → HasDerivAt (signal p) (a * signal p t + signal f t) t) ↔
      op p = (op f + scalar (signal p 0)) / (s - scalar a) := by
  rw [← first_order_iff]
  constructor
  · intro h
    apply signal_ext
    intro t ht
    rw [signal_add, signal_C_mul]
    exact (signal_hasDerivAt p t).unique (h t ht)
  · intro h t _
    have he := signal_hasDerivAt p t
    rw [h, signal_add, signal_C_mul] at he
    exact he

/-- In particular, no ordinary signal represents the identity operator. -/
theorem op_ne_one (p : ℝ[X]) : op p ≠ 1 := by
  intro h
  rw [op, ← map_mul, ← map_one embed] at h
  have he := congrArg (fun u : ℝ[X] => u.coeff 0) (embed_injective h)
  simp at he

/-- Higher-order resolvents have nonzero denominators for positive order. -/
theorem s_pow_sub_scalar_ne_zero (n : ℕ) (a : ℝ) : s^(n+1) - scalar a ≠ 0 := by
  intro h
  have ht : s^(n+1) * (op 1)^(n+1) = 1 := by rw [← mul_pow, s_integrator, one_pow]
  rw [sub_eq_zero.mp h, op_one, scalar, ← map_pow, ← map_mul, ← map_one embed] at ht
  have he := congrArg (fun u : ℝ[X] => u.coeff 0) (embed_injective ht)
  change (C a * X^(n+1)).coeff 0 = (1 : ℝ[X]).coeff 0 at he
  rw [pow_succ', mul_left_comm, coeff_X_mul_zero, coeff_one_zero] at he
  exact zero_ne_one he

/-- Algebraic solution formula for y⁽ⁿ⁺¹⁾ = ay + f with all initial derivatives. -/
theorem higher_order_iff (p f : ℝ[X]) (a : ℝ) (n : ℕ) :
    (∀ t : ℝ, 0 ≤ t → deriv^[n+1] (signal p) t = a * signal p t + signal f t) ↔
      op p = (op f + ∑ k ∈ Finset.range (n+1), s^k * scalar (p.coeff (n-k))) /
        (s^(n+1) - scalar a) := by
  have he : (∀ t : ℝ, 0 ≤ t → deriv^[n+1] (signal p) t = a * signal p t + signal f t) ↔
      (divX^[n+1]) p = C a * p + f := by
    simp only [signal_derivative_iterate]
    constructor
    · intro h
      exact signal_ext fun t ht => by rw [h t ht, signal_add, signal_C_mul]
    · intro h t _
      rw [h, signal_add, signal_C_mul]
  rw [he, ← op_injective.eq_iff, op_add, op_C_mul, op_derivative_iterate, Nat.add_sub_cancel,
    eq_div_iff (s_pow_sub_scalar_ne_zero _ _)]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

section GrossmanKatz
variable {A B : Type*} (α : Scale A) (β : Scale B)

/-- A factorial-normalized polynomial signal in generated coordinates. -/
def generated (p : ℝ[X]) : A → B := GK.lift α β (signal p)

theorem generated_hasD (p : ℝ[X]) (t : A) :
    GK.HasD α β (generated α β p) (generated α β p.divX t) t := by
  rw [GK.HasD, generated, generated, GK.coord_lift]
  simp only [GK.lift, Equiv.symm_apply_apply]
  exact signal_hasDerivAt p _

/-- The operational product also encodes the integral in any pair of scales. -/
theorem generated_convolve (p q : ℝ[X]) (t : A) :
    generated α β (convolve p q) t =
      GK.integral α β (fun x => GK.mul β (generated α β p (GK.sub α t x))
        (generated α β q x)) (α 0) t := by
  simp only [generated, GK.lift, GK.integral, GK.coord, GK.mul, GK.sub,
    Equiv.symm_apply_apply]
  rw [signal_convolve]

end GrossmanKatz

end GK.Operational
