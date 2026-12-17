import Mathlib

/-!
# The second-redshift-grid witness (I26)

Sources.

* The I26 example in the cosmology section of the project's private Physics Applications
  brief (working notes, not published). It models the squared Hubble rate H(z)^2 at redshift z as
  a positive sum of exp(p t) terms with t = log(1+z); a component with constant equation-of-state
  parameter w (pressure over energy density) has exponent p = 3(1+w).
  With W(p) = sum_i b_i exp(p t_i), b_5 = 1, it imposes W(0) = W'(0) = W(3) = W'(3) = 0,
  and concludes that sum_i b_i H(z_i)^2 >= 0 for every mixture in this
  class, that the two double roots exhaust all possible zeros, and that pure
  pressureless matter plus a cosmological constant gives zero.
* The Shafieloo brief's exact-arithmetic check log (private) lists the synthetic redshifts
  0, 0.2, 0.44, 0.728, 1.0736 with coefficients 2.985984, -9.427968, 10.897984, -5.456, 1.
* The same brief's uncompiled draft Lean file states `geometric_grid_witness`:
  `0 <= q^6 - (2*q^6+2*q^3)*x + (q^6+4*q^3+1)*x^2 - (2*q^3+2)*x^3 + x^4`.

Scope: the Lean covers only the fixed second grid, which is geometric with ratio `q = 6/5`:
`1 + z_i = (6/5)^i` for `i = 0..4`, so `t_i = i * log (6/5)` and `W(p)` is the quartic
`P(y) = sum_i b_i y^i` evaluated at `y = (6/5)^p`. The source's argument for any five strictly
increasing log-redshifts (zero count for exponential sums, invertibility of the weight system)
is not formalized here. For this grid we prove, with the exact rational weights:
`P(y) = (y - 1)^2 (y - (6/5)^3)^2`; the logged decimals are exact; `W >= 0`; `W(p) = 0` exactly
at `p = 0` and `p = 3`; the value and first derivative of `W` vanish at both roots (exact
order two is not stated in Lean); every finite mixture of `exp(p t)` terms with nonnegative
coefficients gives a nonnegative statistic; matter plus Lambda gives zero for any real
amplitudes.

In plain words: take five values of `H^2` on the fixed grid and form their weighted sum. For an
exact finite mixture of `exp(p_k t)` terms with nonnegative coefficients `c_k`, the result is
`sum_k c_k W(p_k)`, where `W` is a perfect square. It is positive exactly when some term of positive
weight has exponent other than 0 or 3. In particular a model made only of pressureless matter
(`p = 3`) and a cosmological constant (`p = 0`) gives exactly zero, for any real amplitudes.

Idea of the argument.
1. The grid is geometric, `t_i = i log q` with `q = 6/5`, so `exp(p t_i) = y^i` with
   `y = exp(p log q)`. Hence `W(p) = P(y)` where `P(y) = sum_{i=0}^4 gridB(i) y^i` is a quartic
   (in Lean's zero-based indices, `gridB(i)` is the brief's `b_(i+1)`).
2. The weights are exactly the coefficients of `(y - 1)^2 (y - q^3)^2` (`geometric_grid_factor`,
   `gridB_poly`), so `W(p) = (y - 1)^2 (y - q^3)^2`, a product of squares: nonnegative, and zero
   exactly when `y = 1` or `y = q^3`, that is `p = 0` or `p = 3` (`log q > 0` is used to cancel).
3. The finite exponential sum is differentiable. Each zero is a minimum because `W` is nonnegative,
   so Fermat's theorem gives `W'(p) = 0` there without substituting the root into the derivative
   formula. Exact order two holds on paper: at either root `p0` write `W = f^2 g^2`, with `f` the
   vanishing linear factor in `y` and `g` the other. Then `f'(p0) = y(p0) log q > 0` and
   `g(p0) != 0`, so `W''(p0) = 2 f'(p0)^2 g(p0)^2 > 0`. The Lean theorem states only that the value
   and first derivative vanish.
4. For a mixture, exchange the two finite sums to get `sum_k c_k W(p_k)`. Each term is nonnegative
   because `c_k >= 0` and `W(p_k) >= 0`.

Known or not, and the route. Null tests for a cosmological constant exist: the Om diagnostic
proposed in [SahniEtAl2008] (abstract only) is a combination of the Hubble rate and redshift that is
constant in the spatially flat matter-plus-Lambda model, and a consistency test independent of the
matter and curvature densities is given in [ZunckelClarkson2008] (abstract only).
We did not compare the five-value weighted statistic with either, and we did not find a
published statement of this five-redshift weighted statistic in the sources consulted
(searches on exponential sums with double roots, null tests of Lambda, and
Descartes-type root counts). For the root count, the
sign pattern of the weights (`+ - + - +`) has four sign changes, so Descartes' rule of signs allows
at most four positive roots of `P` counted with multiplicity [WikiDescartes2026]; the two double
roots found here use all four. That rule is stated in the cited page for ordinary polynomials,
which is the case of this fixed grid (`y = exp(p log q)` ranges over the positive reals). The Lean
proof does not use it; it factors the quartic directly. No published proof of the factorization was
read, since it is a direct identity checked by `ring`.

References.

* [SahniEtAl2008] V. Sahni, A. Shafieloo, A. A. Starobinsky, "Two new diagnostics of dark energy",
  Phys. Rev. D 78 (2008) 103502, arXiv:0807.3548, doi:10.1103/PhysRevD.78.103502 (the Om
  diagnostic; abstract page only).
* [ZunckelClarkson2008] C. Zunckel, C. Clarkson, "A litmus test for Lambda", Phys. Rev. Lett. 101
  (2008) 181301, arXiv:0807.4304, doi:10.1103/PhysRevLett.101.181301 (abstract page only).
* [WikiDescartes2026] Wikipedia contributors, "Descartes' rule of signs", Wikipedia, 2026,
  en.wikipedia.org/wiki/Descartes%27_rule_of_signs (positive roots, counted with
  multiplicity, at most the number of sign changes).
-/

open Finset

noncomputable section

namespace Connections.Track1A

/-- The brief's `geometric_grid_witness`, as an identity: the quartic with the
logged coefficient pattern is the square `((x - 1) (x - q^3))^2`. -/
theorem geometric_grid_factor (x q : Real) :
    q ^ 6 - (2 * q ^ 6 + 2 * q ^ 3) * x + (q ^ 6 + 4 * q ^ 3 + 1) * x ^ 2
      - (2 * q ^ 3 + 2) * x ^ 3 + x ^ 4 = (x - 1) ^ 2 * (x - q ^ 3) ^ 2 := by
  ring

/-- The second-grid weights `b_1..b_5` (`b_5 = 1`) as exact rationals, `q = 6/5`. -/
def gridB : Fin 5 -> Real :=
  ![2985984 / 1000000, -(9427968 / 1000000), 10897984 / 1000000, -(5456 / 1000), 1]

/-- The weights are the pattern of `geometric_grid_factor` at `q = 6/5`; the decimals
printed in the brief's check log (2.985984, -9.427968, 10.897984, -5.456, 1) are exact. -/
theorem gridB_eq_pattern :
    gridB = ![(6 / 5 : Real) ^ 6, -(2 * (6 / 5) ^ 6 + 2 * (6 / 5) ^ 3),
      (6 / 5) ^ 6 + 4 * (6 / 5) ^ 3 + 1, -(2 * (6 / 5) ^ 3 + 2), 1] := by
  -- Check the five coordinates one at a time; each is an equation between rational numbers.
  ext i
  fin_cases i <;> norm_num [gridB]

/-- The redshifts of the second grid: `z_i = (6/5)^i - 1`. -/
noncomputable def gridZ (i : Fin 5) : Real := (6 / 5 : Real) ^ (i : Nat) - 1

/-- They are the logged redshifts 0, .2, .44, .728, 1.0736. -/
theorem gridZ_values :
    gridZ = ![0, 2 / 10, 44 / 100, 728 / 1000, 10736 / 10000] := by
  -- Five rational-number checks, one per grid point.
  ext i
  fin_cases i <;> norm_num [gridZ]

/-- `t_i = log (1 + z_i)`, the source's time variable. -/
noncomputable def gridT (i : Fin 5) : Real := Real.log (1 + gridZ i)

/-- The response to a single exponential of exponent `p`: `W(p) = sum_i b_i exp(p t_i)`. -/
noncomputable def gridW (p : Real) : Real := Finset.sum univ (fun i : Fin 5 => gridB i * Real.exp (p * gridT i))

/-- The quartic in `y = (6/5)^p`. -/
theorem gridB_poly (y : Real) :
    Finset.sum univ (fun i : Fin 5 => gridB i * y ^ (i : Nat)) = (y - 1) ^ 2 * (y - (6 / 5) ^ 3) ^ 2 := by
  simp [Fin.sum_univ_five, gridB]
  ring

/-- On the grid, `exp (p * t_i) = y^i` with `y = exp (p * log (6/5))`: since `1 + z_i = (6/5)^i`,
`t_i = i * log (6/5)` (log of a power), and `exp (i * x) = (exp x)^i`. This turns the exponential
sum `W` into a polynomial in `y`. -/
theorem exp_mul_gridT (p : Real) (i : Fin 5) :
    Real.exp (p * gridT i) = Real.exp (p * Real.log (6 / 5)) ^ (i : Nat) := by
  have e : p * gridT i = ((i : Nat) : Real) * (p * Real.log (6 / 5)) := by
    rw [gridT, gridZ, add_sub_cancel, Real.log_pow]
    ring
  rw [e, Real.exp_nat_mul]

/-- The witness factors: `W(p) = (y - 1)^2 (y - (6/5)^3)^2` with `y = exp (p log (6/5))`. -/
theorem gridW_factor (p : Real) :
    gridW p = (Real.exp (p * Real.log (6 / 5)) - 1) ^ 2
      * (Real.exp (p * Real.log (6 / 5)) - (6 / 5) ^ 3) ^ 2 := by
  -- Rewrite the product of squares as a sum of weighted powers (gridB_poly backwards). Then
  -- exp_mul_gridT turns each exponential on the other side into its matching power.
  rw [gridW, <- gridB_poly]
  simp only [exp_mul_gridT]

/-- `W` is nonnegative everywhere: by `gridW_factor` it is a product of two squares. -/
theorem gridW_nonneg (p : Real) : 0 <= gridW p := by
  rw [gridW_factor]
  positivity

/-- `exp (3 * log (6/5)) = (6/5)^3`: the value of `y` at `p = 3`. -/
theorem exp_three_log : Real.exp (3 * Real.log (6 / 5)) = (6 / 5 : Real) ^ 3 := by
  -- exp (3 x) = (exp x)^3 with x = log (6/5), and exp (log (6/5)) = 6/5 because 6/5 > 0.
  have h := Real.exp_nat_mul (Real.log (6 / 5)) 3
  rw [Real.exp_log (by norm_num)] at h
  simpa using h

/-- On this grid, `W` vanishes exactly at 0 and 3. -/
theorem gridW_eq_zero_iff (p : Real) : gridW p = 0 <-> p = 0 \/ p = 3 := by
  -- log (6/5) > 0 since 6/5 > 1, so it can be cancelled below.
  have hL : Not (Real.log (6 / 5) = 0) := by
    have : (0 : Real) < Real.log (6 / 5) := Real.log_pos (by norm_num)
    exact ne_of_gt this
  -- A product of squares is zero iff a factor is zero: y = 1 or y = (6/5)^3. Now y = exp (p L) with
  -- L = log (6/5): exp (p L) = 1 iff p L = 0 iff p = 0, and exp (p L) = exp (3 L) iff p L = 3 L
  -- (exp is injective) iff p = 3 (cancel L, using hL).
  rw [gridW_factor, mul_eq_zero, pow_eq_zero_iff two_ne_zero, pow_eq_zero_iff two_ne_zero,
    sub_eq_zero, sub_eq_zero, <- exp_three_log, Real.exp_eq_one_iff, Real.exp_eq_exp,
    mul_eq_zero, mul_left_inj' hL]
  simp [hL]

/-- `W 0 = 0`, from the zero characterization. -/
theorem gridW_zero : gridW 0 = 0 := (gridW_eq_zero_iff 0).2 (Or.inl rfl)

/-- `W 3 = 0`, from the zero characterization. -/
theorem gridW_three : gridW 3 = 0 := (gridW_eq_zero_iff 3).2 (Or.inr rfl)

/-- `W` is differentiable everywhere, with derivative the termwise derivative
`sum_i b_i exp (p t_i) t_i` (each term is a constant times `exp` of a linear function of `p`;
the derivative of a finite sum is the sum of the derivatives). -/
theorem gridW_hasDerivAt (p : Real) :
    HasDerivAt gridW (Finset.sum univ (fun i : Fin 5 => gridB i * (Real.exp (p * gridT i) * gridT i))) p := by
  -- Termwise derivative: d/dx exp (x t_i) = exp (x t_i) * t_i (chain rule), times the constant b_i.
  have h : forall i : Fin 5, HasDerivAt (fun x => gridB i * Real.exp (x * gridT i))
      (gridB i * (Real.exp (p * gridT i) * (1 * gridT i))) p :=
    fun i => (((hasDerivAt_id p).mul_const (gridT i)).exp).const_mul (gridB i)
  have := HasDerivAt.sum (u := univ) (fun i _ => h i)
  simp only [one_mul] at this
  exact this

/-- Vanishing first derivative at a zero: since `W >= 0` and `W(p0) = 0`, `W` has a local minimum there. -/
theorem gridW_deriv_zero_of_root {p0 : Real} (h0 : gridW p0 = 0) :
    HasDerivAt gridW 0 p0 := by
  have hmin : IsLocalMin gridW p0 :=
    Filter.Eventually.of_forall fun x => by rw [h0]; exact gridW_nonneg x
  -- Fermat's theorem: at a local minimum of a differentiable function the derivative is 0.
  have hd := gridW_hasDerivAt p0
  rw [hmin.hasDerivAt_eq_zero hd] at hd
  exact hd

/-- Value and derivative vanish at both roots. The brief imposes W(0) = W'(0) = W(3) = W'(3) = 0.
This states vanishing of `W` and `W'` only; that each root has exact order two (nonzero second
derivative) holds on paper and is not stated here. -/
theorem gridW_double_roots :
    gridW 0 = 0 /\ HasDerivAt gridW 0 0 /\ gridW 3 = 0 /\ HasDerivAt gridW 0 3 :=
  And.intro gridW_zero (And.intro (gridW_deriv_zero_of_root gridW_zero)
    (And.intro gridW_three (gridW_deriv_zero_of_root gridW_three)))

/-- The grid statistic is nonnegative for finite mixtures with nonnegative coefficients: if `H(t)^2 = sum_k c_k exp(p_k t)` with every `c_k >= 0` (the sign
assumption is needed), the weighted statistic is nonnegative,
because it equals `sum_k c_k W(p_k)`. -/
theorem grid_statistic_nonneg {iota : Type*} [Fintype iota] (c p : iota -> Real)
    (hc : forall k, 0 <= c k) :
    0 <= Finset.sum univ (fun i : Fin 5 =>
      gridB i * Finset.sum univ (fun k => c k * Real.exp (p k * gridT i))) := by
  -- Exchange the two finite sums (over grid points i and mixture components k):
  -- sum_i b_i sum_k c_k exp (p_k t_i) = sum_k c_k sum_i b_i exp (p_k t_i) = sum_k c_k W (p_k).
  have e : Finset.sum univ (fun i : Fin 5 =>
        gridB i * Finset.sum univ (fun k => c k * Real.exp (p k * gridT i)))
      = Finset.sum univ (fun k => c k * gridW (p k)) := by
    simp only [gridW, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
  -- Each term c_k * W (p_k) is a product of nonnegatives.
  rw [e]
  exact sum_nonneg fun k _ => mul_nonneg (hc k) (gridW_nonneg (p k))

/-- The grid statistic vanishes for the two terms with exponents 0 and 3:
`H^2 = Om exp(3 t) + OL exp(0 t)`. -/
theorem grid_statistic_matter_lambda (Om OL : Real) :
    Finset.sum univ (fun i : Fin 5 => gridB i * (Om * Real.exp (3 * gridT i) + OL * Real.exp (0 * gridT i)))
      = 0 := by
  -- Distribute the weights over the two terms: the statistic is Om * W 3 + OL * W 0, and both
  -- values of W are zero (gridW_three, gridW_zero), whatever the amplitudes Om and OL are.
  have e : Finset.sum univ (fun i : Fin 5 =>
        gridB i * (Om * Real.exp (3 * gridT i) + OL * Real.exp (0 * gridT i)))
      = Om * gridW 3 + OL * gridW 0 := by
    simp only [gridW, mul_sum, <- sum_add_distrib]
    refine sum_congr rfl fun i _ => by ring
  rw [e, gridW_zero, gridW_three]
  ring

end Connections.Track1A

end
