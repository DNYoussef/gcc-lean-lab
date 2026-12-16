import Mathlib

/-!
# The second-redshift-grid witness (I26)

Sources.

* `Downloads/math/Physics-Applications.pdf`, page 5 ("05 / 03 / COSMOLOGY"):
  "H(z)^2 is a positive sum of exp(pt), where t = log(1+z) and p = 3(1+w)." ...
  "let W(p) = sum_i b_i exp(p t_i). Choose b_5 = 1 and impose W(0) = W'(0) = W(3) = W'(3) = 0."
  ... "sum_i b_i H(z_i)^2 >= 0 for every mixture in this class" ... "The two double roots
  exhaust all possible zeros" ... "Pure pressureless matter plus a cosmological constant
  gives zero."
* `Physics-Briefs.zip / Shafieloo / Shafieloo-Proofs.zip`, `Checks/Expansion.log` line 7:
  "synthetic redshifts ['0', '.2', '.44', '.728', '1.0736'] coefficients ['2.985984',
  '-9.427968', '10.897984', '-5.456', '1']".
* Same zip, `Lean/Extension.lean` (uncompiled draft), `geometric_grid_witness`:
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

References (checked 2026-12-16 at the arXiv abstract pages).

* Other null tests of a cosmological constant built from H(z):
  V. Sahni, A. Shafieloo, A. A. Starobinsky, "Two new diagnostics of dark
  energy", Phys. Rev. D 78 (2008) 103502, arXiv:0807.3548,
  doi:10.1103/PhysRevD.78.103502 (the Om diagnostic); and C. Zunckel,
  C. Clarkson, "A litmus test for Lambda", Phys. Rev. Lett. 101 (2008)
  181301, arXiv:0807.4304, doi:10.1103/PhysRevLett.101.181301.
  The statistic W here is a different construction; we did not compare it
  with either test.
-/

open Finset

noncomputable section

namespace Connections.Track1A

/-- Source `Extension.lean` `geometric_grid_witness`, as an identity: the quartic with the
logged coefficient pattern is the square `((x - 1) (x - q^3))^2`. -/
theorem geometric_grid_factor (x q : Real) :
    q ^ 6 - (2 * q ^ 6 + 2 * q ^ 3) * x + (q ^ 6 + 4 * q ^ 3 + 1) * x ^ 2
      - (2 * q ^ 3 + 2) * x ^ 3 + x ^ 4 = (x - 1) ^ 2 * (x - q ^ 3) ^ 2 := by
  ring

/-- The second-grid weights `b_1..b_5` (`b_5 = 1`) as exact rationals, `q = 6/5`. -/
def gridB : Fin 5 -> Real :=
  ![2985984 / 1000000, -(9427968 / 1000000), 10897984 / 1000000, -(5456 / 1000), 1]

/-- The weights are the pattern of `geometric_grid_factor` at `q = 6/5`; the decimals
printed in `Expansion.log` line 7 (2.985984, -9.427968, 10.897984, -5.456, 1) are exact. -/
theorem gridB_eq_pattern :
    gridB = ![(6 / 5 : Real) ^ 6, -(2 * (6 / 5) ^ 6 + 2 * (6 / 5) ^ 3),
      (6 / 5) ^ 6 + 4 * (6 / 5) ^ 3 + 1, -(2 * (6 / 5) ^ 3 + 2), 1] := by
  ext i
  fin_cases i <;> norm_num [gridB]

/-- The redshifts of the second grid: `z_i = (6/5)^i - 1`. -/
noncomputable def gridZ (i : Fin 5) : Real := (6 / 5 : Real) ^ (i : Nat) - 1

/-- They are the logged redshifts 0, .2, .44, .728, 1.0736. -/
theorem gridZ_values :
    gridZ = ![0, 2 / 10, 44 / 100, 728 / 1000, 10736 / 10000] := by
  ext i
  fin_cases i <;> norm_num [gridZ]

/-- `t_i = log (1 + z_i)`, the source's time variable. -/
noncomputable def gridT (i : Fin 5) : Real := Real.log (1 + gridZ i)

/-- The source's statistic `W(p) = sum_i b_i exp(p t_i)`. -/
noncomputable def gridW (p : Real) : Real := Finset.sum univ (fun i : Fin 5 => gridB i * Real.exp (p * gridT i))

/-- The quartic in `y = (6/5)^p`. -/
theorem gridB_poly (y : Real) :
    Finset.sum univ (fun i : Fin 5 => gridB i * y ^ (i : Nat)) = (y - 1) ^ 2 * (y - (6 / 5) ^ 3) ^ 2 := by
  simp [Fin.sum_univ_five, gridB]
  ring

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
  rw [gridW, <- gridB_poly]
  simp only [exp_mul_gridT]

theorem gridW_nonneg (p : Real) : 0 <= gridW p := by
  rw [gridW_factor]
  positivity

theorem exp_three_log : Real.exp (3 * Real.log (6 / 5)) = (6 / 5 : Real) ^ 3 := by
  have h := Real.exp_nat_mul (Real.log (6 / 5)) 3
  rw [Real.exp_log (by norm_num)] at h
  simpa using h

/-- "The two double roots exhaust all possible zeros": `W(p) = 0` iff `p = 0` or `p = 3`. -/
theorem gridW_eq_zero_iff (p : Real) : gridW p = 0 <-> p = 0 \/ p = 3 := by
  have hL : Not (Real.log (6 / 5) = 0) := by
    have : (0 : Real) < Real.log (6 / 5) := Real.log_pos (by norm_num)
    exact ne_of_gt this
  rw [gridW_factor, mul_eq_zero, pow_eq_zero_iff two_ne_zero, pow_eq_zero_iff two_ne_zero,
    sub_eq_zero, sub_eq_zero, <- exp_three_log, Real.exp_eq_one_iff, Real.exp_eq_exp,
    mul_eq_zero, mul_left_inj' hL]
  simp [hL]

theorem gridW_zero : gridW 0 = 0 := (gridW_eq_zero_iff 0).2 (Or.inl rfl)

theorem gridW_three : gridW 3 = 0 := (gridW_eq_zero_iff 3).2 (Or.inr rfl)

theorem gridW_hasDerivAt (p : Real) :
    HasDerivAt gridW (Finset.sum univ (fun i : Fin 5 => gridB i * (Real.exp (p * gridT i) * gridT i))) p := by
  have h : forall i : Fin 5, HasDerivAt (fun x => gridB i * Real.exp (x * gridT i))
      (gridB i * (Real.exp (p * gridT i) * (1 * gridT i))) p :=
    fun i => (((hasDerivAt_id p).mul_const (gridT i)).exp).const_mul (gridB i)
  have := HasDerivAt.sum (u := univ) (fun i _ => h i)
  simp only [one_mul] at this
  exact this

/-- Double zeros: since `W >= 0` and `W(p0) = 0`, `W` has a local minimum there. -/
theorem gridW_deriv_zero_of_root {p0 : Real} (h0 : gridW p0 = 0) :
    HasDerivAt gridW 0 p0 := by
  have hmin : IsLocalMin gridW p0 :=
    Filter.Eventually.of_forall fun x => by rw [h0]; exact gridW_nonneg x
  have hd := gridW_hasDerivAt p0
  rw [hmin.hasDerivAt_eq_zero hd] at hd
  exact hd

/-- Value and derivative vanish at both roots. Source: "impose W(0) = W'(0) = W(3) = W'(3) = 0".
This states vanishing of `W` and `W'` only; that each root has exact order two (nonzero second
derivative) holds on paper and is not stated here. -/
theorem gridW_double_roots :
    gridW 0 = 0 /\ HasDerivAt gridW 0 0 /\ gridW 3 = 0 /\ HasDerivAt gridW 0 3 :=
  And.intro gridW_zero (And.intro (gridW_deriv_zero_of_root gridW_zero)
    (And.intro gridW_three (gridW_deriv_zero_of_root gridW_three)))

/-- "sum_i b_i H(z_i)^2 >= 0 for every mixture in this class", for every finite mixture with
nonnegative coefficients: if `H(t)^2 = sum_k c_k exp(p_k t)` with every `c_k >= 0` (the sign
assumption is needed), the weighted statistic is nonnegative,
because it equals `sum_k c_k W(p_k)`. -/
theorem grid_statistic_nonneg {iota : Type*} [Fintype iota] (c p : iota -> Real)
    (hc : forall k, 0 <= c k) :
    0 <= Finset.sum univ (fun i : Fin 5 =>
      gridB i * Finset.sum univ (fun k => c k * Real.exp (p k * gridT i))) := by
  have e : Finset.sum univ (fun i : Fin 5 =>
        gridB i * Finset.sum univ (fun k => c k * Real.exp (p k * gridT i)))
      = Finset.sum univ (fun k => c k * gridW (p k)) := by
    simp only [gridW, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
  rw [e]
  exact sum_nonneg fun k _ => mul_nonneg (hc k) (gridW_nonneg (p k))

/-- "Pure pressureless matter plus a cosmological constant gives zero":
`H^2 = Om exp(3 t) + OL exp(0 t)`. -/
theorem grid_statistic_matter_lambda (Om OL : Real) :
    Finset.sum univ (fun i : Fin 5 => gridB i * (Om * Real.exp (3 * gridT i) + OL * Real.exp (0 * gridT i)))
      = 0 := by
  have e : Finset.sum univ (fun i : Fin 5 =>
        gridB i * (Om * Real.exp (3 * gridT i) + OL * Real.exp (0 * gridT i)))
      = Om * gridW 3 + OL * gridW 0 := by
    simp only [gridW, mul_sum, <- sum_add_distrib]
    refine sum_congr rfl fun i _ => by ring
  rw [e, gridW_zero, gridW_three]
  ring

end Connections.Track1A

end
