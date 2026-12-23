import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Two rebits. The real product statistics agree, but a binary joint
measurement distinguishes the states perfectly. See Hardy and Wootters
(arXiv:1005.4870, Sec. 4.4) and Chiribella (Symmetry 13, 1985, Eq. 25). -/

noncomputable section
namespace QuantumInfo
open Matrix

abbrev Rebit := Matrix Bool Bool Real
abbrev PairOp := Matrix (Prod Bool Bool) (Prod Bool Bool) Real

def J : Rebit := Matrix.of fun i j => if i = j then 0 else if i then 1 else -1
def K : PairOp := kroneckerMap (fun x y => x * y) J J

def effect (b : Bool) : PairOp :=
  HSMul.hSMul (1 / 2 : Real) (if b then 1 + K else 1 - K)

def rho (b : Bool) : PairOp := HSMul.hSMul (1 / 2 : Real) (effect b)

theorem K_squared : K * K = 1 := by
  have h : J * J = -1 := by
    ext i j
    cases i <;> cases j <;> norm_num [mul_apply, Fintype.sum_bool, J, one_apply]
  rw [K, <- mul_kronecker_mul, h]
  ext i j
  by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2 <;>
    simp [kroneckerMap_apply, one_apply, Prod.ext_iff, h1, h2]

theorem K_symmetric : K.conjTranspose = K := by
  have h : J.conjTranspose = -J := by
    ext i j
    cases i <;> cases j <;> norm_num [J]
  rw [K, conjTranspose_kronecker', h]
  ext i j
  simp [kroneckerMap_apply, mul_comm]

theorem complete : effect true + effect false = 1 := by
  simp only [effect, if_true, Bool.false_eq_true, if_false]
  module

theorem effect_squared (b : Bool) : effect b * effect b = effect b := by
  cases b <;>
    simp [effect, add_mul, mul_add,
      sub_mul, mul_sub, K_squared] <;> module

theorem effect_positive (b : Bool) : (effect b).PosSemidef := by
  have h : (effect b).conjTranspose = effect b := by
    have hk : K.transpose = K := by simpa using K_symmetric
    cases b <;> simp [effect, hk]
  have hp := posSemidef_conjTranspose_mul_self (effect b)
  rwa [h, effect_squared] at hp

theorem rho_positive (b : Bool) : (rho b).PosSemidef :=
  (effect_positive b).smul (by norm_num : (0 : Real) <= 1 / 2)

theorem rho_normalized (b : Bool) : trace (rho b) = 1 := by
  have h : trace K = 0 := by
    rw [K, trace_kronecker]
    simp [trace, J]
  cases b <;> norm_num [rho, effect, trace_smul, trace_add, trace_sub,
    trace_one, h, Fintype.card_prod]

theorem product_statistics (b : Bool) (A B : Rebit) (hA : A.IsSymm) :
    trace (rho b * kroneckerMap (fun x y => x * y) A B) = trace A * trace B / 4 := by
  have h : trace (J * A) = 0 := by
    simp [trace, mul_apply, J, hA.apply true false]
  have hz : trace (K * kroneckerMap (fun x y => x * y) A B) = 0 := by
    rw [K, <- mul_kronecker_mul, trace_kronecker, h, zero_mul]
  cases b <;> simp [rho, effect, add_mul, sub_mul,
    trace_smul, trace_add, trace_sub, hz, trace_kronecker] <;> ring

theorem joint_statistics (b c : Bool) :
    trace (rho b * effect c) = if b = c then 1 else 0 := by
  have yes : trace (rho b * effect b) = 1 := by
    rw [rho, smul_mul_assoc, effect_squared]
    exact rho_normalized b
  have both : effect b + effect (!b) = 1 := by
    cases b
    exact (add_comm _ _).trans complete
    exact complete
  have no : trace (rho b * effect (!b)) = 0 := by
    have ht := congrArg (fun M => trace (rho b * M)) both
    simp only [mul_add, trace_add, yes, mul_one, rho_normalized] at ht
    exact add_left_cancel (ht.trans (add_zero 1).symm)
  cases b <;> cases c <;> first | exact yes | exact no

theorem distinct : Ne (rho true) (rho false) := by
  intro h
  have hp := joint_statistics true true
  rw [h, joint_statistics] at hp
  norm_num at hp

end QuantumInfo
