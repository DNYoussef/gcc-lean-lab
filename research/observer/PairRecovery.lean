import QuantumInfo
import Mathlib.Tactic.Linarith

/-! Two real two-level systems. A joint expectation can recover the
one direction left undetermined by all product expectations.
See Hardy and Wootters, arXiv:1005.4870, section 4.4. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace QuantumInfo.Pair
open Matrix

/-- Local projectors onto the two axes and their normalized sum. -/
def probe (b : Option Bool) : Rebit := Matrix.of fun i j =>
  match b with
  | none => 1/2
  | some a => if i = a /\ j = a then 1 else 0

theorem projectors (b : Option Bool) :
    (probe b).IsSymm /\ probe b * probe b = probe b := by
  constructor
  . ext i j
    cases b <;> simp [probe, and_comm]
  . ext i j
    cases b with
    | none => norm_num [probe, mul_apply]
    | some a => cases a <;> cases i <;> cases j <;> norm_num [probe, mul_apply]

def data (D : PairOp) (a b : Option Bool) : Real :=
  trace (D * kroneckerMap (fun x y => x * y) (probe a) (probe b))

/-- A symmetric matrix invisible to the nine products has a single
free entry. The matrix K already occurs in the indistinguishable states. -/
theorem kernel (D : PairOp) (sym : D.IsSymm)
    (zero : forall a b, data D a b = 0) :
    D = HSMul.hSMul (D (false,false) (true,true)) K := by
  have h1 := zero (some false) (some false)
  have h2 := zero (some false) (some true)
  have h3 := zero (some true) (some false)
  have h4 := zero (some true) (some true)
  have h5 := zero (some false) none
  have h6 := zero (some true) none
  have h7 := zero none (some false)
  have h8 := zero none (some true)
  have h9 := zero none none
  simp [data, trace, mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, probe] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have s1 := sym.apply (false,false) (false,true)
  have s2 := sym.apply (false,false) (true,false)
  have s3 := sym.apply (false,false) (true,true)
  have s4 := sym.apply (false,true) (true,false)
  have s5 := sym.apply (false,true) (true,true)
  have s6 := sym.apply (true,false) (true,true)
  ext i j
  cases i
  rename_i a b
  cases j
  rename_i c d
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [K,J,kroneckerMap_apply] <;> linarith

/-- Exact extrapolation from the unknown coefficient to any joint reading. -/
theorem discrepancy (R S : PairOp) (hR : R.PosSemidef) (hS : S.PosSemidef)
    (h : forall a b, data R a b = data S a b) :
    Exists fun c : Real => R - S = HSMul.hSMul c K /\
      forall F : PairOp, trace (R * F) - trace (S * F) = c * trace (K * F) := by
  have d : (R - S).IsSymm := by
    have sym := hR.1.sub hS.1
    simpa [IsHermitian, Matrix.IsSymm] using sym
  have zero : forall a b, data (R - S) a b = 0 := by
    intro a b
    unfold data
    rw [sub_mul, trace_sub, sub_eq_zero]
    exact h a b
  have e := kernel (R - S) d zero
  refine Exists.intro _ (And.intro e ?_)
  intro F
  conv_lhs => rw [<- trace_sub, <- sub_mul, e, smul_mul_assoc, trace_smul, smul_eq_mul]

def identifies (F : PairOp) : Prop :=
  forall R S : PairOp, R.PosSemidef -> S.PosSemidef -> trace R = 1 -> trace S = 1 ->
    (forall a b, data R a b = data S a b) -> trace (R * F) = trace (S * F) -> R = S

theorem identifies_iff (F : PairOp) : identifies F <-> Ne (trace (K * F)) 0 := by
  constructor
  . intro h e
    apply distinct
    apply h _ _ (rho_positive true) (rho_positive false) (rho_normalized true)
      (rho_normalized false)
    . intro a b
      have ha := (projectors a).1
      unfold data
      rw [product_statistics _ _ _ ha, product_statistics _ _ _ ha]
    . simp [rho, effect, add_mul, sub_mul, trace_smul, trace_add, trace_sub, e]
  . intro nz R S hR hS _ _ h eq
    cases discrepancy R S hR hS h
    rename_i c hc
    have z := hc.2 F
    rw [eq, sub_self] at z
    have cz := (mul_eq_zero.mp z.symm).resolve_right nz
    apply sub_eq_zero.mp
    rw [hc.1, cz, zero_smul]

theorem joint_response : trace (K * effect true) = 2 := by
  have t : trace K = 0 := by
    rw [K, trace_kronecker]
    simp [trace, J]
  norm_num [effect, mul_add, K_squared, trace_smul, trace_add, t,
    trace_one, Fintype.card_prod]

theorem recover : identifies (effect true) :=
  (identifies_iff _).mpr (by rw [joint_response]; norm_num)

end QuantumInfo.Pair
