import QuantumInfo
import Mathlib.Data.Real.Sqrt

/-! One forward classical transcript. Unlike Plan there is no geometry,
damage model or call selection. The receiver starts with no information
about the input. A quantum carrier changes this resource accounting.
Compare Matthews (arXiv:1109.5417) and Bennett and Wiesner (PRL 69, 2881). -/
set_option autoImplicit false
noncomputable section
namespace Observer.EntangledCut
open Finset Matrix

/-- Joint weights p x t u g for transcript t and guess g given input x
and receiver setting u. The receiver actually uses u = t. Before delivery,
each party's marginal is independent of the other party's setting. -/
structure Code (X T : Type) [Fintype X] [Fintype T] where
  p : X -> T -> T -> X -> Real
  sender : X -> T -> Real
  receiver : T -> X -> Real
  pos : forall x t u g, 0 <= p x t u g
  left : forall x t u, univ.sum (p x t u) = sender x t
  right : forall x u g, univ.sum (fun t => p x t u g) = receiver u g
  normL : forall x, univ.sum (sender x) = 1
  normR : forall u, univ.sum (receiver u) = 1

variable {X T : Type} [Fintype X] [Fintype T]

def Code.success (c : Code X T) (x : X) := univ.sum (fun t => c.p x t t x)

def Code.Perfect (c : Code X T) : Prop := forall x, c.success x = 1

/-- Uniform mean success is at most the transcript count divided by
the input count, written without division. Only right no-signalling,
normalization and nonnegativity are needed. -/
theorem success_bound (c : Code X T) :
    univ.sum c.success <= (Fintype.card T : Real) := by
  unfold Code.success
  rw [sum_comm]
  calc
    _ <= univ.sum (fun t => univ.sum (c.receiver t)) := by
      refine sum_le_sum fun t _ => sum_le_sum fun x _ => ?_
      rw [<- c.right x t x]
      exact single_le_sum (f := fun s => c.p x s t x)
        (fun s _ => c.pos x s t x) (mem_univ t)
    _ = _ := by simp [c.normR]

theorem exact_bound (c : Code X T) (h : c.Perfect) :
    Fintype.card X <= Fintype.card T := by
  have k := success_bound c
  unfold Code.Perfect at h
  simp [h] at k
  exact k

/-- The bound is sharp on every nonempty input alphabet. Ordinary
deterministic encoding already attains it on a noiseless channel. -/
theorem possible_iff [Nonempty X] :
    (Exists fun c : Code X T => c.Perfect) <-> Fintype.card X <= Fintype.card T := by
  classical
  constructor
  . intro h
    cases h
    rename_i c hc
    exact exact_bound c hc
  . intro h
    cases Function.Embedding.nonempty_of_card_le h
    rename_i f
    let d := Function.invFun f
    have inv (x : X) : d (f x) = x := Function.leftInverse_invFun f.injective x
    refine Exists.intro {
      p := fun x t u g => (if f x = t then 1 else 0) * (if d u = g then 1 else 0)
      sender := fun x t => if f x = t then 1 else 0
      receiver := fun u g => if d u = g then 1 else 0
      pos := ?_
      left := ?_
      right := ?_
      normL := ?_
      normR := ?_ } ?_
    . intros
      split <;> split <;> norm_num
    . intros; simp
    . intros; simp
    . intro x; simp
    . intro u; simp
    . intro x
      rw [Code.success, sum_eq_single_of_mem (f x) (mem_univ _)]
      . simp [inv]
      . intro t _ ht
        simp [Ne.symm ht]

theorem no_four_by_one (c : Code (Prod Bool Bool) Bool) : Not c.Perfect := by
  intro h
  have k := exact_bound c h
  norm_num [Fintype.card_prod] at k

/-- Real bipartite pure state with coefficient matrix psi. A and B are
local measurement operators. The branch on the receiver's side is
psi^T A^T A psi. Summing over t removes A by completeness, so this
construction proves the required marginal law instead of assuming it. -/
def fromPair {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (psi : Matrix I J Real) (unit : trace (psi.conjTranspose * psi) = 1)
    (A : X -> T -> Matrix I I Real) (B : T -> X -> Matrix J J Real)
    (ha : forall x, univ.sum (fun t => (A x t).conjTranspose * A x t) = 1)
    (hb : forall u, univ.sum (fun g => (B u g).conjTranspose * B u g) = 1) :
    Code X T := by
  let S := fun x t => (A x t * psi).conjTranspose * (A x t * psi)
  let E := fun u g => (B u g).conjTranspose * B u g
  have total (x : X) : univ.sum (S x) = psi.conjTranspose * psi := by
    simp only [S, conjTranspose_mul, <- Matrix.mul_assoc]
    simp_rw [Matrix.mul_assoc psi.conjTranspose (A x _).conjTranspose (A x _)]
    rw [<- Matrix.sum_mul, <- Matrix.mul_sum, ha, Matrix.mul_one]
  have readout (D : Matrix J J Real) (u : T) :
      univ.sum (fun g => trace (D * E u g)) = trace D := by
    unfold E
    rw [<- trace_sum, <- Matrix.mul_sum, hb, Matrix.mul_one]
  refine {
    p := fun x t u g => trace (S x t * E u g)
    sender := fun x t => trace (S x t)
    receiver := fun u g => trace (psi.conjTranspose * psi * E u g)
    pos := ?_
    left := fun x t u => readout (S x t) u
    right := ?_
    normL := ?_
    normR := fun u => (readout _ u).trans unit }
  . intro x t u g
    have h := ((posSemidef_conjTranspose_mul_self (A x t * psi)).mul_mul_conjTranspose_same
      (B u g)).trace_nonneg
    show 0 <= trace (S x t * ((B u g).conjTranspose * B u g))
    rw [<- Matrix.mul_assoc, trace_mul_cycle]
    exact h
  . intro x u g
    rw [<- trace_sum, <- Matrix.sum_mul, total]
  . intro x
    rw [<- trace_sum, total, unit]

open QuantumInfo

/-- Signed bit flips on the sender's rebit. -/
def gate (x : Prod Bool Bool) : Rebit := Matrix.of fun i j =>
  if i = xor x.1 j then (if x.2 && j then -1 else 1) else 0

theorem local_gate (x : Prod Bool Bool) :
    (gate x).transpose * gate x = 1 := by
  ext i j
  cases x
  rename_i a b
  cases a <;> cases b <;> cases i <;> cases j <;>
    norm_num [gate, mul_apply, one_apply]

/-- Coefficients of the shared Bell pair. Left multiplication acts only
on the first rebit. The receiver keeps the second. -/
def shared : Rebit := HSMul.hSMul (Real.sqrt (1/2)) (1 : Rebit)

private theorem scale :
    Inv.inv (Real.sqrt 2) * Inv.inv (Real.sqrt 2) = Inv.inv (2 : Real) := by
  rw [<- mul_inv, Real.mul_self_sqrt (by norm_num : (0 : Real) <= 2)]

theorem unchanged (x : Prod Bool Bool) :
    (gate x * shared).transpose * (gate x * shared) =
      HSMul.hSMul (1/2 : Real) (1 : Rebit) := by
  rw [transpose_mul, <- Matrix.mul_assoc, Matrix.mul_assoc _ (gate x).transpose,
    local_gate, Matrix.mul_one]
  simp [shared, smul_smul, scale]

/-- The x column is the joint state after the sender's operation. -/
def bell : PairOp := Matrix.of fun i x => (gate x * shared) i.1 i.2

set_option maxHeartbeats 800000 in
theorem orthogonal : bell.transpose * bell = 1 := by
  ext x y
  cases x
  rename_i a b
  cases y
  rename_i c d
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [bell, shared, gate, mul_apply, Fintype.sum_prod_type, one_apply,
      scale]

theorem complete_basis : bell * bell.transpose = 1 :=
  mul_eq_one_comm.mp orthogonal

/-- After physical delivery of the first rebit, joint decoding by the
transpose of the Bell basis gives the two-bit label with certainty. -/
theorem dense_coding (x g : Prod Bool Bool) :
    ((bell.transpose * bell) g x)^2 = if g = x then 1 else 0 := by
  rw [orthogonal, one_apply]
  split <;> norm_num

end Observer.EntangledCut

#print axioms Observer.EntangledCut.success_bound
#print axioms Observer.EntangledCut.possible_iff
#print axioms Observer.EntangledCut.exact_bound
#print axioms Observer.EntangledCut.fromPair
#print axioms Observer.EntangledCut.unchanged
#print axioms Observer.EntangledCut.complete_basis
#print axioms Observer.EntangledCut.dense_coding
