import Copies

/-! One unknown pair and a shared reference labelled true. Each lab
measures its local two systems. Only the classical outcomes travel. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Parity
open QuantumInfo Matrix

private theorem factor (b : Bool) (A B : Rebit) :
    trace (withReference b true * kroneckerMap (fun x y => x * y)
      (kroneckerMap (fun x y => x * y) A A)
      (kroneckerMap (fun x y => x * y) B B)) =
    trace (rho b * kroneckerMap (fun x y => x * y) A B) *
    trace (rho true * kroneckerMap (fun x y => x * y) A B) := by
  let P := kroneckerMap (fun x y => x * y) A B
  have h : kroneckerMap (fun x y => x * y)
      (kroneckerMap (fun x y => x * y) A A)
      (kroneckerMap (fun x y => x * y) B B) =
      (kroneckerMap (fun x y => x * y) P P).submatrix regroup regroup := by
    ext i j
    simp [P, kroneckerMap_apply, regroup, Equiv.prodProdProdComm]
    ring
  rw [h,withReference,submatrix_mul_equiv,regroup_trace,<- mul_kronecker_mul,trace_kronecker]

def chance (b i j : Bool) : Real :=
  trace (withReference b true * kroneckerMap (fun x y => x * y) (effect i) (effect j))

theorem margins (b : Bool) :
    chance b true true + chance b true false = 1/2 /\
    chance b true true + chance b false true = 1/2 /\
    chance b false true + chance b false false = 1/2 := by
  have hn : trace (withReference b true) = 1 := by
    rw [withReference,regroup_trace,trace_kronecker,rho_normalized,rho_normalized,one_mul]
  have left := factor b J 1
  have right := factor b 1 J
  have hz : trace (rho true * kroneckerMap (fun x y => x * y) J (1 : Rebit)) = 0 := by
    norm_num [rho,effect,trace,mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,
      J,K,kroneckerMap_apply,one_apply]
  have hz' : trace (rho true * kroneckerMap (fun x y => x * y) (1 : Rebit) J) = 0 := by
    norm_num [rho,effect,trace,mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,
      J,K,kroneckerMap_apply,one_apply]
  rw [hz,mul_zero,one_kronecker_one] at left
  rw [hz',mul_zero,one_kronecker_one] at right
  change trace (withReference b true * kroneckerMap (fun x y => x * y) K (1 : PairOp)) = 0 at left
  change trace (withReference b true * kroneckerMap (fun x y => x * y) (1 : PairOp) K) = 0 at right
  have a : chance b true true + chance b true false = 1/2 := by
    rw [chance,chance,<- trace_add,<- mul_add,<- kronecker_add,complete]
    simp only [effect,if_true,smul_kronecker,add_kronecker,one_kronecker_one,
      mul_smul_comm, mul_add,mul_one,trace_smul,trace_add,hn,left,smul_eq_mul]
    norm_num
  have c : chance b true true + chance b false true = 1/2 := by
    rw [chance,chance,<- trace_add,<- mul_add,<- add_kronecker,complete]
    simp only [effect,if_true,kronecker_smul,kronecker_add,one_kronecker_one,
      mul_smul_comm, mul_add,mul_one,trace_smul,trace_add,hn,right,smul_eq_mul]
    norm_num
  refine And.intro a (And.intro c ?_)
  have d : chance b true true + chance b true false +
      (chance b false true + chance b false false) = 1 := by
    unfold chance
    rw [<- trace_add,<- trace_add,<- trace_add,<- mul_add,<- mul_add,<- mul_add,
      <- kronecker_add, <- kronecker_add, <- add_kronecker, complete,
      one_kronecker_one,mul_one,hn]
  linarith

theorem distribution (b i j : Bool) :
    chance b i j = if (i = j <-> b = true) then 1/2 else 0 := by
  have h := margins b
  have p := reference_match b true
  rw [matchEffect,mul_add,trace_add] at p
  change chance b true true + chance b false false = _ at p
  cases b <;> cases i <;> cases j <;> simp at p <;> simp <;> linarith

end Observer.Parity
#print axioms Observer.Parity.margins
#print axioms Observer.Parity.distribution
