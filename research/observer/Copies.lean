import QuantumInfo
import Mathlib.Data.Fintype.Pi

/-! Separated collective measurements on two-rebit pairs.
See Q. C. Zhang, Real-Gate Readout of the Two-Rebit Tomographic Defect
(doi:10.5281/zenodo.21926013) for finite-copy blindness and orientation. -/

noncomputable section
namespace QuantumInfo
open Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Lab (I : Type) := I -> Bool

/-- Independent pairs, grouped by lab. Each label may be different. -/
def copies (s : I -> Bool) :
    Matrix (Prod (Lab I) (Lab I)) (Prod (Lab I) (Lab I)) Real :=
  Matrix.of fun x y => Finset.univ.prod fun i =>
    rho (s i) (x.1 i, x.2 i) (y.1 i, y.2 i)

theorem flip_entry (b a c d e : Bool) :
    rho (!b) (a, c) (d, e) = rho b (d, c) (a, e) := by
  have h : J d a = -J a d := by cases a <;> cases d <;> norm_num [J]
  cases b <;> simp [rho, effect, K, kroneckerMap_apply, one_apply,
    Prod.ext_iff, eq_comm (a := d) (b := a), h, sub_eq_add_neg]

/-- Flip all labels at once. Alice may couple all her copies.
Even symmetry of Bob's matrix is unnecessary. -/
theorem copies_complement (s : I -> Bool) (A B : Matrix (Lab I) (Lab I) Real)
    (hA : A.IsSymm) :
    trace (copies (fun i => !(s i)) * kroneckerMap (fun x y => x * y) A B) =
    trace (copies s * kroneckerMap (fun x y => x * y) A B) := by
  let swapA : Equiv (Prod (Prod (Lab I) (Lab I)) (Prod (Lab I) (Lab I)))
      (Prod (Prod (Lab I) (Lab I)) (Prod (Lab I) (Lab I))) :=
    { toFun := fun p => ((p.2.1, p.1.2), (p.1.1, p.2.2))
      invFun := fun p => ((p.2.1, p.1.2), (p.1.1, p.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [trace, diag_apply, mul_apply]
  rw [<- Fintype.sum_prod_type', <- Fintype.sum_prod_type']
  apply Fintype.sum_equiv swapA
  intro p
  simp only [copies, of_apply, flip_entry, kroneckerMap_apply, swapA,
    Equiv.coe_fn_mk, hA.apply p.1.1 p.2.1]

theorem identical_copies (A B : Matrix (Lab I) (Lab I) Real) (hA : A.IsSymm) :
    trace (copies (fun _ : I => false) * kroneckerMap (fun x y => x * y) A B) =
    trace (copies (fun _ : I => true) * kroneckerMap (fun x y => x * y) A B) :=
  copies_complement (fun _ => true) A B hA

abbrev Four := Prod (Prod Bool Bool) (Prod Bool Bool)

abbrev regroup := Equiv.prodProdProdComm Bool Bool Bool Bool

theorem regroup_trace (M : Matrix Four Four Real) :
    trace (M.submatrix regroup regroup) = trace M :=
  regroup.sum_comp (fun x => M x x)

/-- Group the first and reference pairs by lab instead of by source. -/
def withReference (b c : Bool) : Matrix Four Four Real :=
  (kroneckerMap (fun x y => x * y) (rho b) (rho c)).submatrix regroup regroup

theorem K_difference : K = effect true - effect false := by
  simp [effect]
  module

theorem regroup_K (R C : PairOp) :
    trace ((kroneckerMap (fun x y => x * y) R C).submatrix regroup regroup *
      kroneckerMap (fun x y => x * y) K K) = trace (R * K) * trace (C * K) := by
  have he : kroneckerMap (fun x y => x * y) K K =
      (kroneckerMap (fun x y => x * y) K K).submatrix regroup regroup := by
    ext i j
    simp [K, kroneckerMap_apply, regroup, Equiv.prodProdProdComm]
    ring
  rw [he, submatrix_mul_equiv, regroup_trace, <- mul_kronecker_mul, trace_kronecker]

theorem reference_statistics (b c : Bool) :
    trace (withReference b c * kroneckerMap (fun x y => x * y) K K) =
      if b = c then 1 else -1 := by
  have hk (x : Bool) : trace (rho x * K) = if x then 1 else -1 := by
    rw [K_difference, mul_sub, trace_sub, joint_statistics, joint_statistics]
    cases x <;> norm_num
  rw [withReference, regroup_K, hk, hk]
  cases b <;> cases c <;> norm_num

/-- The labs compare their binary outcomes by classical communication. -/
def matchEffect : Matrix Four Four Real :=
  kroneckerMap (fun x y => x * y) (effect true) (effect true) +
  kroneckerMap (fun x y => x * y) (effect false) (effect false)

theorem trace_match (M : Matrix Four Four Real) :
    trace (M * matchEffect) =
      (trace M + trace (M * kroneckerMap (fun x y => x * y) K K))/2 := by
  have hm : matchEffect = HSMul.hSMul (1 / 2 : Real)
      (1 + kroneckerMap (fun x y => x * y) K K) := by
    ext i j
    simp [matchEffect, effect, kroneckerMap_apply, one_apply, Prod.ext_iff]
    split_ifs <;> first | ring1 | grind
  rw [hm, mul_smul_comm, mul_add, mul_one, trace_smul, trace_add, smul_eq_mul]
  ring

theorem reference_match (b c : Bool) :
    trace (withReference b c * matchEffect) = if b = c then 1 else 0 := by
  have hn : trace (withReference b c) = 1 := by
    rw [withReference, regroup_trace, trace_kronecker, rho_normalized, rho_normalized, one_mul]
  rw [trace_match, hn, reference_statistics]
  split <;> norm_num

end QuantumInfo
