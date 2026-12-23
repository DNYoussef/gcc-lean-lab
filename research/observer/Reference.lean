import PairRecovery
import Copies

/-! One independent, calibrated real pair as a reference. Each laboratory
has one half of the unknown pair and one half of the reference.
The data are expectations. See Hardy and Wootters, arXiv:1005.4870, and
the orientation discussion cited in Copies. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace QuantumInfo.Reference
open Matrix

def contrast (C : PairOp) := trace (C * K)

def signal (R C A B : PairOp) : Real :=
  trace ((kroneckerMap (fun x y => x * y) R C).submatrix regroup regroup *
    kroneckerMap (fun x y => x * y) A B)

/-- Measure K within each lab and compare the two binary results. -/
theorem factor (R C : PairOp) : signal R C K K = contrast R * contrast C :=
  regroup_K R C

/-- For a symmetric real reference, zero contrast makes a swap of just
the first lab's two indices invisible. -/
theorem swap (C : PairOp) (h : C.IsSymm) (zero : contrast C = 0)
    (a b c d : Bool) : C (a,b) (c,d) = C (c,b) (a,d) := by
  simp [contrast, K, J, trace, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply] at zero
  have h1 := h.apply (false,false) (true,true)
  have h2 := h.apply (false,true) (true,false)
  have h3 := h.apply (false,false) (true,false)
  have h4 := h.apply (false,true) (true,true)
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | linarith

theorem flip_signal_at (b : Bool) (C D : PairOp)
    (flip : forall a b c d : Bool, C (a,b) (c,d) = D (c,b) (a,d))
    (A B : PairOp) (sym : A.IsSymm) :
    signal (rho (!b)) C A B = signal (rho b) D A B := by
  let f : Equiv (Prod Four Four) (Prod Four Four) :=
    { toFun := fun p => ((p.2.1, p.1.2), (p.1.1, p.2.2))
      invFun := fun p => ((p.2.1, p.1.2), (p.1.1, p.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [signal, trace, diag_apply, mul_apply]
  rw [<- Fintype.sum_prod_type', <- Fintype.sum_prod_type']
  apply Fintype.sum_equiv f
  intro p
  simp only [submatrix_apply, kroneckerMap_apply, regroup, Equiv.prodProdProdComm,
    f, Equiv.coe_fn_mk]
  rw [flip_entry, flip, sym.apply p.1.1 p.2.1]

/-- Even the full family of separated product readings fails for the
two indistinguishable states if the reference has zero contrast. -/
theorem blind (C : PairOp) (h : C.IsSymm) (zero : contrast C = 0)
    (A B : PairOp) (sym : A.IsSymm) :
    signal (rho true) C A B = signal (rho false) C A B := by
  exact flip_signal_at false C C (swap C h zero) A B sym

def sufficient (C : PairOp) : Prop :=
  forall R S : PairOp, R.PosSemidef -> S.PosSemidef -> trace R = 1 -> trace S = 1 ->
    (forall a b, Pair.data R a b = Pair.data S a b) ->
    (forall A B : PairOp, A.IsSymm -> B.IsSymm ->
      signal R C A B = signal S C A B) -> R = S

/-- Exact criterion for universal recovery, conditional on the original
nine product data. The reference is known and independent of the target. -/
theorem sufficient_iff (C : PairOp) (h : C.IsSymm) :
    sufficient C <-> Ne (contrast C) 0 := by
  constructor
  . intro enough zero
    apply distinct
    refine enough _ _ (rho_positive true) (rho_positive false)
      (rho_normalized true) (rho_normalized false) ?_ (fun A B ha _ => blind C h zero A B ha)
    intro a b
    unfold Pair.data
    rw [product_statistics _ _ _ (Pair.projectors a).1,
      product_statistics _ _ _ (Pair.projectors a).1]
  intro nz R S hr hs nr ns same readings
  have sym : K.IsSymm := by simpa [Matrix.IsSymm] using K_symmetric
  have k := readings K K sym sym
  rw [factor, factor] at k
  have idK : Pair.identifies K := (Pair.identifies_iff K).mpr (by
    rw [K_squared, trace_one]
    norm_num [Fintype.card_prod])
  apply idK R S hr hs nr ns same
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show
    (contrast R - contrast S) * contrast C = 0 by rw [sub_mul,k,sub_self])).resolve_right nz)

/-- Exact error propagation. This also covers a reference of zero contrast. -/
theorem sensitivity (R S C : PairOp) :
    abs (signal R C K K - signal S C K K) =
    abs (contrast R - contrast S) * abs (contrast C) := by
  rw [factor, factor, <- sub_mul, abs_mul]

/-- Reversing an uncalibrated reference can mask a change in the target. -/
theorem uncalibrated (A B : PairOp) (h : A.IsSymm) :
    signal (rho true) (rho true) A B = signal (rho false) (rho false) A B := by
  exact flip_signal_at false _ _ (flip_entry false) A B h

end QuantumInfo.Reference
