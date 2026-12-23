import UnifiedProbe
import ReferenceGain

/-! For normalized real two-rebit states with the same nine product
readings, a two-copy match captures all separated finite-copy tests.
Copies are independent. Each lab may couple all its local systems. -/
set_option autoImplicit false
noncomputable section
namespace Observer.CopyProbe
open Matrix QuantumInfo QuantumInfo.Pair QuantumInfo.Reference
open Observer.UnifiedProbe Observer.Recovery

def batch (I : Type) [Fintype I] (R : PairOp) :
    Matrix (Prod (Lab I) (Lab I)) (Prod (Lab I) (Lab I)) Real :=
  Matrix.of fun x y => Finset.univ.prod fun i =>
    R (x.1 i, x.2 i) (y.1 i, y.2 i)

def agrees (R S : PairOp) : Prop :=
  forall (L : Type) [Fintype L] [DecidableEq L] (A B : Matrix (Lab L) (Lab L) Real),
    A.IsSymm -> B.IsSymm ->
    trace (batch L R * kroneckerMap (fun x y => x * y) A B) =
    trace (batch L S * kroneckerMap (fun x y => x * y) A B)

theorem blind (R S : PairOp)
    (flip : forall a b c d : Bool, R (a,b) (c,d) = S (c,b) (a,d)) :
    agrees R S := by
  intro L _ _ A B ha _
  let swapA : Equiv (Prod (Prod (Lab L) (Lab L)) (Prod (Lab L) (Lab L)))
      (Prod (Prod (Lab L) (Lab L)) (Prod (Lab L) (Lab L))) :=
    { toFun := fun p => ((p.2.1, p.1.2), (p.1.1, p.2.2))
      invFun := fun p => ((p.2.1, p.1.2), (p.1.1, p.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simp only [trace, diag_apply, mul_apply]
  rw [<- Fintype.sum_prod_type', <- Fintype.sum_prod_type']
  apply Fintype.sum_equiv swapA
  intro p
  simp only [batch, of_apply, flip, kroneckerMap_apply, swapA,
    Equiv.coe_fn_mk, ha.apply p.1.1 p.2.1]

private theorem opposite (R S : PairOp)
    (hr : R.PosSemidef) (hs : S.PosSemidef)
    (same : forall a b, data R a b = data S a b)
    (neg : contrast R + contrast S = 0) :
    agrees R S := by
  have sym : (R + S).IsSymm := by
    simpa [IsHermitian, Matrix.IsSymm] using hr.1.add hs.1
  have z : contrast (R + S) = 0 := by
    rw [contrast, add_mul, trace_add]
    exact neg
  cases discrepancy R S hr hs same
  rename_i k h
  have eq := h.1
  apply blind
  intro a b c d
  have plus := QuantumInfo.Reference.swap _ sym z a b c d
  have diff := congrArg (fun M : PairOp => M (a,b) (c,d)) eq
  have rev := congrArg (fun M : PairOp => M (c,b) (a,d)) eq
  have hj : J c a = -J a c := by cases a <;> cases c <;> norm_num [J]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, K,
    kroneckerMap_apply, hj, neg_mul, mul_neg] at plus diff rev
  linarith only [plus, diff, rev]

private def pair : Equiv (Lab Bool) (Prod Bool Bool) where
  toFun x := (x true, x false)
  invFun x b := if b then x.1 else x.2
  left_inv x := by funext b; cases b <;> rfl
  right_inv _ := rfl

private theorem two (R : PairOp) :
    trace (batch Bool R * kroneckerMap (fun x y => x * y)
      (K.submatrix pair pair) (K.submatrix pair pair)) = contrast R * contrast R := by
  let e := Equiv.prodCongr pair pair
  have t : batch Bool R = ((kroneckerMap (fun x y => x * y) R R).submatrix
      regroup regroup).submatrix e e := by
    ext i j
    simp only [batch, of_apply, Fintype.prod_bool, submatrix_apply, kroneckerMap_apply]
    rfl
  have u : kroneckerMap (fun x y => x * y) (K.submatrix pair pair) (K.submatrix pair pair) =
      (kroneckerMap (fun x y => x * y) K K).submatrix e e := by
    ext i j
    rfl
  have tr (M : Matrix Four Four Real) : trace (M.submatrix e e) = trace M :=
    e.sum_comp (fun x => M x x)
  rw [t, u, submatrix_mul_equiv, tr, regroup_K]
  rfl

/-- Once the nine single-pair readings agree, the binary two-copy match
is as discriminating as the entire family of finite separated tests. -/
theorem complete_match (R S : PairOp) (hr : R.PosSemidef) (hs : S.PosSemidef)
    (nr : trace R = 1) (ns : trace S = 1)
    (same : forall a b, data R a b = data S a b) :
    agrees R S <-> matchProb R R = matchProb S S := by
  rw [match_probability R R nr nr, match_probability S S ns ns]
  constructor
  . intro h
    have sym : K.IsSymm := by simpa [Matrix.IsSymm] using K_symmetric
    have s := sym.submatrix pair
    have eq := h Bool _ _ s s
    rw [two, two] at eq
    rw [eq]
  intro h
  have eq : (contrast R - contrast S) * (contrast R + contrast S) = 0 := by
    nlinarith only [h]
  cases mul_eq_zero.mp eq with
  | inr neg => exact opposite R S hr hs same neg
  | inl zero =>
    have idK : identifies K := (identifies_iff K).mpr (by
      rw [K_squared, trace_one]
      norm_num [Fintype.card_prod])
    have e := idK _ _ hr hs nr ns same (sub_eq_zero.mp zero)
    rw [e]
    intro L _ _ A B _ _
    rfl

theorem amplitude (D : Fiber) : contrast D.val = 2 * (parameter D).val - 1 := by
  have sum : trace (D.val * effect true) + trace (D.val * effect false) = 1 := by
    rw [<- trace_add, <- mul_add, complete, mul_one, D.property.2.1]
  rw [contrast, K_difference, mul_sub, trace_sub]
  change _ = 2 * trace (D.val * effect true) - 1
  linarith only [sum]

theorem fiber_iff (D E : Fiber) :
    agrees D.val E.val <->
      (parameter D).val = (parameter E).val \/
      (parameter D).val + (parameter E).val = 1 := by
  have same : forall a b, data D.val a b = data E.val a b := by
    rw [D.property.2.2, E.property.2.2]
    intros
    rfl
  have d := D.property.2.1
  have e := E.property.2.1
  rw [complete_match _ _ D.property.1 E.property.1 d e same,
    match_probability _ _ d d, match_probability _ _ e e, amplitude, amplitude]
  constructor
  . intro h
    have eq : ((parameter D).val - (parameter E).val) *
        ((parameter D).val + (parameter E).val - 1) = 0 := by nlinarith only [h]
    exact (mul_eq_zero.mp eq).imp sub_eq_zero.mp sub_eq_zero.mp
  intro h
  cases h with
  | inl eq => rw [eq]
  | inr eq =>
    rw [show (parameter D).val = 1 - (parameter E).val by linarith only [eq]]
    ring

end Observer.CopyProbe
