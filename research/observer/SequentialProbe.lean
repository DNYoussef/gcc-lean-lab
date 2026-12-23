import UnifiedProbe

/-! Insert a local projective measurement, discard its result, then
read the usual joint effect. We assume the Lueders update explicitly. -/
set_option autoImplicit false
noncomputable section
namespace Observer.SequentialProbe
open QuantumInfo QuantumInfo.Pair Matrix
open Observer.UnifiedProbe Observer.DualReading Observer.Gravity Observer.Recovery

/-- Measure the first rebit in the standard basis. -/
def firstBit (b : Bool) : PairOp :=
  diagonal (fun i => if i.1 = b then 1 else 0)

theorem projective (b : Bool) :
    (firstBit b).conjTranspose = firstBit b /\
    firstBit b * firstBit b = firstBit b /\
    firstBit b * firstBit (!b) = 0 /\
    firstBit b + firstBit (!b) = 1 := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . ext i j
    by_cases h : i = j
    . subst j
      simp [firstBit]
    simp [firstBit, diagonal_apply_ne _ (Ne.symm h), h]
  . ext i j
    cases b <;> cases hi : i.1 <;> simp [firstBit, diagonal_apply, hi]
    all_goals
      intro hj e
      subst j
      simp [hi] at hj
  . ext i j
    cases b <;> cases hi : i.1 <;> simp [firstBit, diagonal_apply, hi]
    all_goals
      intro hj e
      subst j
      simp [hi] at hj
  . ext i j
    cases b <;> cases hi : i.1 <;> simp [firstBit, diagonal_apply, one_apply, hi]

theorem noncommuting : Ne (firstBit true * effect true) (effect true * firstBit true) := by
  intro h
  have bad := congrArg (fun M : PairOp => M (true,true) (false,false)) h
  norm_num [firstBit, diagonal_mul, mul_diagonal, effect, K, kroneckerMap_apply, J,
    one_apply] at bad

/-- State update on forgetting the local result. -/
def forgetBit (F : PairOp) :=
  firstBit true * F * firstBit true + firstBit false * F * firstBit false

theorem reset (D : Fiber) : forgetBit D.val = mixture (1/2) := by
  rw [<- state_parameter D]
  ext i j
  cases hi : i.1 <;> cases hj : j.1 <;>
    norm_num [forgetBit, firstBit, mul_diagonal, diagonal_mul, state, mixture, rho,
      effect, K, kroneckerMap_apply, J, one_apply, Prod.ext_iff, hi, hj] <;> split <;> ring

theorem after (D : Fiber) : trace (forgetBit D.val * effect true) = 1/2 := by
  rw [reset]
  exact (hidden _ (by norm_num) (by norm_num)).2

/-- False means direct readout. True means insertion with no postselection. -/
def table (p : Prob) (insert : Bool) : Real := if insert then 1/2 else p.val

theorem statistics (D : Fiber) (insert : Bool) :
    trace ((if insert then forgetBit D.val else D.val) * effect true) =
      table (parameter D) insert := by
  cases insert
  . rfl
  exact after D


/-- On any fiber of the nine products, the same first-bit dephasing
erases every remaining difference. The poststate need not be the
midpoint of the original two states. -/
theorem erased (R S : PairOp) (r : R.PosSemidef) (s : S.PosSemidef)
    (same : forall a b, data R a b = data S a b) :
    forgetBit R = forgetBit S := by
  cases discrepancy R S r s same
  rename_i c h
  have diag (b : Bool) : firstBit b * K * firstBit b = 0 := by
    ext i j
    cases hi : i.1 <;> cases hj : j.1 <;> cases b <;>
      norm_num [firstBit, diagonal_mul, mul_diagonal, K, kroneckerMap_apply,
        J, hi, hj]
  apply sub_eq_zero.mp
  rw [show forgetBit R - forgetBit S = forgetBit (R-S) by
    simp only [forgetBit, mul_sub, sub_mul]
    abel]
  rw [h.1]
  simp only [forgetBit, Matrix.mul_smul, Matrix.smul_mul, diag, smul_zero, zero_add]

/-- A fixed detector, even nonlinear, cannot distinguish two such states
by more than its two allowed changes under the discarded measurement.
Setting both tolerances to zero gives exact independence. -/
theorem remote_bound (R S : PairOp) (r : R.PosSemidef) (s : S.PosSemidef)
    (same : forall a b, data R a b = data S a b)
    (readout : PairOp -> Real) (u v : Real)
    (left : abs (readout R - readout (forgetBit R)) <= u)
    (right : abs (readout S - readout (forgetBit S)) <= v) :
    abs (readout R - readout S) <= u + v := by
  rw [erased R S r s same] at left
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp left, abs_le.mp right]

variable {P : Type} (T : P -> SymForm) (k L width : Real)

/-- Separate calibrations for the two protocols still reproduce the data. -/
theorem separate (point : P) (hw : 0 < width) : GravityTable T k L width table := by
  let half : Prob := Subtype.mk (1/2) (by norm_num)
  let one : Prob := Subtype.mk 1 (by norm_num)
  let zero : Prob := Subtype.mk 0 (by norm_num)
  refine Exists.intro (fun b => if b then probeAt point half half else probeAt point one zero) ?_
  intro p R sol b
  rw [contraction T k L width hw p sol]
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, high_probeAt] <;>
    simp [table, response, half, one, zero, probeAt]
  ring

/-- Requiring one unchanged final probe on the same solution in both
protocols fails. An invasive classical instrument is outside this claim. -/
theorem no_static :
    Not (Exists fun a : Probe P => forall (p : Prob) R,
      Solves R T k (L + width * p.val) -> forall b, calibrated T k L width R a = table p b) := by
  intro h
  cases h; rename_i a ha
  let zero : Prob := Subtype.mk 0 (by norm_num)
  cases realize T k (L + width * zero.val); rename_i R sol
  have eq := (ha zero R sol false).symm.trans (ha zero R sol true)
  norm_num [table, zero] at eq

end Observer.SequentialProbe
