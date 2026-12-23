import Reference
import Gain

/-! Two independent real pairs, regrouped by laboratory.
The binary report is whether the local results agree. -/
set_option autoImplicit false
noncomputable section
namespace QuantumInfo.Reference
open Matrix Fuller.Gain

def matchProb (R C : PairOp) : Real :=
  trace ((kroneckerMap (fun x y => x * y) R C).submatrix regroup regroup *
    matchEffect)

theorem match_probability (R C : PairOp) (hr : trace R = 1) (hc : trace C = 1) :
    matchProb R C = (1 + contrast R * contrast C)/2 := by
  unfold contrast
  rw [matchProb,trace_match,regroup_trace,trace_kronecker,hr,hc,one_mul,regroup_K]

theorem contrast_bound (R : PairOp) (h : R.PosSemidef) (hr : trace R = 1) :
    abs (contrast R) <= 1 := by
  have pos (i : Bool) : 0 <= trace (R * effect i) := by
    have k := (h.conjTranspose_mul_mul_same (effect i)).trace_nonneg
    rw [(effect_positive i).isHermitian.eq, trace_mul_cycle, effect_squared,
      trace_mul_comm] at k
    exact k
  have sum : trace (R * effect true) + trace (R * effect false) = 1 := by
    rw [<- trace_add, <- mul_add, complete, mul_one, hr]
  rw [contrast,K_difference,mul_sub,trace_sub,abs_le]
  constructor <;> linarith [pos true, pos false]

theorem match_bounds (R C : PairOp) (h : R.PosSemidef) (k : C.PosSemidef)
    (hr : trace R = 1) (hc : trace C = 1) :
    0 <= matchProb R C /\ matchProb R C <= 1 := by
  have b : abs (contrast R * contrast C) <= 1 := by
    rw [abs_mul]
    exact (mul_le_mul (contrast_bound R h hr) (contrast_bound C k hc)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [match_probability R C hr hc]
  rw [abs_le] at b
  constructor <;> linarith [b.1,b.2]

/-- With positive prior weight on each target, the match report reduces
expected entropy exactly when the target contrasts differ and the common
reference has nonzero contrast. Gain is in natural log units. -/
theorem gain_iff (R S C : PairOp) (h : R.PosSemidef) (k : S.PosSemidef)
    (l : C.PosSemidef) (hr : trace R = 1) (hs : trace S = 1) (hc : trace C = 1)
    (p : Real) (hp : 0 < p) (hq : p < 1) :
    0 < gain p (matchProb R C) (matchProb S C) <->
      Ne (contrast R) (contrast S) /\ Ne (contrast C) 0 := by
  have a := match_bounds R C h l hr hc
  have b := match_bounds S C k l hs hc
  have test : 0 < gain p (matchProb R C) (matchProb S C) <->
      Ne (matchProb R C) (matchProb S C) :=
    Iff.intro (fun pos eq => pos.ne' ((no_gain_iff hp hq a.1 a.2 b.1 b.2).mpr eq))
      (gain_positive hp hq a.1 a.2 b.1 b.2)
  rw [test,match_probability R C hr hc,match_probability S C hs hc]
  constructor
  . intro ne
    constructor
    . intro e
      exact ne (by rw [e])
    . intro e
      exact ne (by rw [e,mul_zero,mul_zero])
  intro n eq
  have z : (contrast R - contrast S) * contrast C = 0 := by linarith
  exact n.1 (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right n.2))

end QuantumInfo.Reference
