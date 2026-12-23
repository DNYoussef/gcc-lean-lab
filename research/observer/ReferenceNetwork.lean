import Sampling
import ReferenceGain
import Discovery.Resistance

/-! A calibrated anchor and a remote reference. The graph budget is an
external bound on contrast differences, independent of the trial count. -/
set_option autoImplicit false
noncomputable section
namespace QuantumInfo.ReferenceNetwork
open MeasureTheory ProbabilityTheory Discovery.Entropy QuantumInfo.Reference QuantumInfo.Sampling Matrix

/-- Turn a comparison budget into a calibration error at the remote site. -/
theorem transfer {P E : Type} [Fintype E] {a b : E -> P} {w : E -> Real}
    {i j : P} (C : P -> PairOp) (hw : forall e, 0 <= w e)
    (path : Linked a b w i j) (ne : Ne i j) {eps : Real} (he : 0 <= eps)
    (budget : resistance a b w i j * energy a b w (fun p => contrast (C p)) <= eps^2) :
    abs (contrast (C j) - contrast (C i)) <= eps := by
  have ctrl := ((resistance_spec hw path ne).2 _).mpr le_rfl
  have d := (ctrl (fun p => contrast (C p))).trans budget
  rw [abs_le]
  constructor <;> nlinarith

/-- Given only a calibration interval, every admissible remote reference
gives positive expected gain exactly when the interval excludes zero. -/
theorem remote_gain_iff (R S A : PairOp) (h : R.PosSemidef) (k : S.PosSemidef)
    (hr : trace R = 1) (hs : trace S = 1)
    (p : Real) (hp : 0 < p) (hq : p < 1) (diff : Ne (contrast R) (contrast S))
    (eps : Real) :
    (forall C : PairOp, C.PosSemidef -> trace C = 1 -> abs (contrast C - contrast A) <= eps ->
      0 < Fuller.Gain.gain p (matchProb R C) (matchProb S C)) <-> eps < abs (contrast A) := by
  constructor
  . intro all
    by_contra! wide
    let C : PairOp := HSMul.hSMul (1 / 4 : Real) (1 : PairOp)
    have l : C.PosSemidef := (PosSemidef.one : (1 : PairOp).PosSemidef).smul
      (by norm_num : (0:Real) <= 1 / 4)
    have hc : trace C = 1 := by norm_num [C, trace_smul, trace_one, Fintype.card_prod]
    have z : contrast C = 0 := by
      unfold contrast C
      rw [smul_mul_assoc, one_mul, trace_smul, K, trace_kronecker]
      simp [trace, J]
    have drift : abs (contrast C - contrast A) <= eps := by
      rwa [z, zero_sub, abs_neg]
    exact ((gain_iff R S C h k l hr hs hc p hp hq).mp (all C l hc drift)).2 z
  intro safe C l hc drift
  apply (gain_iff R S C h k l hr hs hc p hp hq).mpr
  refine And.intro diff ?_
  intro z
  rw [z, zero_sub, abs_neg] at drift
  exact safe.not_ge drift

/-- Score both targets using anchor A alone. The true mean comes from
remote C. A strict gap makes the bound decay with the number of trials. -/
theorem remote_choice {O : Type} [MeasurableSpace O] {mu : Measure O} [IsProbabilityMeasure mu]
    {n : Nat} {X : Fin n -> O -> Real} (R S A C : PairOp)
    (h : R.PosSemidef) (hr : trace R = 1) (hn : 0 < n) (ind : iIndepFun X mu)
    (meas : forall i, Measurable (X i))
    (bounded : forall i w, Membership.mem (Set.Icc (-1 : Real) 1) (X i w))
    (avg : forall i, integral mu (X i) = signal R C K K)
    {eps : Real} (drift : abs (contrast C - contrast A) <= eps)
    (gap : eps < abs (signal R A K K - signal S A K K)/2) :
    mu.real (setOf fun w =>
      abs (total X w - n * signal S A K K) <= abs (total X w - n * signal R A K K)) <=
      2 * Real.exp (-(n:Real) * (abs (signal R A K K - signal S A K K)/2 - eps)^2 / 2) := by
  refine with_bias hn ind meas bounded (signal R C K K) _ _ eps avg ?_ gap.le
  rw [factor, factor, <- mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (contrast_bound R h hr)).trans drift

end QuantumInfo.ReferenceNetwork
