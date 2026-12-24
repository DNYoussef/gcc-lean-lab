import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ContinuousSteps
noncomputable section

-- All primitives are jointly continuous on their stated domains.
structure Primitive where
  value : Prod Real Real -> Real
  domain : Set (Prod Real Real)
  regular : ContinuousOn value domain

structure Model where
  clock : Primitive
  state : Primitive
  clockInv : Primitive
  stateInv : Primitive
  field : Primitive
  stateDerivative : Primitive
  reciprocalClockDerivative : Primitive

structure Grid where
  a : Real
  b : Real
  initial : Real
  count : Nat
  positive : 0 < count

def delta (P : Model) (G : Grid) (q : Real) :=
  (P.clock.value (q,G.b) - P.clock.value (q,G.a))/(G.count : Real)

def time (P : Model) (G : Grid) (i : Nat) (q : Real) :=
  P.clock.value (q,G.a) + (i : Real)*delta P G q

def rate (P : Model) (q t z : Real) :=
  let x := P.clockInv.value (q,t)
  let y := P.stateInv.value (q,z)
  P.field.value (x,y) * P.stateDerivative.value (q,y) * P.reciprocalClockDerivative.value (q,x)

def halfState (P : Model) (G : Grid) (i : Nat) (q z : Real) :=
  z + (delta P G q / 2) * rate P q (time P G i q) z

def halfTime (P : Model) (G : Grid) (i : Nat) (q : Real) :=
  time P G i q + delta P G q / 2

def encoded (P : Model) (G : Grid) : Nat -> Real -> Real
  | 0, q => P.state.value (q,G.initial)
  | i+1, q =>
    let z := encoded P G i q
    z + delta P G q * rate P q (halfTime P G i q) (halfState P G i q z)

def endpoint (P : Model) (G : Grid) (q : Real) :=
  P.stateInv.value (q, encoded P G G.count q)

structure ValidRate (P : Model) (q t z : Real) : Prop where
  inTime : P.clockInv.domain (q,t)
  inState : P.stateInv.domain (q,z)
  inField : P.field.domain (P.clockInv.value (q,t),P.stateInv.value (q,z))
  inStateDerivative : P.stateDerivative.domain (q,P.stateInv.value (q,z))
  inClockDerivative : P.reciprocalClockDerivative.domain (q,P.clockInv.value (q,t))

structure Valid (P : Model) (G : Grid) (I : Set Real) : Prop where
  leftClock : forall q, I q -> P.clock.domain (q,G.a)
  rightClock : forall q, I q -> P.clock.domain (q,G.b)
  initialState : forall q, I q -> P.state.domain (q,G.initial)
  startRate : forall i, i < G.count -> forall q, I q ->
    ValidRate P q (time P G i q) (encoded P G i q)
  midRate : forall i, i < G.count -> forall q, I q ->
    ValidRate P q (halfTime P G i q) (halfState P G i q (encoded P G i q))
  finalDecode : forall q, I q -> P.stateInv.domain (q,encoded P G G.count q)

private theorem along (p : Primitive) {I : Set Real} {f g : Real -> Real}
    (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (ok : forall q, I q -> p.domain (f q,g q)) :
    ContinuousOn (fun q => p.value (f q,g q)) I :=
  p.regular.comp' (hf.prodMk hg) (fun {_} h => ok _ h)

private theorem rateContinuous (P : Model) {I : Set Real} {t z : Real -> Real}
    (ht : ContinuousOn t I) (hz : ContinuousOn z I)
    (ok : forall q, I q -> ValidRate P q (t q) (z q)) :
    ContinuousOn (fun q => rate P q (t q) (z q)) I := by
  have hx := along P.clockInv continuousOn_id ht (fun q h => (ok q h).inTime)
  have hy := along P.stateInv continuousOn_id hz (fun q h => (ok q h).inState)
  have hf := along P.field hx hy (fun q h => (ok q h).inField)
  have hs := along P.stateDerivative continuousOn_id hy (fun q h => (ok q h).inStateDerivative)
  have hc := along P.reciprocalClockDerivative continuousOn_id hx (fun q h => (ok q h).inClockDerivative)
  exact (hf.mul hs).mul hc

theorem endpointContinuous (P : Model) (G : Grid) (I : Set Real) (ok : Valid P G I) :
    ContinuousOn (endpoint P G) I := by
  have left := along P.clock continuousOn_id continuousOn_const ok.leftClock
  have right := along P.clock continuousOn_id continuousOn_const ok.rightClock
  have dt : ContinuousOn (delta P G) I := (right.sub left).div_const _
  have clock (i : Nat) : ContinuousOn (time P G i) I :=
    left.add (continuousOn_const.mul dt)
  have every (i : Nat) : i <= G.count -> ContinuousOn (encoded P G i) I := by
    induction i with
    | zero =>
      intro _
      exact along P.state continuousOn_id continuousOn_const ok.initialState
    | succ i ih =>
      intro hi
      have hin := Nat.lt_of_succ_le hi
      have z := ih (Nat.le_of_lt hin)
      have k1 := rateContinuous P (clock i) z (ok.startRate i hin)
      have zm : ContinuousOn (fun q => halfState P G i q (encoded P G i q)) I :=
        z.add ((dt.div_const 2).mul k1)
      have tm : ContinuousOn (halfTime P G i) I := (clock i).add (dt.div_const 2)
      have k2 := rateContinuous P tm zm (ok.midRate i hin)
      exact z.add (dt.mul k2)
  exact along P.stateInv continuousOn_id (every _ le_rfl) ok.finalDecode

theorem exactHit (P : Model) (G : Grid) (l h target : Real) (ord : l <= h)
    (ok : Valid P G (Set.Icc l h))
    (signs : (endpoint P G l < target /\ target < endpoint P G h) \/
      (endpoint P G h < target /\ target < endpoint P G l)) :
    Exists fun q => Set.Ioo l h q /\ endpoint P G q = target := by
  have cont := endpointContinuous P G _ ok
  have root : Exists fun q => Set.Icc l h q /\ endpoint P G q = target := by
    cases signs with
    | inl up => exact intermediate_value_Icc ord cont (And.intro up.1.le up.2.le)
    | inr dn => exact intermediate_value_Icc' ord cont (And.intro dn.1.le dn.2.le)
  apply Exists.elim root
  intro q prop
  have nl : Ne l q := by
    intro eq
    subst q
    cases signs with
    | inl up => exact (ne_of_lt up.1) prop.2
    | inr dn => exact (ne_of_gt dn.2) prop.2
  have nh : Ne q h := by
    intro eq
    subst q
    cases signs with
    | inl up => exact (ne_of_gt up.2) prop.2
    | inr dn => exact (ne_of_lt dn.1) prop.2
  exact Exists.intro q (And.intro (And.intro (lt_of_le_of_ne prop.1.1 nl)
    (lt_of_le_of_ne prop.1.2 nh)) prop.2)

theorem strictPassNeighborhood (P : Model) (G : Grid) (I : Set Real) (ok : Valid P G I)
    (q0 target tol : Real) (hq : I q0) (pass : |endpoint P G q0 - target| < tol) :
    Exists fun radius : Real => 0 < radius /\
      forall q, I q -> |q-q0| < radius -> |endpoint P G q - target| < tol := by
  have cont := endpointContinuous P G I ok
  have roots := Metric.continuousOn_iff.mp cont q0 hq
    (tol - |endpoint P G q0 - target|) (sub_pos.mpr pass)
  apply Exists.elim roots
  intro rad prop
  refine Exists.intro rad (And.intro prop.1 ?_)
  intro q hq' near
  have neigh := prop.2 q hq' (by simpa only [Real.dist_eq] using near)
  rw [Real.dist_eq] at neigh
  have decomp : endpoint P G q - target =
    (endpoint P G q - endpoint P G q0) + (endpoint P G q0 - target) := by ring
  rw [decomp]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith only [neigh])

def jump (q : Real) : Real := if q < 0 then -1 else 1

theorem jumpNoRoot (q : Real) : Ne (jump q) 0 := by
  unfold jump
  split <;> norm_num

theorem jumpDiscontinuous : Not (ContinuousOn jump (Set.Icc (-1) 1)) := by
  intro hc
  have low : jump (-1) <= 0 := by norm_num [jump]
  have high : 0 <= jump 1 := by norm_num [jump]
  have root : Exists fun q => Set.Icc (-1:Real) 1 q /\ jump q = 0 :=
    intermediate_value_Icc (by norm_num : (-1:Real) <= 1) hc (And.intro low high)
  apply Exists.elim root
  intro q prop
  exact jumpNoRoot q prop.2

theorem boundaryPassCanBeIsolated (q : Real) (h : Ne q 0) : 1 < 1 + q^2 := by
  have hp := sq_pos_of_ne_zero h
  linarith only [hp]

end
end ContinuousSteps

#print axioms ContinuousSteps.endpointContinuous
#print axioms ContinuousSteps.exactHit
#print axioms ContinuousSteps.strictPassNeighborhood
#print axioms ContinuousSteps.jumpDiscontinuous
