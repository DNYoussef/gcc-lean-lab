import ContinuousSteps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace InvisibleClock
open ContinuousSteps
noncomputable section

def sample (P : Model) (G : Grid) (q : Real) (j : Nat) :=
  P.clock.value (q,G.a) + (j : Real)*(delta P G q / 2)

theorem evenSample (P : Model) (G : Grid) (q : Real) (i : Nat) :
    sample P G q (2*i) = time P G i q := by
  unfold sample time
  push_cast
  ring

theorem oddSample (P : Model) (G : Grid) (q : Real) (i : Nat) :
    sample P G q (2*i+1) = halfTime P G i q := by
  unfold sample halfTime time
  push_cast
  ring

def physical (P : Model) (G : Grid) (q : Real) (j : Nat) :=
  P.clockInv.value (q,sample P G q j)

structure Match (P V : Model) (G : Grid) (q : Real) : Prop where
  span : delta P G q = delta V G q
  encodeState : P.state.value = V.state.value
  decodeState : P.stateInv.value = V.stateInv.value
  stateFactor : P.stateDerivative.value = V.stateDerivative.value
  field : P.field.value = V.field.value
  sameX : forall j, j < 2*G.count -> physical P G q j = physical V G q j
  clockFactor : forall j, j < 2*G.count ->
    P.reciprocalClockDerivative.value (q,physical P G q j) =
    V.reciprocalClockDerivative.value (q,physical V G q j)

theorem sampleRate (P V : Model) (G : Grid) (q : Real) (h : Match P V G q)
    (j : Nat) (hj : j < 2*G.count) (z : Real) :
    rate P q (sample P G q j) z = rate V q (sample V G q j) z := by
  change P.field.value (physical P G q j,P.stateInv.value (q,z)) *
      P.stateDerivative.value (q,P.stateInv.value (q,z)) *
      P.reciprocalClockDerivative.value (q,physical P G q j) = _
  rw [h.clockFactor j hj, h.sameX j hj, h.field, h.stateFactor, h.decodeState]
  rfl

structure Agreement (P V : Model) (G : Grid) (q : Real) : Prop where
  encodedStates : forall i, i <= G.count -> encoded P G i q = encoded V G i q
  midpointStates : forall i, i < G.count ->
    halfState P G i q (encoded P G i q) = halfState V G i q (encoded V G i q)
  decodedStates : forall i, i <= G.count ->
    P.stateInv.value (q,encoded P G i q) = V.stateInv.value (q,encoded V G i q)
  decodedMidpoints : forall i, i < G.count ->
    P.stateInv.value (q,halfState P G i q (encoded P G i q)) =
      V.stateInv.value (q,halfState V G i q (encoded V G i q))
  final : endpoint P G q = endpoint V G q

theorem sameStages (P V : Model) (G : Grid) (q : Real) (h : Match P V G q) :
    Agreement P V G q := by
  have half (i : Nat) (hi : i < G.count) (z : Real) :
      halfState P G i q z = halfState V G i q z := by
    have hr := sampleRate P V G q h (2*i) (by omega) z
    rw [evenSample,evenSample] at hr
    unfold halfState
    rw [hr,h.span]
  have every (i : Nat) : i <= G.count -> encoded P G i q = encoded V G i q := by
    induction i with
    | zero =>
      intro _
      change P.state.value (q,G.initial) = V.state.value (q,G.initial)
      rw [h.encodeState]
    | succ i ih =>
      intro hi
      have hin := Nat.lt_of_succ_le hi
      have he := ih (Nat.le_of_lt hin)
      have hm := half i hin (encoded V G i q)
      have hr := sampleRate P V G q h (2*i+1) (by omega) (halfState V G i q (encoded V G i q))
      rw [oddSample,oddSample] at hr
      simp only [encoded,he,hm,h.span,hr]
  have mids (i : Nat) (hi : i < G.count) :
      halfState P G i q (encoded P G i q) = halfState V G i q (encoded V G i q) := by
    rw [every i hi.le, half i hi]
  constructor
  case encodedStates => exact every
  case midpointStates => exact mids
  case decodedStates => intro i hi; rw [h.decodeState,every i hi]
  case decodedMidpoints => intro i hi; rw [h.decodeState,mids i hi]
  case final => unfold endpoint; rw [h.decodeState,every G.count le_rfl]

def g (r : Real) := r*(1-r)
def frequency : Real := 64*Real.pi
def phase (Q : Real -> Real) (r : Real) := frequency*(Q r/Q 1)
def coefficient (d D r : Real) := d*D*(g r)^2/frequency
def perturbed (Q : Real -> Real) (d D r : Real) :=
  Q r + coefficient d D r * (Real.sin (phase Q r))^2

def correctionSlope (Q : Real -> Real) (d D r v : Real) :=
  d*D*g r * ((2*(1-2*r)/frequency) * (Real.sin (phase Q r))^2 +
    g r * (v/Q 1) * Real.sin (2*phase Q r))

theorem perturbDerivative (Q : Real -> Real) (d D r v : Real) (hQ : HasDerivAt Q v r) :
    HasDerivAt (perturbed Q d D) (v + correctionSlope Q d D r v) r := by
  have hv := hasDerivAt_id r
  have hg : HasDerivAt g (1-2*r) r := by
    apply (hv.mul ((hasDerivAt_const r (1:Real)).sub hv)).congr_deriv
    simp
    ring
  have hp : HasDerivAt (phase Q) (frequency*(v/Q 1)) r := (hQ.div_const _).const_mul _
  have hc := ((hg.pow 2).const_mul (d*D)).div_const frequency
  apply (hQ.add (hc.mul (hp.sin.pow 2))).congr_deriv
  unfold correctionSlope
  rw [Real.sin_two_mul]
  simp only [Pi.pow_apply]
  have hw : Ne frequency 0 := ne_of_gt (mul_pos (by norm_num : (0:Real) < 64) Real.pi_pos)
  field_simp [hw]
  ring

theorem unchangedAtNode (Q : Real -> Real) (d D r v : Real) (j : Nat)
    (hQ : HasDerivAt Q v r) (node : Q r/Q 1 = (j : Real)/64) :
    perturbed Q d D r = Q r /\ HasDerivAt (perturbed Q d D) v r := by
  have angle : phase Q r = (j : Real)*Real.pi := by
    unfold phase frequency
    rw [node]
    ring
  have sine : Real.sin (phase Q r) = 0 := by rw [angle, Real.sin_nat_mul_pi]
  constructor
  case left => simp [perturbed,sine]
  case right =>
    simpa [correctionSlope,Real.sin_two_mul,sine] using perturbDerivative Q d D r v hQ

theorem inverseSample {I : Set Real} {base new : Real -> Real} {x y target : Real}
    (hmono : StrictMonoOn new I) (hx : I x) (hy : I y) (hb : base x = target)
    (holds : new x = base x) (candidate : new y = target) : x = y :=
  hmono.injOn hx hy (holds.trans (hb.trans candidate.symm))

theorem distinctOffGrid (Q : Real -> Real) (D a b r : Real) (hD : 0 < D)
    (ha : a < b) (hr : 0 < r) (hr1 : r < 1) (halfNode : Q r/Q 1 = 1/128) :
    perturbed Q a D r < perturbed Q b D r := by
  have angle : phase Q r = Real.pi/2 := by
    unfold phase frequency
    rw [halfNode]
    ring
  have gg : 0 < g r := mul_pos hr (sub_pos.mpr hr1)
  have freq : 0 < frequency := mul_pos (by norm_num) Real.pi_pos
  have bigger := mul_lt_mul_of_pos_right ha (div_pos (mul_pos hD (sq_pos_of_pos gg)) freq)
  simp only [perturbed,coefficient,angle,Real.sin_pi_div_two,one_pow,mul_one]
  have rearrange (p : Real) : p*D*g r^2/frequency = p*(D*g r^2/frequency) := by ring
  rw [rearrange a,rearrange b]
  linarith only [bigger]

theorem offGridExists (Q : Real -> Real) (D a b : Real) (hD : 0 < D) (hab : a < b)
    (hQ : ContinuousOn Q (Set.Icc 0 1)) (left : Q 0 = 0) (right : 0 < Q 1) :
    Exists fun r => Set.Ioo (0:Real) 1 r /\ perturbed Q a D r < perturbed Q b D r := by
  have lo : Q 0 < Q 1/128 := by rw [left]; linarith only [right]
  have hi : Q 1/128 < Q 1 := by linarith only [right]
  have root : Exists fun r => Set.Icc (0:Real) 1 r /\ Q r = Q 1/128 :=
    intermediate_value_Icc (by norm_num : (0:Real) <= 1) hQ (And.intro lo.le hi.le)
  apply Exists.elim root
  intro r prop
  have l : 0 < r := by
    apply lt_of_le_of_ne prop.1.1
    intro bad
    subst r
    exact (ne_of_lt lo) prop.2
  have h : r < 1 := by
    apply lt_of_le_of_ne prop.1.2
    intro bad
    subst r
    exact (ne_of_gt hi) prop.2
  have frac : Q r/Q 1 = 1/128 := by
    rw [prop.2]
    field_simp [ne_of_gt right]
  exact Exists.intro r (And.intro (And.intro l h) (distinctOffGrid Q D a b r hD hab l h frac))

theorem continuousFamily (Q : Real -> Real) (D r : Real) :
    Continuous (fun d => perturbed Q d D r) := by
  unfold perturbed coefficient
  fun_prop

-- Equal sampled times alone do not suffice, even for a smooth increasing clock.
def cubicClock (x : Real) := x + x*(x-1/2)*(x-1)

theorem cubicSamples : cubicClock 0 = 0 /\ cubicClock (1/2) = 1/2 /\ cubicClock 1 = 1 := by
  norm_num [cubicClock]

theorem cubicSlope (r : Real) :
    HasDerivAt cubicClock (3*(r-1/2)^2 + 3/4) r := by
  have hv := hasDerivAt_id r
  have h1 := hv.sub_const (1/2)
  have h2 := hv.sub_const 1
  convert hv.add ((hv.mul h1).mul h2) using 1
  simp
  ring

theorem distinctOneStep : Ne (1:Real) (1/(3/4)) := by norm_num

end
end InvisibleClock

#print axioms InvisibleClock.sameStages
#print axioms InvisibleClock.perturbDerivative
#print axioms InvisibleClock.unchangedAtNode
#print axioms InvisibleClock.inverseSample
#print axioms InvisibleClock.distinctOffGrid
#print axioms InvisibleClock.offGridExists
#print axioms InvisibleClock.continuousFamily
#print axioms InvisibleClock.cubicSlope
