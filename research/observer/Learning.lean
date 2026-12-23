import Parity
import Reference
import Gain

/-! The Born probabilities define classical binary channels.
The reference is independently prepared and its realized label is
hidden. q is its known probability of having label true. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Learning
open QuantumInfo Fuller.Gain Observer.Parity Matrix

def outcome (b c i j : Bool) :=
  trace (withReference b c * kroneckerMap (fun x y => x * y) (effect i) (effect j))

/-- Complementing both labels transposes Alice's indices.
Her real symmetric projection cannot detect the change. -/
private theorem flip (b c i j : Bool) :
    outcome (!b) (!c) i j = outcome b c i j := by
  have symm : (effect i).IsSymm := by
    have h := (effect_positive i).isHermitian.eq
    simpa [Matrix.IsSymm] using h
  exact QuantumInfo.Reference.flip_signal_at b _ _ (flip_entry c) _ _ symm

def alice (b c : Bool) := outcome b c true true + outcome b c true false
def bob (b c : Bool) := outcome b c true true + outcome b c false true

theorem local_fair (b c : Bool) : alice b c = 1/2 /\ bob b c = 1/2 := by
  have known (x : Bool) : alice x true = 1/2 /\ bob x true = 1/2 :=
    And.intro (margins x).1 (margins x).2.1
  cases c
  . have r (i j : Bool) : outcome b false i j = outcome (!b) true i j := by
      simpa using flip (!b) true i j
    unfold alice bob
    simp only [r]
    exact known (!b)
  . exact known b

def single (lab : Bool -> Bool -> Real) (q : Real) (b : Bool) :=
  mix q (lab b true) (lab b false)

theorem alone (p q : Real) :
    bits p (single alice q true) (single alice q false) = 0 /\
    bits p (single bob q true) (single bob q false) = 0 := by
  have z : mix q (1/2) (1/2) = 1/2 := by unfold mix; ring
  have fa (b c : Bool) := (local_fair b c).1
  have fb (b c : Bool) := (local_fair b c).2
  simp only [single,fa,fb,z]
  have h : mix p (1/2) (1/2) = 1/2 := by unfold mix; ring
  unfold bits gain
  rw [h]
  constructor <;> ring

def agree (q : Real) (b : Bool) :=
  mix q (trace (withReference b true * matchEffect))
    (trace (withReference b false * matchEffect))

def learned (p q : Real) := bits p (agree q true) (agree q false)

theorem channel (p q : Real) : learned p q = bits p q (1-q) := by
  simp [learned,agree,reference_match,mix]

theorem known (p : Real) (hp : 0 <= p) (hp' : p <= 1) :
    learned p 1 = H p / Real.log 2 := by
  rw [channel,sub_self]
  exact (perfect_max (x := 1) (y := 0) hp hp' zero_le_one le_rfl le_rfl zero_le_one).2

theorem uninformative {p q : Real} (hp : 0 < p) (hp' : p < 1)
    (hq : 0 <= q) (hq' : q <= 1) :
    learned p q = 0 <-> q = 1/2 := by
  rw [channel,bits,div_eq_zero_iff]
  have h := Real.log_pos (by norm_num : (1 : Real) < 2)
  rw [or_iff_left (ne_of_gt h),
    no_gain_iff hp hp' hq hq' (by linarith) (by linarith)]
  constructor <;> intro a <;> linarith

theorem fair_target (q : Real) (hq : 0 <= q) (hq' : q <= 1) :
    learned (1/2) q = 1 - H q / Real.log 2 := by
  have symm : H (1-q) = H q := by unfold H; rw [sub_sub_cancel,add_comm]
  have mix_half : mix (1/2) q (1-q) = 1/2 := by unfold mix; ring
  have peak := (fair_peak hq hq').1
  rw [channel,bits,gain,mix_half,symm]
  calc
    _ = H (1/2) / Real.log 2 - H q / Real.log 2 := by ring
    _ = _ := by rw [peak]

end Observer.Learning
#print axioms Observer.Learning.alone
#print axioms Observer.Learning.channel
#print axioms Observer.Learning.known
#print axioms Observer.Learning.uninformative
#print axioms Observer.Learning.fair_target
