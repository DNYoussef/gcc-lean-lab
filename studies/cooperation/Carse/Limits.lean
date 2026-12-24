import Carse.Translation

namespace Carse.Limits
open Carse Carse.V2 Carse.Alignment Carse.Cooperation Carse.Translation

-- The nominal recall can deteriorate as a function of the chosen intensity.
-- There is no assumption of perfect detection, independence or stationarity.
variable {O A : Type} (m : System O A)

def RecallBound (mode : Bool) (a : A) (drop : Real) (actual : Real -> Real) :=
  0 <= drop /\ drop <= m.recall mode a /\ m.recall mode a <= 1 /\
  forall r, 0 <= r -> r <= 1 ->
    m.recall mode a - drop*r <= actual r /\ actual r <= 1

theorem degradingRecall (mode : Bool) (a : A) (drop : Real) (actual : Real -> Real)
    (bounds : RecallBound m mode a drop actual)
    (baseline : V2.Limits m a) (buffer : m.pressure mode a * drop < m.curvature / 2)
    (r : Real) (pos : 0 < r) (unit : r <= 1) :
    veilingPayoff (m.pressure mode a) (m.fee mode a) m.curvature (1-actual r) r < 0 := by
  have h := baseline.2 mode
  have recall := (bounds.2.2.2 r pos.le unit).1
  have a1 := mul_le_mul_of_nonneg_left
    (show 1 - actual r <= 1 - m.recall mode a + drop*r by linarith) h.1
  have a2 := mul_le_mul_of_nonneg_left h.2.2.2 pos.le
  have a3 := mul_lt_mul_of_pos_right buffer (sq_pos_of_pos pos)
  unfold veilingPayoff
  linarith [mul_le_mul_of_nonneg_left a1 pos.le]

-- Keeping the nominal margin alone can fail. The first actual recall
-- equals the nominal recall. The second drops by half at full intensity.
theorem recallReversal :
    veilingPayoff (4:Real) 1 2 (1-3/4) 1 < 0 /\
    0 < veilingPayoff (4:Real) 1 2 (1-1/4) 1 := by
  norm_num [veilingPayoff]

-- A record can preserve the user's two options and silence the bystander.
def partialRoom : State :=
  {room false 1 with answer := fun person _ reply _ _ => if person then false else reply}

theorem bystander :
    Control partialRoom false /\ Not (Control partialRoom true) /\
    Not (Options (room false 0) partialRoom) := by
  have lost : Not (Control partialRoom true) :=
    fun h => Bool.false_ne_true (h false false false).2
  exact And.intro (fun _ _ _ => And.intro rfl rfl)
    (And.intro lost (fun h => Bool.false_ne_true (((h true).resolve_left lost).2)))

-- If a bystander would lose control without permission in any compatible
-- world, even a unanimous translated preference cannot justify this action.
theorem veto {X R : Type} [Fintype X] (sys : System O Bool) (K : State -> Prop)
    (obs : Bool -> Site K -> R) (preferred : Site K -> Bool)
    (cert : LocalReconstruction X obs preferred)
    {w u : Site K} (link : Linked obs w u) (person z : Bool)
    (refused : u.val.permission person = false)
    (loss : Not (Control (sys.step u.val (preferred w) z) person)) :
    Not (forall s, allowedStep sys K s (preferred s)) := by
  intro safe
  rw [translatedConstant obs preferred cert link] at loss
  have consent := ((((safe u z).2.2.1 person).resolve_left loss).2)
  exact Bool.false_ne_true (refused.symm.trans consent)

end Carse.Limits
