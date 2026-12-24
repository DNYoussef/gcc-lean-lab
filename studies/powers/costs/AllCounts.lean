import EveryPrice
import Reuse
import OddLogState
import OddLogTime
import PlainCounts
import OddPower

set_option autoImplicit false
namespace AllCounts
open TimePowers EveryCount
noncomputable section

-- Indices now count complete grids, starting with one step.
-- The old four-budget indexing only appears behind the Reuse.known guard.
def extra (i : Nat) : Real := match i with
  | 235 => RepeatedLogTime.run 3 3
  | 253 => RepeatedLogState.endpoint 3
  | 255 => Ordinary.endpoint 3
  | 435 => RepeatedLogTime.run 5 5
  | 453 => RepeatedLogState.endpoint 5
  | 455 => Ordinary.endpoint 5
  | _ => OddPower.result i

def accepted (other : Nat -> Prop) (i : Nat) : Prop :=
  if Membership.mem fresh i then 1000000 * |extra i - exactY| <= exactY
  else if Membership.mem Reuse.known i then Both.passes Capstone.result other (oldIndex i)
  else other i

theorem unrestricted (other : Nat -> Prop) (i : Nat)
    (ha : Not (Membership.mem fresh i)) (hb : Not (Membership.mem Reuse.known i)) :
    accepted other i <-> other i := by rw [accepted, if_neg ha, if_neg hb]

private theorem additional (i : Nat) (hi : Membership.mem fresh i) :
    1000000 * |extra i - exactY| <= exactY <-> i = 57 \/ i = 455 := by
  simp only [fresh, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact iff_of_false (not_le.mpr (OddPower.fail 205 (by decide))) (by decide)
  next => exact iff_of_false (not_le.mpr (OddPower.fail 215 (by decide))) (by decide)
  next => exact iff_of_false (not_le.mpr (OddPower.fail 225 (by decide))) (by decide)
  next => exact iff_of_false (not_le.mpr (OddLogTime.fail3)) (by decide)
  next => exact iff_of_false (not_le.mpr (OddPower.fail 245 (by decide))) (by decide)
  next => exact iff_of_false (not_le.mpr (OddLogState.fail3)) (by decide)
  next => exact iff_of_false (not_le.mpr (PlainCounts.fail3)) (by decide)
  next => exact iff_of_false (not_le.mpr (OddPower.fail 265 (by decide))) (by decide)
  next => exact iff_of_false (not_le.mpr (OddPower.fail 275 (by decide))) (by decide)
  next => exact iff_of_false (not_le.mpr (OddPower.fail 285 (by decide))) (by decide)
  next => exact iff_of_false (not_le.mpr (OddPower.fail 295 (by decide))) (by decide)
  next => exact iff_of_false (not_le.mpr (OddLogTime.fail5)) (by decide)
  next => exact iff_of_false (not_le.mpr (OddLogState.fail5)) (by decide)
  next => exact iff_of_true PlainCounts.pass5 (by decide)

theorem classify (other : Nat -> Prop) (i : Nat) (hi : Membership.mem obligations i) :
    accepted other i <-> i = 57 \/ i = 455 := by
  unfold accepted
  by_cases f : Membership.mem fresh i
  next => rw [if_pos f]; exact additional i f
  have tab : obligations.all (fun j => decide
      (Membership.mem fresh j \/ (Membership.mem Reuse.known j /\ Ne j 455))) = true := by
    decide +kernel
  have bag : Membership.mem fresh i \/ (Membership.mem Reuse.known i /\ Ne i 455) :=
    of_decide_eq_true (List.all_eq_true.mp tab i hi)
  have old := bag.resolve_left f
  rw [if_neg f, if_pos old.1, Reuse.verdict other i old.1, or_iff_left old.2]

theorem frontiers (other : Nat -> Prop) (j : Nat) :
    (Front reduced (accepted other) j <-> j = 57 \/ j = 455) /\
    (Front literal (accepted other) j <-> j = 57 \/ j = 455) :=
  EveryCount.frontiers (classify other) j

theorem optima (other : Nat -> Prop) {p : Real} (hp : 0 < p) (j : Nat) :
    (Optimal reduced (accepted other) p j <-> (j = 57 /\ p <= 17) \/ (j = 455 /\ 17 <= p)) /\
    (Optimal literal (accepted other) p j <-> (j = 57 /\ p <= 176/9) \/ (j = 455 /\ 176/9 <= p)) :=
  EveryCount.optima (classify other) hp j

-- Price 18 separates the methods when every step count is available.
theorem opposite18 (other : Nat -> Prop) (j : Nat) :
    (Optimal reduced (accepted other) 18 j <-> j = 455) /\
    (Optimal literal (accepted other) 18 j <-> j = 57) := by
  have h := optima other (p:=18) (by norm_num) j
  norm_num at h
  exact h

theorem same32 (other : Nat -> Prop) (j : Nat) :
    (Optimal reduced (accepted other) 32 j <-> j = 455) /\
    (Optimal literal (accepted other) 32 j <-> j = 455) := by
  have h := optima other (p:=32) (by norm_num) j
  norm_num at h
  exact h

end
end AllCounts

#print axioms AllCounts.unrestricted
#print axioms AllCounts.classify
#print axioms AllCounts.frontiers
#print axioms AllCounts.optima
#print axioms AllCounts.opposite18
#print axioms AllCounts.same32
