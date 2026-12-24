import B109Menu
import Ordinary
import ChangedState
import LogCases
import TimePowers

namespace B109
open B109Menu TimePowers
noncomputable section

-- This lookup is used only on the finite obligation list.
private def sample : Nat -> Real
  | 20 => TimePowers.endpoint (-2/1)
  | 60 => TimePowers.endpoint (-1/1)
  | 100 => TimePowers.endpoint (-1/2)
  | 140 => LogCases.y140
  | 180 => TimePowers.endpoint (1/2)
  | 200 => ChangedState.endpoint (-2)
  | 204 => ChangedState.endpoint (-1)
  | 208 => ChangedState.endpoint (-1/2)
  | 212 => LogCases.y212
  | 216 => ChangedState.endpoint (1/2)
  | 220 => Ordinary.endpoint 1
  | 221 => Ordinary.endpoint 2
  | 222 => Ordinary.endpoint 4
  | 223 => Ordinary.endpoint 8
  | 224 => ChangedState.endpoint (3/2)
  | 228 => ChangedState.endpoint (2)
  | 232 => ChangedState.endpoint (3)
  | 236 => ChangedState.endpoint (4)
  | 260 => TimePowers.endpoint (3/2)
  | 300 => TimePowers.endpoint (2/1)
  | 340 => TimePowers.endpoint (3/1)
  | 380 => TimePowers.endpoint (4/1)
  | _ => 0

def accepted (other : Nat -> Prop) (j : Nat) : Prop :=
  if Membership.mem obligations j then 1000000 * |sample j - exactY| <= exactY
  else other j

theorem untouched (other : Nat -> Prop) (j : Nat) (h : Not (Membership.mem obligations j)) :
    accepted other j <-> other j := by rw [accepted, if_neg h]

theorem classify (other : Nat -> Prop) (j : Nat) (hj : Membership.mem obligations j) :
    accepted other j <-> j = 223 \/ j = 228 := by
  have lo := target.1
  have hi := target.2
  have states := ChangedState.classify exactY lo hi
  rw [accepted, if_pos hj]
  simp only [obligations, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact iff_of_false (not_le.mpr TimePowers.fail20) (by decide)
  next => exact iff_of_false (not_le.mpr TimePowers.fail60) (by decide)
  next => exact iff_of_false (not_le.mpr TimePowers.fail100) (by decide)
  next => exact iff_of_false (not_le.mpr (LogCases.fail140 exactY lo)) (by decide)
  next => exact iff_of_false (not_le.mpr TimePowers.fail180) (by decide)
  next => exact iff_of_false (not_le.mpr states.1) (by decide)
  next => exact iff_of_false (not_le.mpr states.2.1) (by decide)
  next => exact iff_of_false (not_le.mpr states.2.2.1) (by decide)
  next => exact iff_of_false (not_le.mpr (LogCases.fail212 exactY lo)) (by decide)
  next => exact iff_of_false (not_le.mpr states.2.2.2.1) (by decide)
  next => exact iff_of_false (not_le.mpr (Ordinary.fail1 lo hi)) (by decide)
  next => exact iff_of_false (not_le.mpr (Ordinary.fail2 lo hi)) (by decide)
  next => exact iff_of_false (not_le.mpr (Ordinary.fail4 lo hi)) (by decide)
  next => exact iff_of_true (Ordinary.pass8 lo hi) (by decide)
  next => exact iff_of_false (not_le.mpr states.2.2.2.2.1) (by decide)
  next => exact iff_of_true states.2.2.2.2.2.1 (by decide)
  next => exact iff_of_false (not_le.mpr states.2.2.2.2.2.2.1) (by decide)
  next => exact iff_of_false (not_le.mpr states.2.2.2.2.2.2.2) (by decide)
  next => exact iff_of_false (not_le.mpr TimePowers.fail260) (by decide)
  next => exact iff_of_false (not_le.mpr TimePowers.fail300) (by decide)
  next => exact iff_of_false (not_le.mpr TimePowers.fail340) (by decide)
  next => exact iff_of_false (not_le.mpr TimePowers.fail380) (by decide)

theorem winners (other : Nat -> Prop) :
    Winner (accepted other) 223 /\ Winner (accepted other) 228 :=
  B109Menu.winners (classify other)

end
end B109

#print axioms B109.untouched
#print axioms B109.classify
#print axioms B109.winners
