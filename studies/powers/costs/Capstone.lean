import PhysicalBoth
import LogStateTime
import LogTimeState
import RepeatedLogState
import RepeatedLogTime
import PowerRows

namespace Capstone
open B109Menu
noncomputable section

private def logState : List Nat := [12,52,92,132,172,252,292,332,372]
private def logTime : List Nat := [120,124,128,136,144,148,152,156]
private def repeatState : List Nat := [213,214,215]
private def repeatTime : List Nat := [141,142,143]
private def powers : List Nat := [21,22,61,62,101,102,181,182,261,262,301,302,341,342,381,382]

private theorem covered (i : Nat) (hi : Membership.mem Exhaustion.extra i) :
    Membership.mem logState i \/ Membership.mem logTime i \/
    Membership.mem repeatState i \/ Membership.mem repeatTime i \/ Membership.mem powers i := by
  have allRows : Exhaustion.extra.all (fun j => decide
      (Membership.mem logState j \/ Membership.mem logTime j \/
       Membership.mem repeatState j \/ Membership.mem repeatTime j \/ Membership.mem powers j)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp allRows i hi)

-- Both.passes evaluates this function only on Exhaustion.extra.
def result (i : Nat) : Real :=
  if Membership.mem logState i then LogStateTime.result i
  else if Membership.mem logTime i then LogTimeState.result i
  else if Membership.mem repeatState i then RepeatedLogState.result i
  else if Membership.mem repeatTime i then RepeatedLogTime.result i
  else PowerRows.result i

theorem misses : Both.Misses result := by
  intro i hi
  have h := covered i hi
  unfold result
  by_cases a : Membership.mem logState i
  next => rw [if_pos a]; exact LogStateTime.fail i a
  rw [if_neg a]
  by_cases b : Membership.mem logTime i
  next => rw [if_pos b]; exact LogTimeState.fail i b
  rw [if_neg b]
  by_cases c : Membership.mem repeatState i
  next => rw [if_pos c]; exact RepeatedLogState.fail i c
  rw [if_neg c]
  by_cases d : Membership.mem repeatTime i
  next => rw [if_pos d]; exact RepeatedLogTime.fail i d
  rw [if_neg d]
  exact PowerRows.fail i ((((h.resolve_left a).resolve_left b).resolve_left c).resolve_left d)

theorem frontiers {y : Real -> Real} (sol : Both.Solution y)
    (other : Nat -> Prop) (j : Nat) :
    (Exhaustion.Front reduced (Both.passes result other) j <-> j = 223 \/ j = 228) /\
    (Exhaustion.Front literal (Both.passes result other) j <-> j = 223 \/ j = 228) :=
  Both.physicalFrontiers sol result other ((Both.physicalMisses sol result).mp misses) j

end
end Capstone

#print axioms Capstone.misses
#print axioms Capstone.frontiers
