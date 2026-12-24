import Capstone
import EveryCount

namespace Reuse

-- Prior rows of Every count/Required.csv, sorted by 100*(N-1)+10*t+s.
def known : List Nat :=
  [3,5,13,15,23,25,30,31,32,33,34,35,36,37,38,39,43,45,
   50,51,52,53,54,55,56,57,58,59,63,65,73,75,83,85,93,95,
   105,115,125,135,145,153,155,165,175,185,195,
   305,315,325,335,345,353,355,365,375,385,395]

-- The fallback branch of oldIndex means four panels only on this list.
-- Check the actual time, state and panel count before using either proof.
private abbrev Route (i j : Nat) :=
  EveryCount.Old i /\
  ((Membership.mem B109Menu.obligations j /\ ((j = 223 \/ j = 228) <-> i = 57)) \/
   (Membership.mem Exhaustion.extra j /\ Not (i = 57)))

theorem verdict (other : Nat -> Prop) (i : Nat) (hi : Membership.mem known i) :
    Both.passes Capstone.result other (EveryCount.oldIndex i) <-> i = 57 := by
  have check : known.all (fun k => decide (Route k (EveryCount.oldIndex k))) = true := by
    decide +kernel
  have h : Route i (EveryCount.oldIndex i) :=
    of_decide_eq_true (List.all_eq_true.mp check i hi)
  rcases h.2 with old | extra
  next =>
    exact (B109.classify (Both.remaining Capstone.result other)
      (EveryCount.oldIndex i) old.1).trans old.2
  next =>
    refine iff_of_false ?_ extra.2
    intro ok
    exact (not_le.mpr (Capstone.misses (EveryCount.oldIndex i) extra.1))
      ((Both.extraTest Capstone.result other (EveryCount.oldIndex i) extra.1).mp ok)

end Reuse

#print axioms Reuse.verdict
