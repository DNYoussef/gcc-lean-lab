import B109
import Exhaustion

namespace Both
open B109Menu TimePowers
noncomputable section

def remaining (result : Nat -> Real) (other : Nat -> Prop) (j : Nat) : Prop :=
  if Membership.mem Exhaustion.extra j then
    1000000 * |result j - exactY| <= exactY
  else other j

def passes (result : Nat -> Real) (other : Nat -> Prop) (i : Nat) : Prop :=
  B109.accepted (remaining result other) i

def Misses (result : Nat -> Real) : Prop :=
  forall i : Nat, Membership.mem Exhaustion.extra i ->
    exactY < 1000000 * |result i - exactY|

variable (result : Nat -> Real) (other : Nat -> Prop)

theorem untouched (i : Nat) (old : Not (Membership.mem obligations i))
    (fresh : Not (Membership.mem Exhaustion.extra i)) :
    passes result other i <-> other i := by
  rw [passes, B109.untouched _ _ old, remaining, if_neg fresh]

theorem extraTest (i : Nat) (hi : Membership.mem Exhaustion.extra i) :
    passes result other i <-> 1000000 * |result i - exactY| <= exactY := by
  have range : i < 400 := by
    have check : Exhaustion.extra.all (fun k => decide (k < 400)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp check i hi)
  have old := (Exhaustion.lists i range).2.2.2 hi
  rw [passes, B109.untouched _ _ old, remaining, if_pos hi]

theorem winners : Winner (passes result other) 223 /\ Winner (passes result other) 228 :=
  B109.winners (remaining result other)

theorem reducedFront (j : Nat) :
    Exhaustion.Front reduced (passes result other) j <-> j = 223 \/ j = 228 :=
  Exhaustion.reducedFront (B109.classify (remaining result other)) j

theorem literalFront (misses : Misses result) (j : Nat) :
    Exhaustion.Front literal (passes result other) j <-> j = 223 \/ j = 228 := by
  refine Exhaustion.literalFront (B109.classify (remaining result other)) ?_ j
  intro i hi ok
  exact (not_le.mpr (misses i hi)) ((extraTest result other i hi).mp ok)

theorem frontiers (misses : Misses result) (j : Nat) :
    (Exhaustion.Front reduced (passes result other) j <-> j = 223 \/ j = 228) /\
    (Exhaustion.Front literal (passes result other) j <-> j = 223 \/ j = 228) :=
  And.intro (reducedFront result other j) (literalFront result other misses j)

end
end Both

#print axioms Both.untouched
#print axioms Both.extraTest
#print axioms Both.winners
#print axioms Both.reducedFront
#print axioms Both.literalFront
#print axioms Both.frontiers
