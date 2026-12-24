import Both
import Physical

namespace Both
open B109Menu TimePowers
noncomputable section

def Solution (y : Real -> Real) : Prop :=
  y 1 = 1 /\ ContinuousOn y (Set.Icc 1 (3/2)) /\
  (forall x : Real, 1 <= x -> x <= 3/2 -> 0 < y x) /\
  (forall x : Real, 1 < x -> x < 3/2 ->
    HasDerivAt y (y x ^ ((-3:Real)/5) / 8) x)

theorem existsSolution : Solution B109Physical.curve := B109Physical.witness

variable {y : Real -> Real}

theorem reference (sol : Solution y) : y (3/2) = exactY :=
  B109Physical.endpoint y sol.1 sol.2.1 sol.2.2.1 sol.2.2.2

theorem physicalTests (sol : Solution y) (v : Real) :
    (1000000 * |v - exactY| <= exactY <-> 1000000 * |v - y (3/2)| <= y (3/2)) /\
    (exactY < 1000000 * |v - exactY| <-> y (3/2) < 1000000 * |v - y (3/2)|) := by
  rw [reference sol]
  exact And.intro Iff.rfl Iff.rfl

theorem physicalMisses (sol : Solution y) (result : Nat -> Real) :
    Misses result <-> forall i : Nat, Membership.mem Exhaustion.extra i ->
      y (3/2) < 1000000 * |result i - y (3/2)| := by
  simp [Misses, reference sol]

theorem physicalFrontiers (sol : Solution y) (result : Nat -> Real) (other : Nat -> Prop)
    (miss : forall i : Nat, Membership.mem Exhaustion.extra i ->
       y (3/2) < 1000000 * |result i - y (3/2)|) (j : Nat) :
    (Exhaustion.Front reduced (passes result other) j <-> j = 223 \/ j = 228) /\
    (Exhaustion.Front literal (passes result other) j <-> j = 223 \/ j = 228) :=
  frontiers result other ((physicalMisses sol result).mpr miss) j

end
end Both

#print axioms Both.existsSolution
#print axioms Both.reference
#print axioms Both.physicalTests
#print axioms Both.physicalMisses
#print axioms Both.physicalFrontiers
