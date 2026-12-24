import Price
import Capstone

namespace Decision
open B109Menu

-- The remaining 339 acceptance decisions cannot change either minimum.
theorem optima (other : Nat -> Prop) {p : Real} (hp : 0 < p) (j : Nat) :
    (Price.Optimal reduced (Both.passes Capstone.result other) p j <->
      (j = 223 /\ 61/2 <= p) \/ (j = 228 /\ p <= 61/2)) /\
    (Price.Optimal literal (Both.passes Capstone.result other) p j <->
      (j = 223 /\ 308/9 <= p) \/ (j = 228 /\ p <= 308/9)) := by
  have fronts := Capstone.frontiers Both.existsSolution other
  exact And.intro
    (Price.reducedOpt hp (fun i => (fronts i).1) j)
    (Price.literalOpt hp (fun i => (fronts i).2) j)

-- At this price the unique minimizing index depends on the accounting.
theorem opposite32 (other : Nat -> Prop) (j : Nat) :
    (Price.Optimal reduced (Both.passes Capstone.result other) 32 j <-> j = 223) /\
    (Price.Optimal literal (Both.passes Capstone.result other) 32 j <-> j = 228) := by
  have h := optima other (p := 32) (by norm_num) j
  norm_num at h
  exact h

end Decision

#print axioms Decision.optima
#print axioms Decision.opposite32
