import RigidityInterval
import IntervalMessages

/- The sender sees the placement. The receiver has the five readings
   and a noiseless symbol. All placements fit the same public readings.
   Error refers to one squared distance, in its original units. -/
namespace RigidityTransfer
open Synergetics.Rigidity
open CrossMath.Rigidity (lengthSq)

theorem three_dimensional_messages (t e : Real) (m : Nat) (ht : 0 <= t) (hm : 0 < m) :
    (exists guess : Fin m -> Real, exists send : Pose 4 3 -> Fin m, forall q,
      squareLength q midpointBars = readings t ->
        |guess (send q) - lengthSq q 1 3| <= e) <-> 2*t <= m*e := by
  rw [<- IntervalMessages.optimal (2+t^2) (2*t) e m (by linarith) hm]
  constructor
  . intro h
    refine h.elim fun guess g => g.elim fun send ok => Exists.intro guess ?_
    intro x low high
    have hq := (interval_iff ht x).mpr (And.intro low high)
    refine hq.elim fun q valid => Exists.intro (send q) ?_
    rw [<- valid.2]
    exact ok q valid.1
  intro h
  refine h.elim fun guess ok => Exists.intro guess ?_
  have works (q : Pose 4 3) : exists j, squareLength q midpointBars = readings t ->
      |guess j - lengthSq q 1 3| <= e := by
    by_cases obs : squareLength q midpointBars = readings t
    . have bounds := (interval_iff ht (lengthSq q 1 3)).mp (Exists.intro q (And.intro obs rfl))
      exact (ok _ bounds.1 bounds.2).elim fun j hit => Exists.intro j (fun _ => hit)
    exact Exists.intro (Fin.mk 0 hm) (fun eq => False.elim (obs eq))
  exact Exists.intro (fun q => Classical.choose (works q)) (fun q => Classical.choose_spec (works q))

/- If the sender also sees only the public readings, no alphabet helps. -/
theorem public_only (t : Real) (m : Nat) (send : (Fin 5 -> Real) -> Fin m)
    (recover : (Fin 5 -> Real) -> Fin m -> Real) :
    exists q : Pose 4 2, squareLength q midpointBars = readings t /\
      2*t <= |recover (readings t) (send (readings t)) - lengthSq q 1 3| := by
  refine (worst_case (fun v => recover v (send v)) t).elim fun q bad =>
    Exists.intro q (And.intro bad.1 ?_)
  rw [<- bad.1]
  exact bad.2

end RigidityTransfer

#print axioms RigidityTransfer.three_dimensional_messages
#print axioms RigidityTransfer.public_only
