import Carse.Evidence
import Carse.Cooperation

/- Binary local reconstructions with uniformly separated preferred actions.
   The outcome space and bounded action utilities are shared. The KL bounds,
   support inclusion, strict margins and operational safety are hypotheses. -/
set_option autoImplicit false
noncomputable section
namespace Carse.Translation
open Carse.Evidence Carse.Cooperation Carse.V2

variable {X W I R : Type} [Fintype X]

structure LocalReconstruction (X : Type) [Fintype X]
    (obs : I -> W -> R) (preferred : W -> Bool) where
  original : W -> Law X
  reconstruct : I -> R -> Law X
  utility : Bool -> Test X
  error : Real
  nonneg : 0 <= error
  support : forall i w, supported (original w) (reconstruct i (obs i w))
  budget : forall i w, kl (original w) (reconstruct i (obs i w)) <= 2*error^2
  margin : forall w, 2*error < mean (original w) (utility (preferred w)) -
    mean (original w) (utility (!(preferred w)))

open Classical in
def decision (q : Law X) (utility : Bool -> Test X) : Bool :=
  decide (mean q (utility false) < mean q (utility true))

theorem translatedImplementable (obs : I -> W -> R) (preferred : W -> Bool)
    (cert : LocalReconstruction X obs preferred) : Implementable obs preferred := by
  intro i
  refine Exists.intro (fun r => decision (cert.reconstruct i r) cert.utility) ?_
  intro w
  have better := same_action (cert.original w) (cert.reconstruct i (obs i w))
    (cert.support i w) cert.nonneg (cert.budget i w)
    (cert.utility (!(preferred w))) (cert.utility (preferred w)) (cert.margin w)
  cases chosen : preferred w with
  | false =>
    simp only [chosen, Bool.not_false] at better
    simp [decision, not_lt_of_ge better.le]
  | true =>
    simp only [chosen, Bool.not_true] at better
    simp [decision, better]

theorem translatedConstant (obs : I -> W -> R) (preferred : W -> Bool)
    (cert : LocalReconstruction X obs preferred) {x y : W} (link : Linked obs x y) :
    preferred x = preferred y :=
  constantOnLinks obs (translatedImplementable obs preferred cert) link

variable {O : Type}

theorem translatedJoint (m : System O Bool) (K : State -> Prop)
    (obs : I -> Site K -> R) (preferred : Site K -> Bool)
    (cert : LocalReconstruction X obs preferred)
    (safe : forall w, allowedStep m K w (preferred w)) :
    forall x, exists a, forall y, Linked obs x y -> allowedStep m K y a := by
  intro x
  refine Exists.intro (preferred x) ?_
  intro y link
  rw [translatedConstant obs preferred cert link]
  exact safe y

-- The same preferred policy that each observer can reconstruct drives
-- the path. Both people are observers. The viable region has a start.
theorem translatedPerpetual (m : System O Bool) (K : State -> Prop)
    (obs : Bool -> Site K -> R) (preferred : Site K -> Bool)
    (cert : LocalReconstruction X obs preferred)
    (_start : Site K) (initial : forall w : Site K, Carse.V2.Protected m w.val)
    (safe : forall w, allowedStep m K w (preferred w)) :
    Implementable obs preferred /\ ProtectedRun m K preferred :=
  And.intro (translatedImplementable obs preferred cert)
    (runOfSteps m K preferred initial safe)

end Carse.Translation
end
