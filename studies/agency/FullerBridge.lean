import Synergy
import Carse.Reading

/- Optional cross-library application. Viability consequences are added
   here as a decision rule, NOT a result about the original crystal. -/
set_option autoImplicit false
noncomputable section
namespace Sol.FullerBridge
open Carse Fuller.Synergy Synergetics.FCC Synergetics.FCC.History Synergetics.Vacancy
open Synergetics.Vacancy.Twist Synergetics.RationalTrig Discovery.Crystal

def need (w : Bool) := if w then deletedPair 7 anchor rightSite 29
                       else deletedPair 7 anchor leftSite 29

def archive (w : Bool) : Data :=
  if w then observe anchor rightSite else observe anchor leftSite

-- One decision, possibly much delayed irreversible consequence.
def future (n r guess truth : Nat) : Nat -> Nat -> Prop := by
  classical
  exact if fits guess truth r then Tick else Until n

theorem safe (n r guess truth : Nat) :
    Viable (future n r guess truth) 0 <-> fits guess truth r := by
  unfold future
  split
  . rename_i h
    exact iff_of_true (invariantPlay (step := Tick) (s := 0) (live := fun _ => True)
      (fun s _ => Exists.intro (s+1) (And.intro rfl trivial)) trivial) h
  . rename_i h
    exact iff_of_false (anyPrefixCanMislead n).2.2 h

-- At a fixed tolerance and arbitrary delay, exactly which archived
-- forecasts can avoid an irreversible stop in BOTH possible worlds?
theorem viabilityThreshold (n r : Nat) :
    (exists f : Data -> Nat, forall w, Viable (future n r (f (archive w)) (need w)) 0)
      <-> 35925282264300 <= r := by
  rw [<- sharp_error]
  apply exists_congr
  intro f
  constructor
  . intro h
    exact And.intro ((safe _ _ _ _).mp (h false)) ((safe _ _ _ _).mp (h true))
  . intro h w
    apply (safe _ _ _ _).mpr
    cases w
    . exact h.1
    . exact h.2

-- Even an arbitrary simulation on the archive cannot cross this threshold.
theorem tooLate {S : Type} (sim : Data -> S) (answer : S -> Nat)
    (n r : Nat) (tight : r < 35925282264300) :
    Not (forall w, Viable (future n r (answer (sim (archive w))) (need w)) 0) := by
  intro h
  exact (not_le_of_gt tight) ((viabilityThreshold n r).mp
    (Exists.intro (fun d => answer (sim d)) h))

-- An independent pre-decision bit distinguishing these two sites suffices.
theorem timely (n : Nat) :
    exists read : Bool -> Nat, forall w, Viable (future n 0 (read w) (need w)) 0 := by
  exact Exists.intro need (fun w => (safe _ _ _ _).mpr (by simp [fits]))

end Sol.FullerBridge
