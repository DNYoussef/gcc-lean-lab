import Carse.Channel
import Mathlib.Data.Real.Archimedean

set_option autoImplicit false
namespace Frontier.Survival
open Carse.Channel

variable {W R A : Type}

-- The observation channel is a relation. Every report compatible with
-- a world must be handled. A response can protect several worlds.
def Safe (see : W -> R -> Prop) (ok : W -> A -> Prop) :=
  exists f : R -> A, forall w r, see w r -> ok w (f r)

theorem common (see : W -> R -> Prop) (ok : W -> A -> Prop) :
    Safe see ok <-> forall r, exists a, forall w, see w r -> ok w a := by
  constructor
  . rintro h r
    cases h; rename_i f good
    exact Exists.intro (f r) (fun w => good w r)
  . intro h
    exact Exists.intro (fun r => Classical.choose (h r))
      (fun w r => Classical.choose_spec (h r) w)

-- Randomizing over actions can guarantee safety for every allowed draw
-- exactly when a deterministic response can. This is support safety.
theorem lotteries (see : W -> R -> Prop) (ok : W -> A -> Prop) :
    Safe see ok <-> exists support : R -> A -> Prop,
      (forall r, exists a, support r a) /\
      forall w r a, see w r -> support r a -> ok w a := by
  constructor
  . intro h
    cases h; rename_i f hf
    refine Exists.intro (fun r a => f r = a)
      (And.intro (fun r => Exists.intro (f r) rfl) ?_)
    intro w r a hw ha
    rw [<- ha]
    exact hf w r hw
  . rw [common]
    intro h r
    cases h; rename_i s hs
    cases hs.1 r; rename_i a ha
    exact Exists.intro a (fun w hw => hs.2 w r a hw ha)

theorem pairwiseFails :
    (forall i j : Fin 3, exists a : Fin 3, Ne a i /\ Ne a j) /\
    Not (Safe (fun (_ : Fin 3) (_ : Unit) => True) (fun i a => Ne a i)) := by
  constructor
  . decide
  . intro h
    cases h; rename_i f hf
    exact hf (f ()) () trivial rfl

-- For intervals, pair tests DO suffice, even with infinitely many worlds.
theorem intervals (see : W -> R -> Prop) (lo hi : W -> Real) :
    Safe see (fun w a => lo w <= a /\ a <= hi w) <->
    forall u v r, see u r -> see v r -> lo u <= hi v := by
  constructor
  . intro h u v r hu hv
    cases h; rename_i f hf
    exact (hf u r hu).1.trans (hf v r hv).2
  . rw [common]
    intro h r
    let lows : Set Real := fun x => exists w, see w r /\ x = lo w
    have mem (w) (hw : see w r) : Membership.mem lows (lo w) :=
      Exists.intro w (And.intro hw rfl)
    have bound (w) (hw : see w r) (x) (hx : Membership.mem lows x) : x <= hi w := by
      cases hx; rename_i v hv
      rw [hv.2]
      exact h v w r hv.1 hw
    refine Exists.intro (sSup lows) ?_
    intro w hw
    exact And.intro (le_csSup (Exists.intro (hi w) (fun {_} => bound w hw _)) (mem w hw))
      (csSup_le (Exists.intro (lo w) (mem w hw)) (fun _ => bound w hw _))

-- Generalizes exact recovery to overlapping intervals of safe actions.
-- Count only observations that separate states with incompatible demands.
theorem noisy {I : Type} [DecidableEq I] (s : Finset I)
    (x : W -> I -> Real) (err : I -> Real) (e t : Nat)
    (he : forall i, 0 <= err i) (lo hi : W -> Real) :
    Safe (report s x err e t) (fun w a => lo w <= a /\ a <= hi w) <->
    forall u v, hi v < lo u ->
      e + 2*t < (separated s (x u) (x v) err).card := by
  rw [intervals]
  constructor
  . intro good u v clash
    apply lt_of_not_ge
    intro few
    cases (collision s x err e t he u v).mpr few; rename_i r pair
    exact (not_le_of_gt clash) (good u v r pair.1 pair.2)
  . intro sep u v r hu hv
    apply le_of_not_gt
    intro clash
    exact (not_le_of_gt (sep u v clash))
      ((collision s x err e t he u v).mp (Exists.intro r (And.intro hu hv)))

-- The concrete channel cannot omit the hard world. Every world has
-- at least its uncorrupted report, including when the sensor set is empty.
theorem totalReport {I : Type} (s : Finset I) (x : W -> I -> Real)
    (err : I -> Real) (e t : Nat) (he : forall i, 0 <= err i) (w : W) :
    exists r, report s x err e t w r := by
  refine Exists.intro (({} : Finset I), x w) (And.intro (by simp)
    (Exists.intro {} (And.intro (by simp) ?_)))
  intro i _ _ _
  simpa using he i

end Frontier.Survival
