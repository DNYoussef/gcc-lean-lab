import Synergetics.TwistExact
import Discovery.Crystal

/-! A precise sense of synergy. What can a predictor recover from
individual responses and a finite prefix of collective responses? -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Synergy
open Synergetics.FCC Synergetics.FCC.History Synergetics.Vacancy
open Synergetics.Vacancy.Twist Synergetics.RationalTrig
open Discovery.Crystal

/-- A predictor even gets the complete two single-deletion records,
the two orbit keys, two metric readings, and 29 joint observations. -/
structure Data where
  firstKey : Key
  secondKey : Key
  firstRecord : Nat -> Real
  secondRecord : Nat -> Real
  distanceSquared : Rat
  angleSpread : Rat
  joint : Fin 29 -> Nat

def observe (p q : Point) : Data where
  firstKey := key p
  secondKey := key q
  firstRecord := signal 7 p
  secondRecord := signal 7 q
  distanceSquared := quadrance (vec p) (vec q)
  angleSpread := spread (vec p) (vec q)
  joint i := deletedPair 7 p q i.val

theorem same_record {p q : Point} (hp : Inside 7 p) (hq : Inside 7 q)
    (h : key p = key q) : signal 7 p = signal 7 q := by
  funext i
  have e := (deletion_iff_walks (by decide : 0 < 7) hp hq i).mpr
    (fun j _ => orbit_invariant 7 j h)
  unfold signal
  rw [e i (le_refl i)]

abbrev anchor := Twist.start 7 2
abbrev leftSite := target 7 2
abbrev rightSite := other 7 2

theorem indistinguishable : observe anchor leftSite = observe anchor rightSite := by
  have valid := Twist.sites (show Valid 7 2 3 by unfold Valid; decide)
  have eq := same_record valid.2.1 valid.2.2.1 (same_key 7 2)
  have hj : (fun i : Fin 29 => deletedPair 7 anchor leftSite i.val) =
      (fun i : Fin 29 => deletedPair 7 anchor rightSite i.val) := by
    funext i
    exact seven.1 i.val (by omega)
  unfold observe
  rw [hj]
  unfold anchor leftSite rightSite
  rw [eq, same_key 7 2, (same_metric 7 2).1, (same_metric 7 2).2]

def fits (prediction truth radius : Nat) : Prop :=
  prediction <= truth + radius /\ truth <= prediction + radius

private theorem midpoint {a b : Nat} {x y : Data} (he : x = y)
    (gap : a + 71850564528600 = b) (r : Nat) :
    (Exists fun predict : Data -> Nat => fits (predict x) a r /\
      fits (predict y) b r) <-> 35925282264300 <= r := by
  subst y
  unfold fits
  constructor
  . intro h
    cases h
    rename_i p hp
    omega
  . intro h
    refine Exists.intro (fun _ => a + 35925282264300) ?_
    dsimp only
    omega

/-- Minimax absolute error for predicting round 29 over these two
possibilities. The upper bound is for this pair of worlds only. -/
theorem sharp_error (radius : Nat) :
    (Exists fun predict : Data -> Nat =>
      fits (predict (observe anchor leftSite)) (deletedPair 7 anchor leftSite 29) radius /\
      fits (predict (observe anchor rightSite)) (deletedPair 7 anchor rightSite 29) radius)
    <-> 35925282264300 <= radius := by
  apply midpoint indistinguishable
  have hp : anchor = (14,2,1) := by decide
  have hq : leftSite = (-12,-1,2) := by decide
  have hr : rightSite = (-12,1,-2) := by decide
  rw [hp,hq,hr]
  exact seven.2.1

end Fuller.Synergy

#print axioms Fuller.Synergy.same_record
#print axioms Fuller.Synergy.indistinguishable
#print axioms Fuller.Synergy.sharp_error
