import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/- A Fuller Explanation, chapter 14, Figure 14-17 in the print edition.
   A disk folds in half, then its semicircle bends at the midpoint.
   It supplies two different quarter arcs, with two material layers
   on each. Count locations, ignoring layer thickness. -/
set_option autoImplicit false

namespace Fuller.Fold

abbrev Axis := Fin 3
abbrev Vertex := Prod Axis Bool
-- Index 0, 1 or 2 identifies the axis pair AB, AC or BC.
abbrev Edge := Prod Axis (Prod Bool Bool)

-- A bound even when the two locations are chosen without geometry.
theorem minimum {n : Nat} (lay : Prod (Fin n) Bool -> Edge)
    (covers : Function.Surjective lay) : 6 <= n := by
  have h := Fintype.card_le_of_surjective lay covers
  simp [Edge,Axis] at h
  omega

-- In a pair of axes let equal decide whether the low end chooses a
-- like sign. The high end makes the opposite choice. Each junction
-- placed at a signed vertex serves one edge to each other axis.
def sign (like x : Bool) := if like then x else !x

def mount (ab ac bc : Bool) (part : Prod Vertex Bool) : Edge :=
  let x := part.1.2
  let second := part.2
  match part.1.1 with
  | 0 => if second then (1,x,sign ac x) else (0,x,sign ab x)
  | 1 => if second then (2,x,sign bc x) else (0,sign (!ab) x,x)
  | 2 => if second then (2,sign (!bc) x,x) else (1,sign (!ac) x,x)

theorem placed (ab ac bc : Bool) :
    Function.Bijective (mount ab ac bc) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  revert ab ac bc
  decide +kernel

-- If there is one bend per signed vertex, each of the two signs on
-- either axis chooses exactly one endpoint on the other axis. Every
-- edge occurs once exactly when these choices oppose each other.
def once (low high : Bool -> Bool) :=
  forall x y : Bool, low x = y <-> Ne (high y) x

theorem onlyChoices (low high : Bool -> Bool) :
    once low high <->
      exists b : Bool, low = sign b /\ high = sign (!b) := by
  simp only [once, funext_iff]
  cases h0 : low false <;> cases h1 : low true <;>
    cases h2 : high false <;> cases h3 : high true <;>
    simp [Bool.forall_bool, h0, h1, h2, h3, sign]

end Fuller.Fold
