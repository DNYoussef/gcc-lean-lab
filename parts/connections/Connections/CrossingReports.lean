import Std

/-!
# Crossing reports and block averages

Equality of one report determines equality of another precisely when
its blocks refine the other's blocks. Crossing means neither direction
holds. The scaled matrix calculation is a separate comparison model.
It supplies no law identifying entropy with subspace distance.
-/

namespace Connections.CrossingReports

def Determines {X A B : Type} (f : X -> A) (g : X -> B) :=
  forall x y, f x = f y -> g x = g y

-- On two inputs a report is constant or separates the two inputs.
theorem two {A B : Type} (f : Bool -> A) (g : Bool -> B) :
    Determines f g \/ Determines g f := by
  by_cases h : f false = f true
  . apply Or.inr
    intro x y _
    cases x <;> cases y <;> first | rfl | exact h | exact h.symm
  . apply Or.inl
    intro x y eq
    cases x <;> cases y <;> first | rfl | exact False.elim (h eq) | exact False.elim (h eq.symm)

def single (i x : Fin 3) : Bool := i == x

theorem three :
    Not (Determines (single 0) (single 1)) /\
    Not (Determines (single 1) (single 0)) := by
  unfold Determines
  decide

-- Codes 0,1,2 split off one real site. 3 marks the dummy, 4 is identity.
def label (i : Fin 5) (x : Fin 4) : Nat :=
  if i.val == 4 then x.val else
  if x.val == 3 then 3 else
  if i.val == x.val then 1 else 0

def sites : List (Fin 4) := [0,1,2,3]

-- Six times the matrix entry of averaging over the block of x.
def entry (i : Fin 5) (x y : Fin 4) : Int :=
  if label i x == label i y then
    Int.ofNat (6 / (sites.filter (fun z => label i x == label i z)).length)
  else 0

def normSq (i j : Fin 5) : Int :=
  (sites.map fun x => (sites.map fun y => (entry i x y - entry j x y)^2).sum).sum

-- Compare the base, the joint report and the three crossing pairs.
theorem padded :
    normSq 3 4 = 72 /\ normSq 3 0 = 36 /\ normSq 0 4 = 36 /\
    normSq 0 1 = 54 /\ normSq 1 2 = 54 /\ normSq 0 2 = 54 := by
  decide

-- Include the remaining nested legs explicitly. The common dummy card
-- is separated in every report, including the base with code 3.
theorem padded_other_legs :
    normSq 3 1 = 36 /\ normSq 1 4 = 36 /\
    normSq 3 2 = 36 /\ normSq 2 4 = 36 := by
  decide

end Connections.CrossingReports
