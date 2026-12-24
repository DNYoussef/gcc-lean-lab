import Std

/- Two proposed readings of Fuller, Synergetics, sections 224.40 and
   937.21. These are abstract counts. They assume no model of the
   material, and give no guarantee that a sheet folds without collisions. -/
set_option autoImplicit false
namespace Fuller.Notes

-- Each triangle contributes one half-turn to the sum of its face angles.
-- A tetrahedron has (4,4), an octahedron (6,8). The model retains only
-- a minimum size and a deficit of four half-turns. Its states count
-- corners and faces. They do not certify existence of an embedding.
def Closed (v f : Nat) := 4 <= v /\ 2 * v = f + 4

theorem basicPieces : Closed 4 4 /\ Closed 6 8 := by unfold Closed; decide

-- At a point join, one old vertex must not be counted twice. The
-- increment, with only new vertices charged, loses just two half-turns.
theorem pointIncrement {v f : Nat} (h : Closed v f) :
    2 * (v - 1) = f + 2 := by unfold Closed at h; omega

-- Add one closed unit at a time. No extra contacts. Keep both faces
-- incident to an edge on each unit. For a face join drop both touching
-- triangular faces. Third index counts point joins.
inductive Joined : Nat -> Nat -> Nat -> Prop
  | single {v f : Nat} : Closed v f -> Joined v f 0
  | point {v f p w g : Nat} : Joined v f p -> Closed w g ->
      Joined (v+w-1) (f+g) (p+1)
  | edge {v f p w g : Nat} : Joined v f p -> Closed w g ->
      Joined (v+w-2) (f+g) p
  | face {v f p w g : Nat} : Joined v f p -> Closed w g -> 1 <= f -> 1 <= g ->
      Joined (v+w-3) (f+g-2) p

theorem treeDefect {v f p : Nat} (h : Joined v f p) :
    2*v = f + 4 + 2*p := by
  induction h with
  | single h => unfold Closed at h; omega
  | point _ h ih => unfold Closed at h; omega
  | edge _ h ih => unfold Closed at h; omega
  | face _ h _ _ ih => unfold Closed at h; omega

theorem treeNeverHalf {v f p : Nat} (h : Joined v f p) :
    Ne (2*v) (f+2) := by
  have := treeDefect h
  omega

-- Instead allow cycles of point contacts, with no triple contacts
-- and no lost faces. v counts all corners before identification, c
-- counts paired corners. A full turn requires exactly 2*n-1 pairings.
theorem contactsIff {n v f c : Nat} (closed : 2*v = f+4*n) (available : c <= v) :
    2*(v-c) = f+2 <-> c+1 = 2*n := by omega

-- At most one identification per pair of pieces. There are n*(n-1)/2
-- such pairs.
theorem atLeastFive {n c : Nat} (target : c+1 = 2*n)
    (simple : 2*c <= n*(n-1)) : 5 <= n := by
  have small : n < 5 -> n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 := by omega
  apply Classical.byContradiction
  intro low
  rcases small (by omega) with h | h | h | h | h <;> subst n <;> omega

-- With at most one contact per piece the full-turn target is unreachable.
theorem oneContactPerPieceFails {n c : Nat} (single : 2*c <= n) :
    Ne (c+1) (2*n) := by omega

-- A minimum incidence example. Join all pairs among five tetrahedra
-- except pair (0,1). Each incident pair consumes a distinct corner on
-- that tetrahedron. Each label below is a pair of piece indices.
def pairs : List (Prod Nat Nat) :=
  [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def degree (i : Nat) := (pairs.filter (fun p => p.1 == i || p.2 == i)).length

theorem fiveTetrahedra :
    pairs.Nodup /\
    pairs.all (fun p => decide (p.1 < p.2 /\ p.2 < 5)) = true /\
    (List.range 5).map degree = [3,3,4,4,4] /\
    2 * (5*4 - pairs.length) = 5*4 + 2 := by decide

-- An octahedron vertex is an axis and a sign. An edge joins vertices on
-- different axes. A bent quadrangle through both poles of axis a picks
-- a signed vertex on each other axis. The sign at the pole is unused.
abbrev Axis := Fin 3
structure Sheet where
  pole : Axis
  sign : Axis -> Bool

def uses (s : Sheet) (a b : Axis) (x y : Bool) :=
  (s.pole = a /\ s.sign b = y) \/ (s.pole = b /\ s.sign a = x)

-- Distinct pole axes force a shared sector. Equal pole axes leave
-- every edge of the opposite equator uncovered.
theorem noSingleCover {I : Type} [Nonempty I] (s : I -> Sheet)
    (once : forall a b, Ne a b -> forall x y i j,
      uses (s i) a b x y -> uses (s j) a b x y -> i = j) :
    Not (forall a b, Ne a b -> forall x y, exists i, uses (s i) a b x y) := by
  intro all
  let i := Classical.choice (inferInstance : Nonempty I)
  have same (j : I) : (s j).pole = (s i).pole := by
    apply Classical.byContradiction
    intro h
    have eq := once _ _ h ((s i).sign (s j).pole) ((s j).sign (s i).pole) j i
      (Or.inl (And.intro rfl rfl)) (Or.inr (And.intro rfl rfl))
    exact h (congrArg (fun k => (s k).pole) eq)
  have other : forall p : Axis, exists a b : Axis, Ne a b /\ Ne p a /\ Ne p b := by decide
  apply Exists.elim (other (s i).pole)
  intro a ha
  apply Exists.elim ha
  intro b hb
  apply Exists.elim (all a b hb.1 false false)
  intro j hj
  cases hj with
  | inl h => exact hb.2.1 ((same j).symm.trans h.1)
  | inr h => exact hb.2.2 ((same j).symm.trans h.1)

-- Six sheets, one for each axis and common choice of sign on the
-- remaining two axes. Name exactly the two different sheets per edge.
def bent (d : Prod Axis Bool) : Sheet := { pole := d.1, sign := fun _ => d.2 }

theorem doubleCover (a b : Axis) (h : Ne a b) (x y : Bool) :
    Ne (a,y) (b,x) /\ forall d, uses (bent d) a b x y <-> d = (a,y) \/ d = (b,x) := by
  constructor
  . exact fun e => h (congrArg Prod.fst e)
  . intro d
    cases d
    simp [uses, bent]

-- Negative control. The three uncreased equators give a single cover.
theorem flatCover :
    forall a b : Axis, Ne a b -> exists d : Axis,
      Ne d a /\ Ne d b /\ forall e : Axis, Ne e a -> Ne e b -> e = d := by decide

end Fuller.Notes
