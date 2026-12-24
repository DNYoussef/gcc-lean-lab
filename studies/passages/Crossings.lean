import Synergetics.CoxeterCircles

/- What counts as a new axis? Synergetics 2, sections 987.133-137 and
   1132.12. Use the 25 actual normals in the lab. Each circle is the
   equator perpendicular to its normal. An axis identifies antipodes. -/
set_option autoImplicit false

namespace Fuller.Crossings
open Synergetics Synergetics.Coxeter Synergetics.Lattice

-- The four squared norms distinguish the four signed permutation
-- families of normals in this particular list. They are 110, 100,
-- 211 and 111, in the order of the encounter table on scan page 489.
def family (s : Int) := grid.filter fun v => normalDot v v == s
def hits (s : Int) := (family s).map incident
def onAxis (p : Site) (s : Int) :=
  ((family s).filter fun v => normalDot p v == 0).length

theorem encounterRows :
    hits 2 = List.replicate 6 2 /\ hits 1 = List.replicate 3 4 /\
    hits 6 = List.replicate 12 2 /\ hits 3 = List.replicate 4 6 := by
  decide +kernel

theorem atContacts :
    FCC.moves.all (fun x => [2,1,6,3].map (onAxis (FCC.site x)) == [1,1,2,2]) = true := by
  decide +kernel

-- The unweighted family sum and the actual incidence count are
-- different statistics. Neither specifies traffic or capacity.
theorem stationTotals :
    (hits 2).head! + (hits 1).head! + (hits 6).head! + (hits 3).head! = 14 /\
    (grid.map incident).sum = 72 := by
  decide +kernel

abbrev Triple := Prod Int (Prod Int Int)

-- Choose the sign with first nonzero entry positive and remove the gcd.
-- On this enumeration no cross product vanishes.
def primitive (x y z : Int) : Triple :=
  let first := if x != 0 then x else if y != 0 then y else z
  let g := Int.ofNat (Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs))
  let d := if first < 0 then -g else g
  (x/d, y/d, z/d)

def meet (u v : Site) : Triple :=
  primitive (u 1*v 2-u 2*v 1) (u 2*v 0-u 0*v 2) (u 0*v 1-u 1*v 0)

def pairs : List Site -> List Triple
  | [] => []
  | v :: vs => vs.map (meet v) ++ pairs vs

def initial := grid.map fun v => primitive (v 0) (v 1) (v 2)
def crossings := (pairs grid).eraseDups
def additional := crossings.filter fun p => !initial.contains p

-- The lines of the four new types have absolute coordinate multisets
-- 210, 321, 311 and 531. We count triples up to sign before sorting.
def shape (p : Triple) :=
  let a := p.1.natAbs
  let b := p.2.1.natAbs
  let c := p.2.2.natAbs
  [max (max a b) c, max (min a b) (min (max a b) c), min (min a b) c]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem allPairs :
    (pairs grid).length = 300 /\ crossings.contains (0,0,0) = false /\
    initial.eraseDups.length = 25 /\ initial.all (fun p => crossings.contains p) = true /\
    crossings.length = 97 /\ additional.length = 72 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem fourSets :
    [[2,1,0],[3,2,1],[3,1,1],[5,3,1]].map
      (fun s => (additional.filter fun p => shape p == s).length) = [12,24,12,24] := by
  decide +kernel

-- Read off G, C, E and F from their incidences, in that order.
theorem labels :
    ([![2,1,0], ![3,2,1], ![3,1,1], ![5,3,1]] : List Site).map
      (fun p => [2,1,6,3].map (onAxis p)) =
    [[0,1,2,0], [0,0,1,1], [1,0,2,0], [0,0,2,0]] := by
  decide +kernel

end Fuller.Crossings
