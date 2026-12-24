import Synergetics.PairAxis
import Synergetics.PairEncoding

/- A complete scalar reading for one finite orbit of vacancy pairs.
   Coordinates are measured from a fixed origin. No translation is allowed. -/
namespace VacancyReading
set_option autoImplicit false
abbrev V := Prod Int (Prod Int Int)
abbrev Pair := Prod V V

def both (f : V -> V) (p : Pair) : Pair := (f p.1, f p.2)

def images (p : Pair) : List Pair :=
  [1, -1].flatMap fun a =>
  [1, -1].flatMap fun b =>
  [1, -1].flatMap fun c =>
    let q := both (fun (x,y,z) => (a*x,b*y,c*z)) p
    [q, both (fun (x,y,z) => (x,z,y)) q, both (fun (x,y,z) => (y,x,z)) q,
     both (fun (x,y,z) => (y,z,x)) q, both (fun (x,y,z) => (z,x,y)) q,
     both (fun (x,y,z) => (z,y,x)) q]

def partners (x : V) : List V :=
  ((images (x,x)).map Prod.fst).filter (fun y => y != x)

def samePair (x y z : V) : Bool :=
  (images (x,y)).any fun p => p == (x,z) || p == (z,x)

def term (a b : Int) : Int := a*b*(a*a+b*b)
def readout (x y : V) : Int :=
  term x.1 y.1 + term x.2.1 y.2.1 + term x.2.2 y.2.2

def dot (x y : V) : Int := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

def base : V := (1,2,3)
def values := ((partners base).map (readout base)).eraseDups

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem counts : And ((partners base).eraseDups.length = 47)
    (And (values.length = 33)
      (((partners base).map (dot base)).eraseDups.length = 23)) := by
  decide +kernel

theorem gap : (values.all fun r => values.all fun s =>
    r == s || decide (4 <= (r-s).natAbs)) = true := by
  decide +kernel

/-- The first test checks invariance under endpoint exchange and every
    signed permutation. The second supplies a symmetry for every tie. -/
theorem classification : ((partners base).all fun y =>
    ((images (base,y)).all fun p =>
      readout p.1 p.2 == readout base y && readout p.2 p.1 == readout base y) &&
    ((partners base).all fun z =>
      readout base y != readout base z || samePair base y z)) = true := by
  decide +kernel

/-- A different orbit defeats the same reading. -/
theorem collision :
    let x : V := (1,3,8)
    let y : V := (8,3,1)
    let z : V := (-8,-1,3)
    ((partners x).contains y && (partners x).contains z &&
      readout x y == 1202 && readout x z == 1202 && !(samePair x y z)) = true := by
  decide +kernel

open Synergetics Synergetics.Vacancy Synergetics.FCC

/-- The old complete probe separates a collision of the quartic reading. -/
theorem collision_resolved :
    let x : V := (1,3,8)
    let y : V := (8,3,1)
    let z : V := (-8,-1,3)
    readout x y = readout x z /\ Ne (Probe.unordered 4 x y) (Probe.unordered 4 x z) := by
  intro x y z
  have hx : Inside 4 x := by decide
  have hy : Inside 4 y := by decide
  have hz : Inside 4 z := by decide
  refine And.intro (by decide) ?_
  intro same
  have orbit := (Probe.unordered_iff_orbit (by decide) hx hy hx hz).mp same
  have eq := Wave.orbit_quadrance (by decide) hx hy orbit
  exact (by decide : Ne (Coxeter.Frame.quadrance x y) (Coxeter.Frame.quadrance x z)) eq

end VacancyReading
#print axioms VacancyReading.counts
#print axioms VacancyReading.gap
#print axioms VacancyReading.classification
#print axioms VacancyReading.collision
