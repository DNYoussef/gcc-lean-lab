import Tradeoffs
import Table
open Tradeoffs

def score (r : Row) (i : Fin 3) : Nat :=
  if i = 0 then r.work else if i = 1 then r.err else r.size

def beats (a b : Row) : Bool :=
  a.work <= b.work && a.err <= b.err && a.size <= b.size &&
    (a.work < b.work || a.err < b.err || a.size < b.size)

theorem correct (a b : Row) : beats a b = true <-> Dominates (score a) (score b) := by
  simp [beats, Dominates, NoWorse, Loses, score, Fin.forall_fin_succ, Fin.exists_fin_succ, and_assoc, or_assoc]

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem coverage : menu.map Row.id = List.range 600 := by decide +kernel

def legal (r : Row) := List.Mem r menu
def kept (r : Row) := List.Mem r proposed

theorem safe : SafePruning legal score kept := by
  have sub : proposed.all (fun x => decide (Membership.mem menu x)) = true := by decide +kernel
  have cover : menu.all (fun x => proposed.any (fun y => decide (x = y) || beats y x)) = true := by
    decide +kernel
  constructor
  case subset =>
    intro x hx
    exact of_decide_eq_true (p := Membership.mem menu x) (List.all_eq_true.mp sub x hx)
  case witness =>
    intro x hx skip
    apply (List.any_eq_true.mp (List.all_eq_true.mp cover x hx)).elim
    intro y pair
    have hy := pair.1
    have h := pair.2
    simp only [Bool.or_eq_true, decide_eq_true_eq, correct] at h
    exact Exists.intro y (And.intro hy (h.resolve_left (fun e => skip (Eq.mpr (congrArg kept e) hy))))


def passes (xs : List Row) : Bool :=
  xs.all fun x => xs.all fun y =>
    decide (y = x) || x.work < y.work || x.err < y.err || x.size < y.size

theorem survivors (x : Row) : Strong legal score x <-> kept x := by
  constructor
  case mp =>
    intro s
    apply Classical.byContradiction
    intro missing
    apply (safe.witness x s.1 missing).elim
    intro y h
    have ne : Not (y = x) := fun e => missing (Eq.mp (congrArg kept e) h.1)
    exact noLoss.mpr h.2.1 (s.2 y (safe.subset y h.1) ne)
  case mpr =>
    intro hx
    apply liftStrong legal score kept safe
    refine And.intro hx ?_
    intro y hy ne
    have check : passes proposed = true := by decide +kernel
    have pair := List.all_eq_true.mp (List.all_eq_true.mp check x hx) y hy
    simp [ne, or_assoc] at pair
    simpa [Loses, score, Fin.exists_fin_succ] using pair

def ids : List Nat := [119, 174, 220, 221, 222, 223, 224, 229, 515, 516, 520]

theorem exactly (i : Nat) :
    (exists x, And (Strong legal score x) (x.id = i)) <-> List.Mem i ids := by
  have eq : ids = proposed.map Row.id := by decide +kernel
  rw [eq]
  simp only [survivors, kept]
  exact List.mem_map.symm

#print axioms coverage
#print axioms exactly

-- Add an exact substitute for 174 under a fresh identifier.
def withTie : List Row :=
  { id := 600, work := 1478, err := 427215468278789871501312, size := 9 } :: proposed

theorem tieRejected : passes withTie = false := by
  fail_if_success
    have : passes withTie = true := by decide +kernel
  decide +kernel

#print axioms tieRejected
