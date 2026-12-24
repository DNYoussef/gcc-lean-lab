import Carse.Core
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto

set_option autoImplicit false
noncomputable section
namespace Papers.Settlement
open Carse.Core Carse.Alignment.RatchetAndCore

variable {W R : Type} (V floor : Real) (v : W -> Claims) (obs : W -> R)

-- Peers know the world, the protected party only its record.
-- Each names its own payment. No interim incentive or enforcement claim.
def PrivateSplit :=
  exists (x y : W -> Real) (z : R -> Real),
    forall w, Safe V floor (v w) (Split.mk (x w) (y w) (z (obs w)))

def lower (q : Claims) := max (max q.c floor) (q.ac + q.bc - V)
def upper (q : Claims) := min (V - q.ab) (V - q.a - q.b)
def compatible (q : Claims) := q.a + q.bc <= V /\ q.b + q.ac <= V

theorem slice (q : Claims) (z : Real) :
    (exists x y, Safe V floor q (Split.mk x y z)) <->
    compatible V q /\ lower V floor q <= z /\ z <= upper V q := by
  have eq : (exists x y, Safe V floor q (Split.mk x y z)) <->
      exists x y, InCore3 V q.a q.b (max q.c floor) q.ab q.bc q.ac x y z := by
    apply exists_congr
    intro x
    apply exists_congr
    intro y
    simp only [Safe, InCore3, max_le_iff]
    tauto
  rw [eq, feasible_z_iff]
  unfold compatible lower upper
  tauto

-- Arbitrarily many worlds. Pairwise inequalities suffice even without
-- attained extrema because each observed cell has a finite upper bound.
theorem privateIff :
    PrivateSplit V floor v obs <->
      (forall w, compatible V (v w)) /\
      (forall w u, obs w = obs u -> lower V floor (v w) <= upper V (v u)) := by
  classical
  constructor
  . intro h0
    cases h0; rename_i x h0
    cases h0; rename_i y h0
    cases h0; rename_i z h
    have good := fun w => (slice V floor (v w) (z (obs w))).mp
      (Exists.intro (x w) (Exists.intro (y w) (h w)))
    refine And.intro (fun w => (good w).1) ?_
    intro w u same
    have hi := (good u).2.2
    rw [<- same] at hi
    exact le_trans (good w).2.1 hi
  intro ok
  cases ok; rename_i parts pairwise
  let cell (r : R) : Set Real :=
    fun a => exists w, obs w = r /\ a = lower V floor (v w)
  let z (r : R) := sSup (cell r)
  have good : forall w, exists x y, Safe V floor (v w) (Split.mk x y (z (obs w))) := by
    intro w
    apply (slice V floor (v w) _).mpr
    have mem : Membership.mem (cell (obs w)) (lower V floor (v w)) :=
      Exists.intro w (And.intro rfl rfl)
    have ub : forall a, Membership.mem (cell (obs w)) a -> a <= upper V (v w) := by
      intro a ha
      cases ha; rename_i u hu
      have same := hu.1
      rw [hu.2]
      exact pairwise u w same
    exact And.intro (parts w) (And.intro
      (le_csSup (Exists.intro (upper V (v w)) (fun {a} ha => ub a ha)) mem)
      (csSup_le (Exists.intro _ mem) (fun a ha => ub a ha)))
  choose x y h using good
  exact Exists.intro x (Exists.intro y (Exists.intro z h))

-- A sharp floor separation for the two worlds from Core.hiddenCost.
def left := Claims.mk 40 0 0 40 0 40
def right := Claims.mk 0 40 0 40 40 0
def game (w : Bool) := if w then right else left

theorem privateLimit :
    PrivateSplit 100 floor game (fun _ => ()) <-> floor <= 60 := by
  rw [privateIff]
  norm_num [Bool.forall_bool, game, left, right, compatible, lower, upper, max_le_iff]

theorem fullLimit :
    (exists p, Safe 100 floor left p /\ Safe 100 floor right p) <-> floor <= 20 := by
  rw [common, floorIff]
  norm_num [Five, envelope, left, right, max_def]
  grind

open Carse.Cooperation

-- With any number of observers, a complete allocation must work
-- throughout an entire linked component, not just each person's fiber.
variable {I : Type} [Fintype W] (see : I -> W -> R)
open scoped Classical

def cell (w : W) := Finset.univ.filter (Linked see w)

theorem present (w : W) : (cell see w).Nonempty :=
  Exists.intro w (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (.refl w)))

def worst (w : W) : Claims :=
  let high (f : Claims -> Real) := (cell see w).sup' (present see w) (fun u => f (v u))
  Claims.mk (high Claims.a) (high Claims.b) (high Claims.c)
    (high Claims.ab) (high Claims.bc) (high Claims.ac)

theorem aggregate (w : W) (p : Split) :
    Safe V floor (worst v see w) p <->
      forall u, Linked see w u -> Safe V floor (v u) p := by
  simp only [Safe, InCore3, worst, Finset.sup'_le_iff, cell,
    Finset.mem_filter, Finset.mem_univ, true_and]
  have self : Linked see w w := .refl w
  grind

theorem publicIff :
    (exists f, Implementable see f /\ forall w, Safe V floor (v w) (f w)) <->
      forall w, Five V floor (worst v see w) := by
  letI : Nonempty Split := Nonempty.intro (Split.mk 0 0 0)
  rw [agreementIff]
  apply forall_congr'
  intro w
  rw [<- feasible]
  exact exists_congr (fun p => (aggregate V floor v see w p).symm)

-- Two informed peers, plus one person who either sees a reliable
-- disclosure or receives a constant record.
def reports (reveal : Bool) (i : Fin 3) (w : Bool) :=
  if i = 2 then reveal && w else w

def complete (reveal : Bool) :=
  exists f, Implementable (reports reveal) f /\ forall w, Safe 100 floor (game w) (f w)

theorem silent : complete floor false <-> floor <= 20 := by
  have h := indistinguishable (reports false) 2 rfl 100 floor left right
  exact h.trans ((common 100 floor left right).symm.trans (fullLimit floor))

theorem disclosed : complete floor true <-> floor <= 60 := by
  constructor
  . intro h
    cases h with
    | intro f ok =>
      have a : Safe 100 floor left (f false) := ok.2 false
      norm_num [Safe, InCore3, left] at a
      linarith
  intro h
  let f : Bool -> Split := fun w =>
    if w then Split.mk 0 40 60 else Split.mk 40 0 60
  refine Exists.intro f (And.intro ?_ ?_)
  . intro i
    exact Exists.intro f (fun w => by simp [reports])
  intro w
  cases w <;> norm_num [f, Safe, game, left, right, InCore3, h]


-- Same two worlds. When B and C both receive constant records,
-- efficiency fixes A too, even though A still knows the world.
theorem twoUninformed :
    (exists (x : Bool -> Real) (y z : Real),
      forall w, Safe 100 floor (game w) (Split.mk (x w) y z)) <-> floor <= 20 := by
  constructor
  . rintro h
    cases h; rename_i x h
    cases h; rename_i y h
    cases h; rename_i z ok
    have l := ok false
    have r := ok true
    norm_num [game, left, right, Safe, InCore3] at l r
    linarith
  . intro h
    refine Exists.intro (fun _ => 40) (Exists.intro 40 (Exists.intro 20 ?_))
    intro w
    cases w <;> norm_num [game, left, right, Safe, InCore3, h]

end Papers.Settlement
