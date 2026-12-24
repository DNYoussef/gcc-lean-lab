import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! An exact promise to one member of a three-member transferable-utility game. -/
namespace Connections.SurvivalShare

structure Claims where
  a : Real
  b : Real
  c : Real
  ab : Real
  bc : Real
  ac : Real

/-- Efficiency, individual and pair claims, and a floor for the third member. -/
def Safe (V floor : Real) (g : Claims) (x y z : Real) :=
  x + y + z = V /\ g.a <= x /\ g.b <= y /\ g.c <= z /\
  g.ab <= x+y /\ g.bc <= y+z /\ g.ac <= x+z /\ floor <= z

variable {I : Type} (V floor : Real) (g : I -> Claims) (z : Real)

/-- The first two amounts, like the third, have to agree across games. -/
def Common := exists x y, forall i, Safe V floor (g i) x y z

/-- Intersect these bounds over all ordered pairs, including equal indices. -/
def Window (u v : Claims) :=
  u.a + v.bc <= V /\ u.ac + v.b <= V /\
  max floor (max u.c (u.ac + v.bc - V)) <= z /\
  z <= min (V - u.ab) (V - u.a - v.b)

theorem mixed {u v : Claims} {x y : Real}
    (hu : Safe V floor u x y z) (hv : Safe V floor v x y z) :
    Window V floor z u v := by
  unfold Safe at hu hv
  unfold Window
  rw [max_le_iff, max_le_iff, le_min_iff]

  repeat' first | constructor | linarith

/-- Even with infinitely many games, no extrema need be attained. -/
theorem interval [Nonempty I] :
    Common V floor g z <-> forall i j, Window V floor z (g i) (g j) := by
  constructor
  . intro h i j
    exact mixed V floor z (h.choose_spec.choose_spec i) (h.choose_spec.choose_spec j)
  intro h
  let low (i : I) := max (g i).a ((g i).ac - z)
  let high (j : I) := min (V - (g j).bc) (V - z - (g j).b)
  have cross : forall i j, low i <= high j := by
    intro i j
    have w := h i j
    unfold Window at w
    rw [max_le_iff, max_le_iff, le_min_iff] at w
    unfold low high
    rw [max_le_iff, le_min_iff, le_min_iff]
    repeat' first | constructor | linarith
  let x := sSup (Set.range low)
  have hi : forall j, x <= high j := by
    intro j
    apply csSup_le (Set.range_nonempty low)
    intro a ha
    apply Exists.elim ha
    intro i eq
    rw [<- eq]
    exact cross i j
  refine Exists.intro x (Exists.intro (V-z-x) ?_)
  intro i
  have lo : low i <= x := by
    apply le_csSup _ (Set.mem_range_self i)
    refine Exists.intro (high i) ?_
    intro a ha
    apply Exists.elim ha
    intro k eq
    rw [<- eq]
    exact cross k i
  have floorPair := h i i
  have upper := hi i
  unfold Window at floorPair
  rw [max_le_iff, max_le_iff, le_min_iff] at floorPair
  unfold low at lo
  unfold high at upper
  rw [max_le_iff] at lo
  rw [le_min_iff] at upper
  unfold Safe
  repeat' first | constructor | linarith

/-- In this pair test the prescribed z is fixed before quantifying over pairs. -/
theorem pairs [Nonempty I] :
    Common V floor g z <->
    forall i j, exists x y, Safe V floor (g i) x y z /\ Safe V floor (g j) x y z := by
  constructor
  . intro h i j
    exact Exists.intro h.choose (Exists.intro h.choose_spec.choose (And.intro
      (h.choose_spec.choose_spec i) (h.choose_spec.choose_spec j)))
  intro localPair
  apply (interval V floor g z).mpr
  intro i j
  have ok := (localPair i j).choose_spec.choose_spec
  exact mixed V floor z ok.1 ok.2

end Connections.SurvivalShare
namespace Connections.SurvivalShare.Example

def game : Bool -> Claims
  | false => Claims.mk 4 1 0 3 0 6
  | true => Claims.mk 1 4 0 3 6 0

/-- Given the game, any third share from one through five works. -/
theorem individual (i : Bool) (z : Real) :
    (exists x y, Safe 10 1 (game i) x y z) <-> 1 <= z /\ z <= 5 := by
  have h := interval 10 1 (fun _ : Unit => game i) z
  unfold Common at h
  simp at h
  rw [h]
  cases i <;> norm_num [Window, game, max_le_iff, le_min_iff]

/-- With one allocation for both games the interval collapses to two. -/
theorem shared (z : Real) : Common 10 1 game z <-> z = 2 := by
  rw [interval]
  constructor
  . intro h
    have w := h false true
    norm_num [Window, game, max_le_iff, le_min_iff] at w
    linarith
  . intro h i j
    subst z
    cases i <;> cases j <;> norm_num [Window, game]

/-- A common split pays C two. Both AB ceilings exceed three, yet no common
split meets a floor of three. Separate feasibility follows from individual. -/
theorem ceiling :
    Common 10 1 game 2 /\
    (forall i, 3 < 10 - (game i).ab) /\
    Not (exists z, Common 10 3 game z) := by
  refine And.intro ((shared 2).mpr rfl) (And.intro ?_ ?_)
  . intro i
    cases i <;> norm_num [game]
  . intro h
    have w := (interval 10 3 game h.choose).mp h.choose_spec false true
    norm_num [Window, game, max_le_iff, le_min_iff] at w
    linarith

end Connections.SurvivalShare.Example
