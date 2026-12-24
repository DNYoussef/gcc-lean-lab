import Carse.RatchetAndCore
import Carse.Cooperation

namespace Carse.Core
open Carse.Alignment.RatchetAndCore Carse.Cooperation

structure Claims where
  a : Real
  b : Real
  c : Real
  ab : Real
  bc : Real
  ac : Real

structure Split where
  x : Real
  y : Real
  z : Real

def Safe (V floor : Real) (v : Claims) (p : Split) :=
  InCore3 V v.a v.b v.c v.ab v.bc v.ac p.x p.y p.z /\ floor <= p.z

-- Raising the third player's individual bound enforces the floor.
-- This adds TWO tests when the original three-player core exists.
def Five (V floor : Real) (v : Claims) :=
  v.ab + v.bc + v.ac <= 2*V /\
  v.a + v.bc <= V /\ v.b + v.ac <= V /\
  max v.c floor + v.ab <= V /\
  v.a + v.b + max v.c floor <= V

theorem feasible (V floor : Real) (v : Claims) :
    (exists p, Safe V floor v p) <-> Five V floor v := by
  constructor
  . rintro h
    cases h with
    | intro p ok =>
      unfold Safe InCore3 at ok
      unfold Five
      cases le_total v.c floor with
      | inl h => rw [max_eq_right h]; grind
      | inr h => rw [max_eq_left h]; grind
  intro h
  unfold Five at h
  let z := max (max v.c floor) (v.ac + v.bc - V)
  have good : exists x y, InCore3 V v.a v.b (max v.c floor) v.ab v.bc v.ac x y z := by
    rw [feasible_z_iff]
    refine And.intro h.2.1 (And.intro h.2.2.1 (And.intro le_rfl ?_))
    dsimp only [z]
    rw [max_le_iff, le_min_iff, le_min_iff]
    grind
  cases good with
  | intro x hx =>
    cases hx with
    | intro y data =>
      refine Exists.intro (Split.mk x y z) ?_
      simp only [Safe, InCore3] at *
      have lo := max_le_iff.mp data.2.2.2.1
      grind

theorem floorIff (V floor : Real) (v : Claims) :
    Five V floor v <-> Five V v.c v /\ floor <= V-v.ab /\ floor <= V-v.a-v.b := by
  unfold Five
  rw [max_self]
  cases le_total v.c floor with
  | inl h => rw [max_eq_right h]; grind
  | inr h => rw [max_eq_left h]; grind

noncomputable def envelope (u v : Claims) : Claims :=
  Claims.mk (max u.a v.a) (max u.b v.b) (max u.c v.c)
    (max u.ab v.ab) (max u.bc v.bc) (max u.ac v.ac)

theorem common (V floor : Real) (u v : Claims) :
    (exists p, Safe V floor u p /\ Safe V floor v p) <->
      Five V floor (envelope u v) := by
  rw [<- feasible]
  apply exists_congr
  intro p
  simp only [Safe, InCore3, envelope, max_le_iff]
  grind

-- Same total and same units in both worlds. Even one participant unable
-- to distinguish the games forces an agreed split to be constant.
theorem indistinguishable {I R : Type} (obs : I -> Bool -> R)
    (i : I) (same : obs i false = obs i true) (V floor : Real) (u v : Claims) :
    (exists f, Implementable obs f /\
      forall w, Safe V floor (if w then v else u) (f w)) <->
    Five V floor (envelope u v) := by
  rw [<- common]
  constructor
  . rintro h
    cases h with
    | intro f ok =>
      have eq := constantOnLinks obs ok.1 (.same i same)
      refine Exists.intro (f false) (And.intro (ok.2 false) ?_)
      rw [eq]
      exact ok.2 true
  . rintro h
    cases h with
    | intro p good =>
      refine Exists.intro (fun _ => p)
        (And.intro (fun _ => Exists.intro (fun _ => p) (fun _ => rfl)) ?_)
      intro w
      cases w
      . exact good.1
      . exact good.2

theorem hiddenCost :
    let u := Claims.mk 0.4 0 0 0.4 0 0.4
    let v := Claims.mk 0 0.4 0 0.4 0.4 0
    Five 1 0.25 u /\ Five 1 0.25 v /\ Five 1 0 (envelope u v) /\
      Not (Five 1 0.25 (envelope u v)) := by
  norm_num [Five, envelope, max_def]

end Carse.Core
