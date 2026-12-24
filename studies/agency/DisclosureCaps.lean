import Disclosure

set_option autoImplicit false
namespace Carse.Study.Disclosure
open Carse.Core Carse.Alignment.RatchetAndCore

def Initial (f : Real) (i : Split) : Prop :=
  0 <= i.x /\ 0 <= i.y /\ 0 <= i.z /\ i.x + i.y + i.z = 1 /\ f <= i.z

def Reach (a b c : Real) (i p : Split) : Prop :=
  abs (p.x - i.x) <= a /\ abs (p.y - i.y) <= b /\ abs (p.z - i.z) <= c

variable {u v w f a b c : Real}

theorem strict_caps_iff (d : Domain u v w f) (ha : 0 <= a) (hb : 0 <= b)
    (_hc : 0 <= c) (payment loss cost : Real) :
    (Exists fun i => Exists fun p => Exists fun q =>
      Initial f i /\ Reach a b c i p /\ Reach a b c i q /\
      Credible u v w f p q /\ q.z - loss < p.z + payment - cost) <->
    u + v + w - 2 <= 2 * min c (a+b) /\
      u + v + w - 2 + cost < payment + loss := by
  constructor
  . intro h
    refine h.elim fun i h => h.elim fun p h => h.elim fun q h => ?_
    have hp := h.2.1
    have hq := h.2.2.1
    have safe := h.2.2.2.1
    have pay := h.2.2.2.2
    have bound := lower_bound safe
    dsimp only [Credible, Safe, InCore3] at safe
    simp only [Reach, abs_le] at hp hq
    constructor
    . rcases min_choice c (a+b) with e | e <;> rw [e] <;> linarith
    . linarith only [pay, bound]
  intro h
  have limit := h.1
  have pay := h.2
  let g := u + v + w - 2
  let t := min g (2*a)
  have tight : g <= 2*c := by linarith only [limit, min_le_left c (a+b)]
  have room : g <= 2*(a+b) := by linarith only [limit, min_le_right c (a+b)]
  unfold Domain at d
  have pos : 0 <= g := by unfold g; linarith
  have tx : 0 <= t := le_min pos (by linarith)
  have ta : t <= 2*a := min_le_right _ _
  have ty : t <= g := min_le_left _ _
  have tb : g - t <= 2*b := by
    apply sub_le_comm.mp
    apply le_min <;> linarith
  let q := quiet v w
  let p := Split.mk (q.x+t) (q.y+g-t) (q.z-g)
  let i := Split.mk ((p.x+q.x)/2) ((p.y+q.y)/2) ((p.z+q.z)/2)
  refine Exists.intro i (Exists.intro p (Exists.intro q ?_))
  simp only [Initial, Reach, abs_le, Credible, Safe, InCore3, i, p, q, quiet]
  unfold g at *
  repeat' first | constructor | linarith

#print axioms strict_caps_iff
end Carse.Study.Disclosure
