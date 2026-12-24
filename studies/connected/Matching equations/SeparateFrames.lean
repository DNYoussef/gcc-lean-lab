import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SeparateFrames
abbrev Row := Prod Real Real
abbrev Frame := Prod Row Row

def det (a b : Row) : Real := a.1 * b.2 - a.2 * b.1
def sq (a : Row) : Real := a.1^2 + a.2^2
def act (a : Row) (g : Frame) : Row :=
  (a.1 * g.1.1 + a.2 * g.2.1, a.1 * g.1.2 + a.2 * g.2.2)

theorem horizontal {a : Row} (ha : Ne a 0) {r : Real} (hr : 0 < r) :
    Exists fun g : Frame => det g.1 g.2 = 1 /\ act a g = (r, 0) := by
  by_cases h : a.1 = 0
  case pos =>
    have hn : Ne a.2 0 := fun e => ha (Prod.ext h e)
    refine Exists.intro ((0, -a.2/r), (r/a.2, 0)) ?_
    simp [det, act, h]
    constructor <;> field_simp
  refine Exists.intro ((r/a.1, -a.2/r), (0, a.1/r)) ?_
  simp [det, act, h, hr.ne']
  constructor <;> field_simp
  ring

theorem four_small {a b c d : Row}
    (ha : Ne a 0) (hb : Ne b 0) (hc : Ne c 0) (hd : Ne d 0)
    {eps : Real} (he : 0 < eps) :
    Exists fun f : Frame => Exists fun g : Frame =>
    Exists fun j : Frame => Exists fun k : Frame =>
      det f.1 f.2 = 1 /\ det g.1 g.2 = 1 /\ det j.1 j.2 = 1 /\ det k.1 k.2 = 1 /\
      sq (act a f) * sq (act b g) * sq (act c j) * sq (act d k) < eps := by
  have f := horizontal ha zero_lt_one
  have g := horizontal hb zero_lt_one
  have j := horizontal hc zero_lt_one
  have k := horizontal hd (Real.sqrt_pos.mpr (half_pos he))
  refine Exists.intro f.choose (Exists.intro g.choose
    (Exists.intro j.choose (Exists.intro k.choose ?_)))
  rw [f.choose_spec.1, g.choose_spec.1, j.choose_spec.1, k.choose_spec.1,
    f.choose_spec.2, g.choose_spec.2, j.choose_spec.2, k.choose_spec.2]
  simp only [sq, Real.sq_sqrt (half_pos he).le]
  simp [half_lt_self he]

end SeparateFrames
#print axioms SeparateFrames.horizontal
#print axioms SeparateFrames.four_small
