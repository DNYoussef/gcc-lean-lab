import Connections.ChoiceBounds
import Mathlib.Tactic.Linarith

/-! Sharp margins for a scalar shortlist on a fixed passing menu. -/
namespace Connections.ApproximateChoice
open Atlas

variable {X : Type} (s : Finset X) (score : X -> Real) (d e : Real)

/-- True scores stay fixed. Each displayed score can move independently by d. -/
def Accurate (shown : X -> Real) :=
  forall i, Membership.mem s i ->
    score i - d <= shown i /\ shown i <= score i + d

/-- The displayed minimum is recomputed. All ties at slack e are admitted. -/
def Possible (x : X) :=
  exists shown, Accurate s score d shown /\
    forall y, Membership.mem s y -> shown x <= shown y + e

def Minimum (m : Real) :=
  (exists b, Membership.mem s b /\ score b = m) /\
  forall y, Membership.mem s y -> m <= score y

/-- Two errors can close a gap. The worst case moves x down and its rivals up. -/
theorem band {m : Real} (best : Minimum s score m) (hd : 0 <= d) (he : 0 <= e)
    {x : X} (hx : Membership.mem s x) :
    Possible s score d e x <-> score x <= m + e + 2*d := by
  classical
  constructor
  . intro h
    have b := best.1.choose_spec
    have a := h.choose_spec.1 x hx
    have c := h.choose_spec.1 _ b.1
    have k := h.choose_spec.2 _ b.1
    linarith [b.2]
  intro bound
  refine Exists.intro (fun i => if i = x then score i - d else score i + d) ?_
  constructor
  . intro i _
    dsimp only; split <;> constructor <;> linarith
  . intro y hy
    simp only [if_true]
    split
    . subst y
      linarith
    . linarith [best.2 y hy]

/-- A separately known exact benchmark cannot move up. Only one error enters. -/
theorem fixed (m : Real) (hd : 0 <= d) {x : X} (hx : Membership.mem s x) :
    (exists shown, Accurate s score d shown /\ shown x <= m + e) <->
    score x <= m + e + d := by
  constructor
  . intro h
    linarith [(h.choose_spec.1 x hx).1, h.choose_spec.2]
  intro h
  exact Exists.intro (fun i => score i - d) (And.intro
    (fun i _ => And.intro le_rfl (by show score i - d <= score i + d; linarith)) (by show score x - d <= m + e; linarith))

/-- Every possible return is efficient exactly when every dominated key
lies strictly beyond the enlarged band. No scalar monotonicity is assumed. -/
theorem margin (f : X -> Score) {m : Real} (best : Minimum s score m)
    (hd : 0 <= d) (he : 0 <= e) :
    (forall x, Membership.mem s x -> Possible s score d e x -> Front f s x) <->
    (forall x, Membership.mem s x -> Not (Front f s x) -> m + e + 2*d < score x) := by
  constructor
  . intro all x hx bad
    exact lt_of_not_ge (fun small => bad (all x hx ((band s score d e best hd he hx).mpr small)))
  intro gap x hx possible
  by_contra bad
  exact not_lt_of_ge ((band s score d e best hd he hx).mp possible) (gap x hx bad)

/-- Exact comparison of the two printed error decimals, work and size.
This arithmetic statement does not verify a numerical integration. -/
theorem cooling :
    let a := Score.mk (7740323680041853 / 10^24) 30724 77
    let b := Score.mk (1134761409104986 / 10^23) 30724 78
    Beats a b /\ b.err <= 1 / 10^6 /\ (1:Real) / 10^13 < a.err /\
    (b.size-57)/(89-57) = (a.size-57)/(89-57) + 1/32 := by
  norm_num [Beats,Below]

/-- Two keys suffice to witness failure at equality in the margin test. -/
theorem boundary :
    let scores := fun x : Bool => if x then (21:Real)/32 else 20/32
    Possible {false,true} scores (1/64) 0 true /\
    Not (Possible {false,true} scores 0 0 true) := by
  intro scores
  have best : Minimum {false,true} scores (20/32) := by
    refine And.intro (Exists.intro false (And.intro (by simp) rfl)) ?_
    intro y _
    cases y <;> norm_num [scores]
  have h : Membership.mem ({false,true} : Finset Bool) true := by simp
  rw [band _ _ _ _ best (by norm_num) (by norm_num) h,
      band _ _ _ _ best (by norm_num) (by norm_num) h]
  norm_num [scores]

end Connections.ApproximateChoice
