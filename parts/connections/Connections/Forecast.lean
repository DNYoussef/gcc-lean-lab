import Std

/-! Exact scope of exclusion from partial observation with a scored error floor. -/
namespace Connections.Forecast

structure Row where
  valid : Bool
  err : Nat

/-- Natural numbers can represent ordered levels including exact score ties. -/
structure Menu (X : Type) where
  work : X -> Nat
  size : X -> Nat
  floor : Nat
  limit : Nat
  fits : floor <= limit

variable {X : Type} (m : Menu X) (seen keep : X -> Prop) (data : X -> Row)

def Eligible (x : X) := (data x).valid = true /\ (data x).err <= m.limit

def Beats (y x : X) :=
  m.work y <= m.work x /\ m.size y <= m.size x /\
  max m.floor (data y).err <= max m.floor (data x).err /\
  (m.work y < m.work x \/ m.size y < m.size x \/
    max m.floor (data y).err < max m.floor (data x).err)

def Front (x : X) :=
  keep x /\ Eligible m data x /\
  forall y, keep y -> Eligible m data y -> Not (Beats m data y x)

/-- A measured key beats even the best possible scored error at the target. -/
def Witness (x : X) :=
  exists y, seen y /\ (data y).valid = true /\ (data y).err <= m.floor /\
    m.work y <= m.work x /\ m.size y <= m.size x /\
    (m.work y < m.work x \/ m.size y < m.size x)

/-- The kept identities are fixed before any hidden outcomes are revealed. -/
def Safe :=
  forall f : X -> Row, (forall y, seen y -> f y = data y) ->
    forall x, Front m (fun _ => True) f x <-> Front m keep f x

/-- With independently assignable unseen outcomes, all allowed completions have
the same frontier before and after the cut precisely under this witness rule. -/
theorem criterion (retain : forall y, seen y -> keep y) :
    Safe m seen keep data <-> forall x, Not (keep x) -> Witness m seen data x := by
  classical
  constructor
  . intro safe x out
    have hidden : Not (seen x) := fun h => out (retain x h)
    let f := fun y => if seen y then data y else Row.mk (decide (y = x)) 0
    have known : forall y, seen y -> f y = data y := fun y h => if_pos h
    have fx : f x = Row.mk true 0 := by simp [f,hidden]
    apply Classical.byContradiction
    intro missing
    apply out
    suffices h : Front m (fun _ => True) f x from ((safe f known x).mp h).1
    refine And.intro trivial (And.intro (by simp [Eligible,fx]) ?_)
    intro y _ good beats
    unfold Eligible at good
    unfold Beats at beats
    rw [fx] at beats
    by_cases paid : seen y
    . rw [known y paid] at good beats
      apply missing
      refine Exists.intro y (And.intro paid (And.intro good.1 ?_))
      simp only at beats
      exact And.intro (by omega) (And.intro beats.1 (And.intro beats.2.1 (by omega)))
    . have same : y = x := by simpa [f,paid] using good.1
      subst y
      rw [fx] at beats
      omega
  . intro cert f known
    have hit : forall x, Not (keep x) ->
        exists y, keep y /\ Eligible m f y /\ Beats m f y x := by
      intro x out
      apply Exists.elim (cert x out)
      intro y h
      refine Exists.intro y (And.intro (retain y h.1) ?_)
      unfold Eligible Beats
      rw [known y h.1]
      have fit := m.fits
      exact And.intro (And.intro h.2.1 (by omega)) (by omega)
    intro x
    constructor
    . intro orig
      have kept : keep x := by
        apply Classical.byContradiction
        intro out
        apply Exists.elim (hit x out)
        exact fun y h => orig.2.2 y trivial h.2.1 h.2.2
      exact And.intro kept (And.intro orig.2.1 (fun y _ => orig.2.2 y trivial))
    . intro small
      refine And.intro trivial (And.intro small.2.1 ?_)
      intro y _ valid better
      by_cases k : keep y
      . exact small.2.2 y k valid better
      . apply Exists.elim (hit y k)
        intro z h
        apply small.2.2 z h.1 h.2.1
        have beat := h.2.2
        unfold Beats at beat better
        unfold Beats
        omega

namespace Example

-- Only key false was evaluated. Key true is the proposed exclusion.
def menu (extra : Nat) : Menu Bool :=
  Menu.mk (fun b => if b then 4 + extra else 4) (fun _ => 3) 1 10 (by decide)
def paid (b : Bool) := b = false
def readout (e : Nat) (_ : Bool) := Row.mk true e

/-- The observed row must reach the floor and the hidden row must cost more. -/
theorem exactCut (extra e : Nat) :
    Safe (menu extra) paid paid (readout e) <-> e <= 1 /\ 0 < extra := by
  rw [criterion _ _ _ _ (fun _ h => h)]
  simp [Witness,paid,menu,readout]

theorem casesChecked :
    Safe (menu 1) paid paid (readout 1) /\
    Not (Safe (menu 0) paid paid (readout 1)) /\
    Not (Safe (menu 1) paid paid (readout 2)) /\
    Not (Safe (menu 1) paid paid (readout 11)) := by
  simp only [exactCut]
  decide

end Example
end Connections.Forecast
