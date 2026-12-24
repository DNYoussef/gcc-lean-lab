import Connections.RobustAgreement

/-! A reserve paid once can bridge a sequence of changing agreement costs. -/
namespace Connections.TransitionReserve
open Connections.RobustAgreement
noncomputable section

/-- A phase has a fixed net inflow and an attainable minimum expenditure.
Later phases do not depend on how the current agreement was implemented. -/
structure Phase where
  inflow : Real
  allowed : Real -> Prop
  due : Real
  attain : allowed due
  lower : forall p, allowed p -> due <= p

/-- No borrowing. Inflow precedes expenditure. Unspent funds carry forward. -/
def feasible : List Phase -> Real -> Prop
  | [], r => 0 <= r
  | p :: rest, r => 0 <= r /\ exists x, p.allowed x /\
      feasible rest (r + p.inflow - x)

/-- Work backwards from a zero closing requirement. -/
def reserve : List Phase -> Real
  | [] => 0
  | p :: rest => max 0 (p.due - p.inflow + reserve rest)

/-- Minimum payments suffice, even when the alternatives are not an interval. -/
theorem exactReserve (ps : List Phase) (r : Real) :
    feasible ps r <-> reserve ps <= r := by
  induction ps generalizing r with
  | nil => exact Iff.rfl
  | cons p rest ih =>
    simp only [feasible, ih, reserve, max_le_iff]
    constructor
    . intro ok
      have lower := p.lower _ ok.2.choose_spec.1
      exact And.intro ok.1 (by linarith [ok.2.choose_spec.2])
    . intro h
      exact And.intro h.1 (Exists.intro p.due (And.intro p.attain (by linarith)))

/-- Cumulative excess of minimum expenditure over inflows. -/
def gap : List Phase -> Real
  | [] => 0
  | p :: rest => p.due - p.inflow + gap rest

/-- The zero prefix includes the initial nonnegativity constraint. -/
theorem allPrefixes (ps : List Phase) (r : Real) :
    feasible ps r <-> forall n : Nat, gap (ps.take n) <= r := by
  rw [exactReserve]
  induction ps generalizing r with
  | nil => simp [reserve, gap]
  | cons p rest ih =>
    rw [reserve, max_le_iff]
    constructor
    . intro h n
      cases n with
      | zero => simpa [gap] using h.1
      | succ n =>
        have t := (ih (r - (p.due - p.inflow))).mp (by linarith) n
        rw [List.take_succ_cons, gap]
        linarith
    . intro h
      have start := h 0
      simp only [List.take_zero, gap] at start
      refine And.intro start ?_
      have t : reserve rest <= r - (p.due - p.inflow) := by
        apply (ih _).mpr
        intro n
        have hx := h (n+1)
        rw [List.take_succ_cons, gap] at hx
        linarith
      linarith

/-- Each phase independently faces the three possible claim patterns. -/
def silent (income : Real) : Phase where
  inflow := income
  allowed V := exists p, forall w, fits V w p
  due := 15
  attain := (blind 15).mpr le_rfl
  lower V := (blind V).mp

/-- A fresh public answer to whether the third member has the claim. -/
def told (income : Real) : Phase where
  inflow := income
  allowed V := exists pay : Bool -> Prod Real (Prod Real Real),
    forall w, fits V w (pay (report w))
  due := 12
  attain := (informed 12).mpr le_rfl
  lower V := (informed V).mp

def late := [told 13, silent 12, silent 14, told 15]
def early := [told 13, told 12, silent 14, silent 15]

/-- Initial and final cumulative checks pass with zero. Phase three binds. -/
theorem bottleneck :
    gap (late.take 1) = -1 /\ gap (late.take 2) = 2 /\
    gap (late.take 3) = 3 /\ gap late = 0 /\ reserve late = 3 := by
  norm_num [late, gap, reserve, told, silent, max_def]

/-- Same inflows, two reports either way, same final total. Timing matters. -/
theorem timing (r : Real) :
    gap early = gap late /\ (feasible early r <-> 0 <= r) /\
      (feasible late r <-> 3 <= r) := by
  rw [exactReserve, exactReserve]
  norm_num [early, late, gap, reserve, told, silent, max_def]

end
end Connections.TransitionReserve
