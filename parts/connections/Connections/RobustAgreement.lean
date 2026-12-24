import Connections.SurvivalShare
import Mathlib.Data.Finset.Lattice.Fold

/-! The least common budget when one allocation must withstand several games. -/
namespace Connections.RobustAgreement
open Connections.SurvivalShare
noncomputable section

/-- All claims are fixed amounts, even when the available total changes. -/
def needed (g : Claims) : Real :=
  max (g.a + g.b + g.c)
    (max (g.a + g.bc) (max (g.b + g.ac)
      (max (g.c + g.ab) ((g.ab + g.bc + g.ac) / 2))))

/-- Invert the interval test, allowing the third payment to vary. -/
theorem single (g : Claims) (V : Real) :
    (exists z x y, Safe V g.c g x y z) <-> needed g <= V := by
  have test (z : Real) : (exists x y, Safe V g.c g x y z) <-> Window V g.c z g g := by
    have h := interval V g.c (fun _ : Unit => g) z
    simpa [Common] using h
  simp only [test, Window, needed, max_le_iff, le_min_iff]
  constructor
  . intro ok
    have h := ok.choose_spec
    repeat' first | constructor | linarith
  . intro h
    refine Exists.intro (max g.c (g.ac + g.bc - V)) ?_
    cases le_total g.c (g.ac + g.bc - V) with
    | inl le => rw [max_eq_right le]; repeat' first | constructor | linarith
    | inr le => rw [max_eq_left le]; repeat' first | constructor | linarith

variable {I : Type} (s : Finset I) (hs : s.Nonempty) (g : I -> Claims)
  (A B C : Real)

/-- Raise individual claims to agency floors and retain each largest threat. -/
def envelope : Claims :=
  Claims.mk (max A (s.sup' hs (fun i => (g i).a)))
    (max B (s.sup' hs (fun i => (g i).b)))
    (max C (s.sup' hs (fun i => (g i).c)))
    (s.sup' hs (fun i => (g i).ab))
    (s.sup' hs (fun i => (g i).bc))
    (s.sup' hs (fun i => (g i).ac))

def Agreement (V : Real) :=
  exists z x y, A <= x /\ B <= y /\ forall i, Membership.mem s i -> Safe V C (g i) x y z

theorem threshold (V : Real) :
    Agreement s g A B C V <-> needed (envelope s hs g A B C) <= V := by
  rw [<- single]
  unfold Agreement
  apply exists_congr
  intro z
  apply exists_congr
  intro x
  apply exists_congr
  intro y
  simp only [Safe, envelope, max_le_iff, Finset.sup'_le_iff]
  have witness := hs.choose_spec
  constructor
  . intro h
    have one := h.2.2 _ witness
    grind
  . intro h
    grind

/-- Exact nonnegative supplement. Claims do not grow with the supplement. -/
theorem reserve (V extra : Real) :
    (0 <= extra /\ Agreement s g A B C (V + extra)) <->
      max 0 (needed (envelope s hs g A B C) - V) <= extra := by
  rw [threshold s hs, max_le_iff]
  constructor <;> intro h <;> constructor <;> linarith

inductive World where
  | first | second | third
open World

def threat : World -> Claims
  | first => Claims.mk 5 0 0 5 5 5
  | second => Claims.mk 0 5 0 5 5 5
  | third => Claims.mk 0 0 5 5 5 5

def fits (V : Real) (w : World) (p : Prod Real (Prod Real Real)) :=
  0 <= p.1 /\ 0 <= p.2.1 /\ Safe V 2 (threat w) p.1 p.2.1 p.2.2

/-- A common payment requires fifteen units. -/
theorem blind (V : Real) : (exists p, forall w, fits V w p) <-> 15 <= V := by
  constructor
  . intro h
    have a := h.choose_spec first
    have b := h.choose_spec second
    have c := h.choose_spec third
    simp only [fits, Safe, threat] at a b c
    linarith
  . intro h
    refine Exists.intro (5,5,V-10) ?_
    intro w
    cases w <;> simp only [fits, Safe, threat] <;> repeat' first | constructor | linarith

def report : World -> Bool
  | first | second => false
  | third => true

/-- Knowing only whether the third individual claim is active saves three. -/
theorem informed (V : Real) :
    (exists pay : Bool -> Prod Real (Prod Real Real), forall w, fits V w (pay (report w))) <-> 12 <= V := by
  constructor
  . intro h
    have a := h.choose_spec first
    have b := h.choose_spec second
    simp only [fits, Safe, report, threat] at a b
    linarith
  . intro h
    refine Exists.intro (fun signal => if signal then (5,V-10,5) else (5,5,V-10)) ?_
    intro w
    cases w <;> simp [fits, Safe, report, threat] <;> repeat' first | constructor | linarith

/-- At twelve any pair can agree, using a different payment for each pair. -/
theorem pairs (i j : World) : exists p, fits 12 i p /\ fits 12 j p := by
  cases i <;> cases j <;>
    first | (refine Exists.intro (5,5,2) ?_; norm_num [fits, Safe, threat]; done)
          | (refine Exists.intro (5,2,5) ?_; norm_num [fits, Safe, threat]; done)
          | (refine Exists.intro (2,5,5) ?_; norm_num [fits, Safe, threat])

end
end Connections.RobustAgreement
