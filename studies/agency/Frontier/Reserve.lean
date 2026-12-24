import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace Frontier.Reserve

-- An immediate control bid preserves different shares on success and
-- failure. Holding other terms fixed, reserve spending dilutes win odds.
def bid (V X L win lose power base scale b : Real) :=
  let p := power / (base + scale*b)
  p*(X+win*V) + (1-p)*(lose*V-L)

theorem strictCut (V X L win lose power base scale b : Real)
    (den : 0 < base + scale*b)
    (pos : 0 < scale*((1-lose)*V+L)) :
    bid V X L win lose power base scale b < V <->
    (power*(X+L+(win-lose)*V)-base*((1-lose)*V+L)) /
      (scale*((1-lose)*V+L)) < b := by
  have rewriteBid : bid V X L win lose power base scale b =
      power*(X+L+(win-lose)*V)/(base+scale*b)+(lose*V-L) := by
    unfold bid
    ring
  have cross (a b c : Real) (p : 0 < b) : a/b < c <-> a < c*b :=
    by field_simp
  rw [rewriteBid, <- lt_sub_iff_add_lt, cross _ _ _ den, cross _ _ _ pos]
  constructor <;> intro h <;> linarith

structure Stage where
  income : Real
  rate : Real
  need : Real
  floor : Real
  positive : 0 < rate
  cost : 0 <= need
  minimum : 0 <= floor

-- Ring-fenced principal x. Pay service and deterrence costs from receipts.
-- The distributed and retained amounts each equal half the balance.
def half (s : Stage) (x spend : Real) := (s.income + s.rate*x - spend)/2

def cutoff (s : Stage) (next : Real) :=
  max 0 (max ((2*s.floor+s.need-s.income)/s.rate)
    ((2*next+s.need-s.income)/(2+s.rate)))

def funds (s : Stage) (x spend : Real) :=
  0 <= x /\ s.need <= spend /\ s.floor <= half s x spend

theorem backward (s : Stage) (x next : Real) :
    (exists spend, funds s x spend /\ next <= x + half s x spend) <->
    cutoff s next <= x := by
  have h := s.positive
  unfold funds half cutoff
  have cross (a b c : Real) (p : 0 < b) : a/b <= c <-> a <= c*b :=
    by field_simp
  rw [max_le_iff, max_le_iff, cross _ _ _ h, cross _ _ _ (by linarith : 0 < 2+s.rate)]
  constructor
  . intro ok
    cases ok; rename_i b hb
    exact And.intro hb.1.1 (And.intro (by linarith [hb.1.2.1,hb.1.2.2])
      (by linarith [hb.1.2.1,hb.2]))
  . intro ok
    exact Exists.intro s.need (And.intro (And.intro ok.1 (And.intro le_rfl
      (by linarith [ok.2.1]))) (by linarith [ok.2.2]))

-- Either shock can recur. The authority observes this date's shock
-- before spending and must remain able to fund every subsequent branch.
abbrev Year := Bool -> Stage

def feasible : List Year -> Real -> Prop
  | [], x => 0 <= x
  | y :: ys, x => forall shock, exists b, funds (y shock) x b /\
      feasible ys (x + half (y shock) x b)

def capital : List Year -> Real
  | [] => 0
  | y :: ys => max (cutoff (y true) (capital ys)) (cutoff (y false) (capital ys))

theorem exactCapital (ys : List Year) (x : Real) :
    feasible ys x <-> capital ys <= x := by
  induction ys generalizing x with
  | nil => exact Iff.rfl
  | cons y ys ih =>
    simp only [feasible, ih, backward, capital, max_le_iff]
    constructor
    . exact fun h => And.intro (h true) (h false)
    . intro h shock
      cases shock
      . exact h.2
      . exact h.1

end Frontier.Reserve
