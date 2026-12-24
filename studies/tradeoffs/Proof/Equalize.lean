import Tradeoffs

open Tradeoffs
namespace Equalize
variable {A C : Type} [LE C] [LT C] [Std.IsLinearOrder C] [Std.LawfulOrderLT C]
variable [DecidableLE C] {legal : A -> Prop} {raw : A -> Scores C} {x : A} {z cap : C}

-- Positions are calls, error, changes. z is the common credit (zero here).
def credit (z cap e : C) := if e <= cap then z else e
def score (z cap : C) (raw : A -> Scores C) (x : A) (i : Fin 3) :=
  if i = 1 then credit z cap (raw x i) else raw x i

theorem monotoneCredit (hz : z <= cap) {a b : C} (ab : a <= b) :
    credit z cap a <= credit z cap b := by
  unfold credit
  by_cases h : b <= cap
  { rw [if_pos h, if_pos (Std.le_trans ab h)]
    exact Std.le_refl _ }
  rw [if_neg h]
  split
  { exact Std.le_trans hz (Std.not_lt.mp (fun lt => h (Std.le_of_lt lt))) }
  exact ab

theorem rawStrict (hz : z <= cap) (win : Strong legal (score z cap raw) x) :
    Strong legal raw x := by
  refine And.intro win.1 ?_
  intro y hy ne
  apply Classical.byContradiction
  intro fails
  have le := noLoss.mp fails
  apply noLoss.mpr _ (win.2 y hy ne)
  intro i
  unfold score
  split
  { exact monotoneCredit hz (le i) }
  exact le i

-- For an adequate choice, only adequate rivals can disqualify it.
theorem resourceTest (hz : z <= cap) (hx : legal x) (ok : raw x 1 <= cap) :
    Strong legal (score z cap raw) x <->
    (forall y, legal y -> raw y 1 <= cap -> raw y 0 <= raw x 0 ->
      raw y 2 <= raw x 2 -> y = x) := by
  constructor
  { intro win y hy good calls changes
    apply Classical.byContradiction
    intro ne
    apply noLoss.mpr _ (win.2 y hy ne)
    unfold NoWorse
    simp [Fin.forall_fin_succ, score, credit, good, ok, calls, changes, Std.le_refl] }
  intro unique
  refine And.intro hx ?_
  intro y hy ne
  apply Classical.byContradiction
  intro fails
  have le := noLoss.mp fails
  apply ne
  apply unique y hy
  { by_cases good : raw y 1 <= cap
    { exact good }
    have low : raw y 1 <= z := by simpa [score, credit, good, ok] using le 1
    exact Std.le_trans low hz }
  { simpa [score] using le 0 }
  simpa [score] using le 2

theorem atMinCalls (hz : z <= cap) (hx : legal x) (ok : raw x 1 <= cap)
    (least : forall y, legal y -> raw y 1 <= cap -> raw x 0 <= raw y 0) :
    Strong legal (score z cap raw) x <->
    (forall y, legal y -> raw y 1 <= cap -> raw y 0 = raw x 0 ->
      raw y 2 <= raw x 2 -> y = x) := by
  rw [resourceTest hz hx ok]
  constructor
  { intro h y hy good eq
    exact h y hy good (by rw [eq]; exact Std.le_refl _) }
  intro h y hy good le
  exact h y hy good (Std.le_antisymm le (least y hy good))

theorem joint (hz : z <= cap) (ok : raw x 1 <= cap) :
    (forall y, legal y -> NoWorse (score z cap raw x) (score z cap raw y)) <->
    (forall y, legal y -> raw x 0 <= raw y 0 /\ raw x 2 <= raw y 2) := by
  constructor
  { intro h y hy
    exact And.intro (by simpa [score] using h y hy 0) (by simpa [score] using h y hy 2) }
  intro h y hy
  have err : credit z cap (raw x 1) <= credit z cap (raw y 1) := by
    unfold credit
    rw [if_pos ok]
    split
    { exact Std.le_refl _ }
    next bad => exact Std.le_trans hz (Std.not_lt.mp (fun lt => bad (Std.le_of_lt lt)))
  unfold NoWorse
  simp [Fin.forall_fin_succ, score, err, (h y hy).1, (h y hy).2]

-- The two trade choices exchange one unit of work for one unit of error.
theorem rawOnly : And (Strong (bounded 2) trade 1)
    (Not (Strong (bounded 2) (score 0 1 trade) 1)) := by
  refine And.intro (twoStrong 1) ?_
  intro h
  have eq := (resourceTest (by decide : (0 : Nat) <= 1) (x := (1 : Fin 2))
    (raw := trade) (legal := bounded 2) trivial (by decide)).mp h 0 trivial
    (by decide) (by decide) (by decide)
  exact (by decide : Not ((0 : Fin 2) = 1)) eq

#print axioms monotoneCredit
#print axioms rawStrict
#print axioms resourceTest
#print axioms atMinCalls
#print axioms joint
#print axioms rawOnly
end Equalize
