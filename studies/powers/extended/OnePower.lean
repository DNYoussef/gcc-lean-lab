import AllCounts
import PhysicalBoth

set_option autoImplicit false

namespace OnePower
noncomputable section

-- B109Physical.straight proves the transformed slope on the positive branch.
def slope (_ : Real) : Real := 1/5
def step : Real := 3/2 - 1
def stage : Real := 1 + step / 2 * slope 1
def finish : Real := 1 + step * slope stage
def decode : Real := finish ^ ((5:Real)/8)

theorem midpoint : 0 < stage /\ 0 < finish /\ decode = TimePowers.exactY := by
  have e : finish = 11/10 := by norm_num [finish, step, slope]
  refine And.intro (by norm_num [stage, step, slope]) (And.intro ?_ ?_)
  next => rw [e]; norm_num
  next => rw [decode, e]; rfl

theorem endpoint {y : Real -> Real} (sol : Both.Solution y) : decode = y (3/2) := by
  rw [B109Physical.endpoint y sol.1 sol.2.1 sol.2.2.1 sol.2.2.2]
  exact midpoint.2.2

-- none is the one extra setting. Each some i keeps its old identity.
abbrev Choice := Option Nat
abbrev Bill := Choice -> Prod Nat Nat
def accepted (other : Nat -> Prop) : Choice -> Prop
  | none => 1000000 * |decode - TimePowers.exactY| <= TimePowers.exactY
  | some i => AllCounts.accepted other i

def reduced : Bill
  | none => (2 + 2 + 5, 2)
  | some i => EveryCount.reduced i

def literal : Bill
  | none => (5 + 44, 9)
  | some i => EveryCount.literal i

theorem passes (other : Nat -> Prop) : accepted other none := by
  have pos := Both.existsSolution.2.2.1 (3/2) (by norm_num) le_rfl
  rw [Both.reference Both.existsSolution] at pos
  change 1000000 * |decode - TimePowers.exactY| <= TimePowers.exactY
  rw [midpoint.2.2, sub_self, abs_zero, mul_zero]
  exact pos.le

def Dominates (f : Bill) (i j : Choice) : Prop :=
  (f i).1 <= (f j).1 /\ (f i).2 <= (f j).2 /\
    ((f i).1 < (f j).1 \/ (f i).2 < (f j).2)

def Front (f : Bill) (other : Nat -> Prop) (j : Choice) : Prop :=
  accepted other j /\ forall i, accepted other i -> Not (Dominates f i j)

def Strict (f : Bill) (other : Nat -> Prop) (j : Choice) : Prop :=
  accepted other j /\ forall i, accepted other i -> Ne i j ->
    (f j).1 < (f i).1 \/ (f j).2 < (f i).2

variable (other : Nat -> Prop)

-- Bounds for every old passer, even outside the 72 classified rows.
private theorem bounds (i : Nat) (h : AllCounts.accepted other i) :
    9 < (EveryCount.reduced i).1 /\ 2 <= (EveryCount.reduced i).2 /\
    (i = 455 \/ 225 < (EveryCount.literal i).1 \/ 0 < (EveryCount.literal i).2) := by
  rcases EveryCount.rest (AllCounts.classify other) i h with (rfl | rfl) | d
  next => decide
  next => decide
  obtain dr := d.1
  obtain dl := d.2
  unfold EveryCount.Covered EveryCount.Dom at dr dl
  rw [EveryCount.bills.1, EveryCount.bills.2.1] at dr
  rw [EveryCount.bills.2.2.1, EveryCount.bills.2.2.2] at dl
  dsimp only at dr dl
  omega

private theorem pareto {f : Bill} {j : Choice} (h : Strict f other j) : Front f other j := by
  refine And.intro h.1 ?_
  intro i hi d
  by_cases e : i = j
  next =>
    subst i
    exact d.2.2.elim (lt_irrefl _) (lt_irrefl _)
  exact (h.2 i hi e).elim (not_lt.mpr d.1) (not_lt.mpr d.2.1)

private theorem newStrict : Strict reduced other none := by
  refine And.intro (passes other) ?_
  intro i hi ne
  cases i
  next => exact False.elim (ne rfl)
  next i => exact Or.inl (bounds other i hi).1

private theorem fiveStrict : Strict literal other (some 455) := by
  refine And.intro (EveryCount.acceptGoals (AllCounts.classify other)).2 ?_
  intro i hi ne
  cases i
  next => decide
  next i =>
    exact (bounds other i hi).2.2.resolve_left (fun e => ne (congrArg some e))

-- The literal bill of the new setting is exactly the old square bill.
private theorem project (i : Choice) :
    accepted other i <-> AllCounts.accepted other (i.getD 57) := by
  cases i
  next => exact iff_of_true (passes other) (EveryCount.acceptGoals (AllCounts.classify other)).1
  next => rfl

private theorem bill (i : Choice) : literal i = EveryCount.literal (i.getD 57) := by
  cases i
  next => exact EveryCount.bills.2.2.1.symm
  next => rfl

private theorem literalFront (j : Choice) :
    Front literal other j <-> j = none \/ j = some 57 \/ j = some 455 := by
  have lift : Front literal other j <->
      EveryCount.Front EveryCount.literal (AllCounts.accepted other) (j.getD 57) := by
    constructor
    next =>
      intro h
      refine And.intro ((project other j).mp h.1) ?_
      intro i hi
      have nd := h.2 (some i) hi
      unfold Dominates at nd
      rw [bill j] at nd
      exact nd
    next =>
      intro h
      refine And.intro ((project other j).mpr h.1) ?_
      intro i hi
      unfold Dominates
      rw [bill i, bill j]
      exact h.2 _ ((project other i).mp hi)
  rw [lift, (AllCounts.frontiers other (j.getD 57)).2]
  cases j <;> simp

theorem frontiers (j : Choice) :
    (Front reduced other j <-> j = none) /\
    (Front literal other j <-> j = none \/ j = some 57 \/ j = some 455) := by
  refine And.intro ?_ (literalFront other j)
  constructor
  next =>
    intro h
    cases j
    next => rfl
    next i =>
      have b := bounds other i h.1
      exact False.elim (h.2 none (passes other)
        (And.intro b.1.le (And.intro b.2.1 (Or.inl b.1))))
  next => intro e; subst j; exact pareto other (newStrict other)

theorem strictMoves (j : Choice) :
    (Strict reduced other j <-> j = none) /\
    (Strict literal other j <-> j = some 455) := by
  constructor
  next =>
    constructor
    next => exact fun h => (frontiers other j).1.mp (pareto other h)
    next => intro e; subst j; exact newStrict other
  constructor
  next =>
    intro h
    rcases (literalFront other j).mp (pareto other h) with rfl | rfl | e
    next =>
      have square := (EveryCount.acceptGoals (AllCounts.classify other)).1
      have loss := h.2 (some 57) square (by decide)
      exact False.elim ((by decide : Not ((literal none).1 < (literal (some 57)).1 \/
        (literal none).2 < (literal (some 57)).2)) loss)
    next =>
      have loss := h.2 none (passes other) (by decide)
      exact False.elim ((by decide : Not ((literal (some 57)).1 < (literal none).1 \/
        (literal (some 57)).2 < (literal none).2)) loss)
    next => exact e
  next => intro e; subst j; exact fiveStrict other
end
end OnePower

#print axioms OnePower.midpoint
#print axioms OnePower.endpoint
#print axioms OnePower.passes
#print axioms OnePower.frontiers
#print axioms OnePower.strictMoves
