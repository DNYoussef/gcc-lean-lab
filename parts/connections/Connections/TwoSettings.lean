import Std

/-! Two settings under exact ordered levels, plus a three-setting contrast. -/
namespace Connections.TwoSettings

structure Card where
  error : Nat
  work : Nat
  size : Nat
deriving DecidableEq

/-- An absent row or a cap miss gives none. Apply the cap before flooring. -/
def score (floor cap w s : Nat) : Option Nat -> Option Card
  | none => none
  | some e => if e <= cap then some (Card.mk (max floor e) w s) else none

/-- With two rows a normalized column is one for a strict loss, zero otherwise. -/
def loss (x y : Nat) := if y < x then 1 else 0

def worst (a b : Card) :=
  max (loss a.error b.error) (max (loss a.work b.work) (loss a.size b.size))

def total (a b : Card) :=
  loss a.error b.error + loss a.work b.work + loss a.size b.size

def Fallback (a b : Card) :=
  a.work < b.work \/ (a.work = b.work /\
    (a.size < b.size \/ (a.size = b.size /\ a.error <= b.error)))

/-- Weak lexicographic order permits either identity on a complete tie. -/
def Preferred (a b : Card) :=
  worst a b < worst b a \/ (worst a b = worst b a /\
    (total a b < total b a \/ (total a b = total b a /\ Fallback a b)))

def Dominates (a b : Card) :=
  a.error <= b.error /\ a.work <= b.work /\ a.size <= b.size /\
  (a.error < b.error \/ a.work < b.work \/ a.size < b.size)

private theorem binary (a b : Card) :
    (worst a b = 0 /\ total a b = 0) \/ (worst a b = 1 /\ 0 < total a b) := by
  unfold worst total loss
  repeat' first | omega | split

/-- On two rows the worst column adds no distinction beyond the loss count. -/
theorem countRule (a b : Card) :
    Preferred a b <-> total a b < total b a \/ (total a b = total b a /\ Fallback a b) := by
  unfold Preferred
  have hab := binary a b
  have hba := binary b a
  unfold Fallback
  constructor <;> intro h <;> omega

/-- Dropping the dominated row before comparison leaves the same winner. -/
theorem frontier (a b : Card) (h : Dominates a b) :
    Preferred a b /\ Not (Preferred b a) := by
  rw [countRule, countRule]
  unfold Dominates at h
  unfold total loss
  repeat' first | omega | split

theorem tied (a b : Card) : Preferred a b /\ Preferred b a <-> a = b := by
  constructor
  . intro h
    cases a
    cases b
    simp only [Card.mk.injEq]
    simp only [Preferred, Fallback] at h
    omega
  . intro e
    subst b
    simp [Preferred, Fallback]

/-- Test in both directions for the full list of winners. -/
def Chosen : Option Card -> Option Card -> Prop
  | none, _ => False
  | some _, none => True
  | some a, some b => Preferred a b

theorem abstain (a b : Option Card) :
    Not (Chosen a b) /\ Not (Chosen b a) <-> a = none /\ b = none := by
  cases a <;> cases b <;> simp [Chosen, Preferred, Fallback] <;> omega

private theorem monotoneError (a : Card) (w s l h : Nat) (rise : l <= h) :
    (Preferred a (Card.mk l w s) -> Preferred a (Card.mk h w s)) /\
    (Preferred (Card.mk h w s) a -> Preferred (Card.mk l w s) a) := by
  have p : loss a.error h <= loss a.error l := by
    unfold loss
    split <;> split <;> omega
  have q : loss l a.error <= loss h a.error := by
    unfold loss
    split <;> split <;> omega
  simp only [countRule, total, Fallback]
  omega

/-- A is a passing card, already floored. It always wins iff it wins or ties at B's floor. -/
theorem one (a : Card) (floor cap w s : Nat)
    (_scored : exists e, score floor cap a.work a.size e = some a) :
    (forall e, Chosen (some a) (score floor cap w s e)) <->
      Preferred a (Card.mk floor w s) := by
  constructor
  . intro all
    simpa [score, Chosen] using all (some 0)
  . intro h e
    cases e with
    | none => trivial
    | some x =>
      simp only [score]
      split
      . exact (monotoneError a w s floor (max floor x) (Nat.le_max_left _ _)).1 h
      . trivial

/-- A is a passing card, already floored. It always wins alone iff it strictly wins the floor test. -/
theorem alone (a : Card) (floor cap w s : Nat)
    (scored : exists e, score floor cap a.work a.size e = some a) :
    (forall e, Chosen (some a) (score floor cap w s e) /\
      Not (Chosen (score floor cap w s e) (some a))) <->
      Preferred a (Card.mk floor w s) /\ Not (Preferred (Card.mk floor w s) a) := by
  constructor
  . intro all
    simpa [score, Chosen] using all (some 0)
  . intro h e
    refine And.intro ((one a floor cap w s scored).mpr h.1 e) ?_
    cases e with
    | none => exact id
    | some x =>
      simp only [score]
      split
      . exact fun win => h.2 ((monotoneError a w s floor (max floor x)
          (Nat.le_max_left _ _)).2 win)
      . exact id

namespace Three

/-- Already logged work 0, 1, 2 represents raw work 1, 2, 4.
All three scored errors are at the floor, translated to level zero. -/
def a : Card := Card.mk 0 0 3
def b : Card := Card.mk 0 1 2
def c : Card := Card.mk 0 2 1

def scale (x y z : Nat) : Rat :=
  let lo := min x (min y z)
  let hi := max x (max y z)
  if hi = lo then 0 else ((x - lo : Nat) : Rat) / ((hi - lo : Nat) : Rat)

def largest (x y z : Card) : Rat :=
  max (scale x.error y.error z.error)
    (max (scale x.work y.work z.work) (scale x.size y.size z.size))

/-- All three rows survive the frontier filter. -/
theorem tradeoffs :
    Not (Dominates a b) /\ Not (Dominates b a) /\
    Not (Dominates a c) /\ Not (Dominates c a) /\
    Not (Dominates b c) /\ Not (Dominates c b) := by
  unfold Dominates
  decide

/-- A wins without C. With C, B wins strictly on worst loss alone. -/
theorem switch :
    Preferred a b /\ Not (Preferred b a) /\
    Preferred a c /\ Not (Preferred c a) /\
    largest a b c = 1 /\ largest b a c = 1/2 /\ largest c a b = 1 /\
    largest b a c < largest a b c /\ largest b a c < largest c a b := by
  unfold Preferred Fallback
  decide +kernel

end Three

end Connections.TwoSettings
