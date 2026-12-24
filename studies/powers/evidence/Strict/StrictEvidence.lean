import Std

namespace StrictEvidence

-- A is the fixed menu of valid settings. Smaller coordinates are better.
structure Menu (A : Type) where
  work : A -> Nat
  size : A -> Nat
  key : A
  known : Nat
  observed : A -> Prop
  value : A -> Nat

inductive Mode where
  | exactValue
  | comparison

variable {A : Type} (m : Menu A)

def Rival (y : A) : Prop :=
  Ne y m.key /\ m.work y <= m.work m.key /\ m.size y <= m.size m.key

-- Use propositional inequality rather than a decidable equality on A.
def Strict (e : A -> Nat) : Prop :=
  forall y, Ne y m.key ->
    m.work m.key < m.work y \/ m.size m.key < m.size y \/ e m.key < e y

-- The comparison bit is relative to the known error, not an external tolerance.
def Matches (mode : Mode) (v w : Nat) : Prop :=
  match mode with
  | .exactValue => w = v
  | .comparison => (m.known < w <-> m.known < v)

def Completion (mode : Mode) (e : A -> Nat) : Prop :=
  e m.key = m.known /\
    forall y, Ne y m.key -> m.observed y -> Matches m mode (m.value y) (e y)

def Secured (mode : Mode) : Prop := forall e, Completion m mode e -> Strict m e
def Refuted (mode : Mode) : Prop := forall e, Completion m mode e -> Not (Strict m e)

def Covered : Prop :=
  forall y, Rival m y -> m.observed y /\ m.known < m.value y
def Obstruction : Prop :=
  exists y, Rival m y /\ m.observed y /\ m.value y <= m.known

theorem test (e : A -> Nat) :
    Strict m e <-> forall y, Rival m y -> e m.key < e y := by
  constructor
  next =>
    intro h y r
    have loss := h y r.1
    have hw := r.2.1
    have hs := r.2.2
    omega
  next =>
    intro h y ne
    by_cases w : m.work y <= m.work m.key
    next =>
      by_cases s : m.size y <= m.size m.key
      next => exact Or.inr (Or.inr (h y (And.intro ne (And.intro w s))))
      next => exact Or.inr (Or.inl (Nat.lt_of_not_ge s))
    next => exact Or.inl (Nat.lt_of_not_ge w)

variable (mode : Mode)
theorem observedBit {e : A -> Nat} (h : Completion m mode e) {y : A}
    (r : Rival m y) (seen : m.observed y) :
    e m.key < e y <-> m.known < m.value y := by
  rw [h.1]
  have val := h.2 y r.1 seen
  cases mode with
  | comparison => exact val
  | exactValue =>
    change e y = m.value y at val
    rw [val]

-- Fill every unmeasured alternative with the same error. Nothing forces
-- a relation among the unknown values. The key is always supplied separately.
noncomputable def fill (n : Nat) (y : A) : Nat := by
  classical
  exact if y = m.key then m.known else if m.observed y then m.value y else n

theorem filled (n : Nat) : Completion m mode (fill m n) := by
  classical
  constructor
  next => simp [fill]
  next =>
    intro y ne seen
    cases mode <;> simp [Matches, fill, ne, seen]

theorem securedIff : Secured m mode <-> Covered m := by
  classical
  constructor
  next =>
    intro proof y r
    have c := filled m mode m.known
    have lt := (test m _).mp (proof _ c) y r
    have seen : m.observed y := by
      apply Classical.byContradiction
      intro hidden
      rw [c.1] at lt
      simp [fill, r.1, hidden] at lt
    exact And.intro seen ((observedBit m mode c r seen).mp lt)
  next =>
    intro cover e c
    apply (test m e).mpr
    intro y r
    exact (observedBit m mode c r (cover y r).1).mpr (cover y r).2

theorem refutedIff : Refuted m mode <-> Obstruction m := by
  classical
  constructor
  next =>
    intro proof
    apply Classical.byContradiction
    intro none
    have c := filled m mode (m.known + 1)
    apply proof _ c
    apply (test m _).mpr
    intro y r
    by_cases seen : m.observed y
    next =>
      apply (observedBit m mode c r seen).mpr
      exact Nat.lt_of_not_ge (fun le =>
        none (Exists.intro y (And.intro r (And.intro seen le))))
    next =>
      rw [c.1]
      simp [fill, r.1, seen]
  next =>
    intro witness e c win
    apply Exists.elim witness
    intro y h
    have lt := (observedBit m mode c h.1 h.2.1).mp ((test m e).mp win y h.1)
    exact Nat.not_lt_of_ge h.2.2 lt

theorem undecided (none : Not (Obstruction m))
    (gap : exists y, Rival m y /\ Not (m.observed y)) :
    (exists e, Completion m mode e /\ Strict m e) /\
    (exists e, Completion m mode e /\ Not (Strict m e)) := by
  classical
  constructor
  next =>
    apply Classical.byContradiction
    intro impossible
    apply none
    apply (refutedIff m mode).mp
    intro e c win
    exact impossible (Exists.intro e (And.intro c win))
  next =>
    apply Classical.byContradiction
    intro impossible
    have proof : Secured m mode := by
      intro e c
      exact Classical.byContradiction (fun fail =>
        impossible (Exists.intro e (And.intro c fail)))
    apply Exists.elim gap
    intro y h
    exact h.2 ((securedIff m mode).mp proof y h.1).1

-- A fixed tolerance of one gives identical pass bits in these two worlds.
def toy : Menu Bool :=
  { work := fun _ => 1, size := fun _ => 1, key := false, known := 0,
    observed := fun _ => False, value := fun _ => 0 }

def higher (x : Bool) : Nat := if x then 1 else 0
def tied (_ : Bool) : Nat := 0

theorem passBitsInsufficient :
    higher toy.key = tied toy.key /\
    (forall x, higher x <= 1 <-> tied x <= 1) /\
    Strict toy higher /\ Not (Strict toy tied) := by
  refine And.intro rfl (And.intro ?_ (And.intro ?_ ?_))
  next => intro x; cases x <;> decide
  next =>
    intro y ne
    cases y
    next => exact False.elim (ne rfl)
    next => exact Or.inr (Or.inr (by decide))
  next =>
    intro win
    have fails := win true (by decide)
    simp [toy, tied] at fails

#print axioms passBitsInsufficient
#print axioms test
#print axioms observedBit
#print axioms filled
#print axioms securedIff
#print axioms refutedIff
#print axioms undecided
end StrictEvidence
