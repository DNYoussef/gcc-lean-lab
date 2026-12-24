import Std

namespace PriceValue

variable {X I : Type}

def Agrees (seen ok alt : X -> Prop) :=
  forall x, seen x -> (ok x <-> alt x)

def Minimum (cost : X -> Nat) (ok : X -> Prop) (m : Nat) :=
  (exists x, ok x /\ cost x = m) /\ forall x, ok x -> m <= cost x

def Knows (cost : X -> Nat) (ok seen : X -> Prop) (m : Nat) :=
  forall alt, Agrees seen ok alt -> Minimum cost alt m

def Certificate (cost : X -> Nat) (ok seen : X -> Prop) (m : Nat) :=
  (forall x, cost x < m -> seen x /\ Not (ok x)) /\
  (exists x, seen x /\ ok x /\ cost x = m)

theorem valueIff (cost : X -> Nat) (ok seen : X -> Prop) (m : Nat) :
    Knows cost ok seen m <-> Certificate cost ok seen m := by
  constructor
  . intro knows
    -- Unseen keys all pass in high and all fail in low.
    let high := fun x => seen x -> ok x
    let low := fun x => seen x /\ ok x
    have ah : Agrees seen ok high :=
      fun _ sx => Iff.intro (fun h _ => h) (fun h => h sx)
    have al : Agrees seen ok low :=
      fun _ sx => Iff.intro (fun h => And.intro sx h) And.right
    constructor
    . intro x lt
      have forbidden : Not (seen x -> ok x) :=
        fun h => Nat.not_le_of_gt lt ((knows high ah).2 x h)
      constructor
      . exact Classical.byContradiction (fun ns => forbidden (fun s => False.elim (ns s)))
      . exact fun hp => forbidden (fun _ => hp)
    . apply Exists.elim (knows low al).1
      intro x h
      exact Exists.intro x (And.intro h.1.1 (And.intro h.1.2 h.2))
  . intro cert alt a
    constructor
    . apply Exists.elim cert.2
      intro x h
      exact Exists.intro x (And.intro ((a x h.1).mp h.2.1) h.2.2)
    . intro x pass
      apply Nat.le_of_not_lt
      intro lt
      have h := cert.1 x lt
      exact h.2 ((a x h.1).mpr pass)

theorem together (cost : I -> X -> Nat) (ok seen : X -> Prop) (m : I -> Nat) :
    (forall alt, Agrees seen ok alt -> forall i, Minimum (cost i) alt (m i)) <->
    forall i, Certificate (cost i) ok seen (m i) := by
  constructor
  . exact fun h i => (valueIff _ _ _ _).mp (fun alt a => h alt a i)
  . exact fun h alt a i => (valueIff _ _ _ _).mpr (h i) alt a

theorem hiddenTie :
    Knows (fun _ : Bool => 7) (fun _ => True) (fun x => x = false) 7 /\
    (exists alt, Agrees (fun x : Bool => x = false) (fun _ => True) alt /\ Not (alt true)) := by
  constructor
  . apply (valueIff _ _ _ _).mpr
    exact And.intro (fun _ lt => False.elim (Nat.lt_irrefl 7 lt))
      (Exists.intro false (And.intro rfl (And.intro trivial rfl)))
  . exact Exists.intro (fun x => x = false)
      (And.intro (fun _ h => Iff.intro (fun _ => h) (fun _ => trivial)) (by decide))

#print axioms valueIff
#print axioms together
#print axioms hiddenTie

end PriceValue
