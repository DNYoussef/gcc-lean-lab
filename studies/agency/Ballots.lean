import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Image

set_option autoImplicit false
namespace Ballots
open Finset

inductive Choice where
  | yes | no | abstain
  deriving DecidableEq

-- One authenticated instruction per citizen after resolving any edits.
inductive Instruction where
  | busy | neutral
  | direct (mark : Choice) (arrival : Nat)

def personal (close : Nat) : Instruction -> Option Choice
  | .busy | .neutral => none
  | .direct v t => if t <= close then some v else none

def castVote (close : Nat) (cmd : Instruction) (twin : Choice) : Choice :=
  (personal close cmd).getD twin

theorem overrideWins (close t : Nat) (v twin : Choice) (h : t <= close) :
    castVote close (.direct v t) twin = v := by
  simp [castVote, personal, h]

theorem explicitAbstention (close t : Nat) (twin : Choice) (h : t <= close) :
    castVote close (.direct .abstain t) twin = .abstain :=
  overrideWins close t _ twin h

theorem missed (close t : Nat) (v twin : Choice) (h : close < t) :
    castVote close (.direct v t) twin = twin := by
  simp [castVote, personal, not_le.mpr h]

-- A message carries a canonical origin. Here every validated origin is
-- evidence for the proposal. Conflicting claims require a different rule.
def recommend (need : Nat) (messages : List Nat) : Choice :=
  if need <= messages.toFinset.card then .yes else .no

theorem replay (need root : Nat) (messages : List Nat)
    (seen : Membership.mem messages root) :
    recommend need (root :: messages) = recommend need messages := by
  simp [recommend, insert_eq_of_mem (List.mem_toFinset.mpr seen)]

theorem fresh (need root : Nat) (messages : List Nat)
    (unseen : Not (Membership.mem messages root))
    (oneShort : messages.toFinset.card + 1 = need) :
    recommend need messages = .no /\ recommend need (root :: messages) = .yes := by
  have hn : Not (Membership.mem messages.toFinset root) := by simpa using unseen
  subst need
  simp [recommend, card_insert_of_notMem hn]

-- Capacity is charged before duplicate removal.
theorem congestion :
    recommend 2 ([0, 1].take 2) = .yes /\
    recommend 2 ([0, 0, 1].take 2) = .no := by decide

variable {I D : Type}

def tally (people : Finset I) (votes : I -> Choice) : Finset I :=
  people.filter (fun i => votes i = .yes)

theorem onePerCitizen (people : Finset I) (votes : I -> Choice) :
    (tally people votes).card <= people.card :=
  card_le_card (filter_subset _ _)

theorem directMembership (people : Finset I) (i : I) (listed : Membership.mem people i)
    (close t : Nat) (cmd : I -> Instruction) (twin : I -> Choice) (v : Choice)
    (hi : cmd i = .direct v t) (h : t <= close) :
    Membership.mem (tally people (fun j => castVote close (cmd j) (twin j))) i <->
      v = .yes := by
  simp [tally, listed, hi, overrideWins close t v _ h]

-- A direct timely vote depends on no twin service. The model takes the
-- sealed direct record as authoritative, including its arrival time.
def roots (close : Nat) (cmd : Instruction) (services : Finset D) : Finset D :=
  if (personal close cmd).isSome then {} else services

theorem directFixed (close t : Nat) (v : Choice) (services : Finset D)
    (h : t <= close) : roots close (.direct v t) services = {} := by
  simp [roots, personal, h]

variable [DecidableEq I] [DecidableEq D]

def hits (people : Finset I) (uses : I -> Finset D) (bad : Finset D) : Finset I :=
  people.filter (fun i => Not (Disjoint (uses i) bad))

-- A fault can replace the intended marks of any subset of the exposed
-- seats arbitrarily. Unexposed affirmative membership must be unchanged.
def compatible (people observed affected intended : Finset I) : Prop :=
  HasSubset.Subset intended people /\
  intended \ affected = observed \ affected

def forced (people observed : Finset I) (uses : I -> Finset D)
    (budget : Nat) (test : Nat -> Prop) : Prop :=
  forall bad : Finset D, bad.card <= budget -> forall intended,
    compatible people observed (hits people uses bad) intended -> test intended.card

theorem lower (people observed : Finset I) (uses : I -> Finset D)
    (budget quota : Nat) (valid : HasSubset.Subset observed people) :
    forced people observed uses budget (fun n => quota <= n) <->
    forall bad : Finset D, bad.card <= budget ->
      quota <= (observed \ hits people uses bad).card := by
  constructor
  . intro h bad hb
    apply h bad hb
    exact And.intro (fun _ hi => valid (mem_sdiff.mp hi).1) (by ext; simp)
  . intro h bad hb intended ok
    apply le_trans (h bad hb)
    rw [<- ok.2]
    exact card_le_card sdiff_subset

theorem upper (people observed : Finset I) (uses : I -> Finset D)
    (budget quota : Nat) (valid : HasSubset.Subset observed people) :
    forced people observed uses budget (fun n => n < quota) <->
    forall bad : Finset D, bad.card <= budget ->
      (Union.union observed (hits people uses bad)).card < quota := by
  constructor
  . intro h bad hb
    apply h bad hb
    refine And.intro (union_subset valid (filter_subset _ _)) ?_
    ext i
    simp only [mem_sdiff, mem_union]
    tauto
  . intro h bad hb intended ok
    apply lt_of_le_of_lt _ (h bad hb)
    apply card_le_card
    intro i hi
    by_cases hit : Membership.mem (hits people uses bad) i
    . exact mem_union_right _ hit
    have yes := mem_sdiff.mpr (And.intro hi hit)
    rw [ok.2] at yes
    exact mem_union_left _ (mem_sdiff.mp yes).1

-- A single reported election can have two compatible underlying outcomes.
-- No decision based only on this report can match both in that case.
theorem ambiguity (people observed : Finset I) (uses : I -> Finset D)
    (budget quota : Nat) :
    (Not (forced people observed uses budget (fun n => quota <= n)) /\
     Not (forced people observed uses budget (fun n => n < quota))) <->
    (exists bad : Finset D, bad.card <= budget /\
      exists intended, compatible people observed (hits people uses bad) intended /\
        intended.card < quota) /\
    (exists bad : Finset D, bad.card <= budget /\
      exists intended, compatible people observed (hits people uses bad) intended /\
        quota <= intended.card) := by
  classical
  simp only [forced, not_forall, exists_prop, not_le, not_lt]

-- Concrete election. Two direct yes votes, two delegated yes votes,
-- one direct abstention. Only the assignment of the twins changes.
def roll : Finset Nat := {0, 1, 2, 3, 4}

def instruction : Nat -> Instruction
  | 0 | 1 => .direct .yes 5
  | 2 => .busy
  | 3 => .neutral
  | _ => .direct .abstain 4

def reported : Finset Nat :=
  tally roll (fun i => castVote 5 (instruction i) (recommend 2 [0, 1]))

def service (shared : Bool) (i : Nat) : Finset Bool :=
  roots 5 (instruction i) {shared || (i == 2)}

theorem splitApproves :
    forced roll reported (service false) 1 (fun n => 3 <= n) := by
  apply (lower _ _ _ _ _ (by decide)).mpr
  intro bad hb
  have single : bad = {} \/ bad = {false} \/ bad = {true} := by
    apply Exists.elim (card_le_one_iff_subset_singleton.mp hb)
    intro a h
    by_cases ha : Membership.mem bad a
    . have he : bad = {a} := Finset.Subset.antisymm h (singleton_subset_iff.mpr ha)
      cases a
      . exact Or.inr (Or.inl he)
      . exact Or.inr (Or.inr he)
    . left
      exact eq_empty_iff_forall_notMem.mpr (fun b h' =>
        ha (by rwa [<- mem_singleton.mp (h h')]))
  rcases single with e | e | e <;> rw [e] <;> decide

theorem sharedAmbiguous :
    Not (forced roll reported (service true) 1 (fun n => 3 <= n)) /\
    Not (forced roll reported (service true) 1 (fun n => n < 3)) := by
  constructor
  . intro h
    exact (by decide : Not (3 <= ({0, 1} : Finset Nat).card))
      (h {true} (by decide) {0, 1} (by unfold compatible; decide))
  . intro h
    exact (by decide : Not (reported.card < 3))
      (h {} (by decide) reported (by unfold compatible; decide))

end Ballots
