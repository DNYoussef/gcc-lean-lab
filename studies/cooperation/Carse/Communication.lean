import Carse.Channel
import Carse.CoalitionEvidence

/- Each message is an honest zero/one payoff comparison at a specified size,
   before errors. The parties know the same payoff model and slot labels.
   This is a recovery question. It makes no assumption of independent noise. -/
namespace Carse.Communication
open Carse.Channel Carse.Coalitions Finset
noncomputable section
abbrev Reserve := {r : Rat // 0 <= r}
def decision (r : Reserve) : Prop := passes r.val

variable {I : Type} [DecidableEq I] (s : Finset I) (size : I -> Nat)

def message (r : Reserve) (i : I) : Real :=
  if netGain (size i) r.val < 0 then 1 else 0

def useful (err : I -> Real) :=
  s.filter (fun i => size i = 3 /\ 2 * err i < 1)

def low : Reserve := Subtype.mk (1/2) (by norm_num)
def high : Reserve := Subtype.mk 1 (by norm_num)

theorem different : Ne (decision low) (decision high) := by
  intro same
  have yes : decision high := fun k lo hi => (allSizesDeterred k lo hi).1
  rw [<- same] at yes
  exact (not_lt_of_ge (le_of_lt hiddenCoalition.2.2.2.1)) (yes 3 (by norm_num) (by norm_num))

-- Only the three-peer question changes between these two worlds.
theorem recoveryBudget (err : I -> Real) (e t : Nat)
    (valid : forall i, 1 <= size i /\ size i <= 4)
    (positive : forall i, 0 <= err i) :
    Recovers (report s (message size) err e t) decision <->
    e + 2*t < (useful s size err).card := by
  rw [robust_iff s (message size) err e t decision positive]
  constructor
  . intro h
    apply lt_of_lt_of_le (h low high different)
    apply card_le_card
    intro i hi
    have hs := (mem_filter.mp hi).1
    have gap := (mem_filter.mp hi).2
    apply mem_filter.mpr
    refine And.intro hs ?_
    have range := valid i
    have casesI : size i = 1 \/ size i = 2 \/ size i = 3 \/ size i = 4 := by omega
    have hn := positive i
    rcases casesI with a | a | a | a <;>
      norm_num [message, a, low, high, netGain, deviation, success, stay] at gap <;>
      norm_num [a] <;> linarith
  intro h u v diff
  apply lt_of_lt_of_le h
  apply card_le_card
  intro i hi
  have hs := (mem_filter.mp hi).1
  have a := (mem_filter.mp hi).2.1
  have margin := (mem_filter.mp hi).2.2
  apply mem_filter.mpr
  refine And.intro hs ?_
  unfold decision at diff
  rw [oneQuestion u.val u.property, oneQuestion v.val v.property] at diff
  simp only [message, a]
  split_ifs with hu hv hv
  . exact (diff (propext (iff_of_true hu hv))).elim
  . simpa using margin
  . simpa using margin
  . exact (diff (propext (iff_of_false hu hv))).elim

-- The channel admits a report in every world under the stated error domain.
omit [DecidableEq I] in
theorem cleanReport (err : I -> Real) (e t : Nat) (positive : forall i, 0 <= err i)
    (u : Reserve) :
    report s (message size) err e t u ((EmptyCollection.emptyCollection : Finset I), message size u) := by
  refine And.intro (by simp) (Exists.intro (EmptyCollection.emptyCollection : Finset I) (And.intro (by simp) ?_))
  intro i _ _ _
  simpa using positive i

-- Threshold the received values once. No search over possible worlds.
def yesSlots (err : I -> Real) (r : Prod (Finset I) (I -> Real)) :=
  ((useful s size err) \ r.1).filter (fun i => 1 < 2*r.2 i)

theorem countDecoder (err : I -> Real) (e t : Nat)
    (_positive : forall i, 0 <= err i)
    (budget : e + 2*t < (useful s size err).card) (u : Reserve)
    (r : Prod (Finset I) (I -> Real)) (ok : report s (message size) err e t u r) :
    decision u <-> t < (yesSlots s size err r).card := by
  have erased := ok.1
  cases ok.2
  rename_i B bad
  have bound := bad.1
  rw [decision, oneQuestion _ u.property]
  constructor
  . intro pass
    have subset : Subset (useful s size err) (Union.union (Union.union r.1 B) (yesSlots s size err r)) := by
      intro i hi
      by_cases ex : Membership.mem (Union.union r.1 B) i
      . exact mem_union.mpr (Or.inl ex)
      simp only [mem_union, not_or] at ex
      have a := mem_filter.mp hi
      have fit := bad.2 i a.1 ex.1 ex.2
      simp only [message, a.2.1, if_pos pass] at fit
      exact mem_union.mpr (Or.inr (mem_filter.mpr (And.intro
        (mem_sdiff.mpr (And.intro hi ex.1)) (by linarith [(abs_le.mp fit).1, a.2.2]))))
    have c := card_le_card subset
    have d := card_union_le (Union.union r.1 B) (yesSlots s size err r)
    have f := card_union_le r.1 B
    omega
  intro many
  by_contra fail
  have subset : Subset (yesSlots s size err r) B := by
    intro i hi
    by_contra outside
    have a := mem_filter.mp hi
    have b := mem_sdiff.mp a.1
    have k := mem_filter.mp b.1
    have fit := bad.2 i k.1 b.2 outside
    simp only [message, k.2.1, if_neg fail] at fit
    linarith [(abs_le.mp fit).2, a.2, k.2.2]
  exact (not_lt_of_ge (le_trans (card_le_card subset) bound)) many

-- A receiver may need a permissible action, even if it cannot reconstruct
-- the sender's state. Choose one action common to every compatible world.
variable {W R A : Type}
theorem commonAction (can : W -> R -> Prop) (allowed : W -> A -> Prop) :
    (exists act : R -> A, forall w r, can w r -> allowed w (act r)) <->
    forall r, exists a, forall w, can w r -> allowed w a := by
  constructor
  . rintro h r
    cases h with
    | intro act good => exact Exists.intro (act r) (fun w => good w r)
  intro h
  exact Exists.intro (fun r => Classical.choose (h r))
    (fun w r => Classical.choose_spec (h r) w)

-- Each sender uses a consistent, but possibly reversed, yes/no convention.
-- No number of repetitions pins down which convention was used.
def transcript (w : Prod Bool Bool) (_ : Nat) := xor w.1 w.2

theorem repetitionFails : Not (Determines transcript Prod.fst) :=
  lostDistinction (x := (false,false)) (y := (true,true)) rfl Bool.false_ne_true

-- A shared example of how the sender represents false removes the ambiguity.
theorem anchorWorks : Determines
    (fun w : Prod Bool Bool => (transcript w 0, transcript (false,w.2) 0)) Prod.fst := by
  intro x y same
  cases x with
  | mk a b =>
    cases y with
    | mk c d =>
      cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction

-- A common option can exist even when exact prediction fails.
inductive Reply where
  | accept | decline | clarify
  deriving DecidableEq

def acceptable (w : Prod Bool Bool) (a : Reply) : Prop :=
  a = .clarify \/ a = (if w.1 then .accept else .decline)

theorem onlyCommonReply (a : Reply) :
    (forall w, transcript w = transcript (false,false) -> acceptable w a) <->
    a = .clarify := by
  constructor
  . intro h
    have left := h (false,false) rfl
    have right := h (true,true) rfl
    simp [acceptable] at left right
    grind
  . exact fun eq _ _ => Or.inl eq

end
end Carse.Communication
