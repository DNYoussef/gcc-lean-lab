import Discovery.Faults
import Mathlib.Tactic.Linarith

/-! Additive error with one shared erasure mask and a separate
outlier budget for each explanation. Tolerances may vanish. -/
set_option autoImplicit false
noncomputable section
namespace Discovery.Additive
open Finset
universe u
variable {I : Type u} [DecidableEq I]

def separated (s : Finset I) (x z err : I -> Real) :=
  s.filter (fun i => 2 * err i < abs (x i - z i))

def fits (s erased bad : Finset I) (x y err : I -> Real) : Prop :=
  forall i, Membership.mem s i -> Not (Membership.mem erased i) ->
    Not (Membership.mem bad i) -> abs (y i - x i) <= err i

def ambiguous (s : Finset I) (x z err : I -> Real) (e t : Nat) : Prop :=
  exists E B C : Finset I, E.card <= e /\ B.card <= t /\ C.card <= t /\
    exists y : I -> Real, fits s E B x y err /\ fits s E C z y err

/-- The midpoint works wherever the two closed error intervals meet.
Exactly the remaining positions must fit in the three exception sets. -/
theorem threshold (s : Finset I) (x z err : I -> Real) (e t : Nat)
    (h : forall i, 0 <= err i) :
    ambiguous s x z err e t <-> (separated s x z err).card <= e + 2*t := by
  constructor
  . intro a
    cases a; rename_i E a
    cases a; rename_i B a
    cases a; rename_i C a
    cases a.2.2.2; rename_i y good
    have sub : Subset (separated s x z err) (Union.union E (Union.union B C)) := by
      intro i hi
      have hs := (mem_filter.mp hi).1
      by_contra miss
      simp only [mem_union, not_or] at miss
      have u := abs_le.mp (good.1 i hs miss.1 miss.2.1)
      have v := abs_le.mp (good.2 i hs miss.1 miss.2.2)
      apply not_le_of_gt (mem_filter.mp hi).2
      rw [abs_le]
      constructor <;> linarith
    have := card_le_card sub
    have := card_union_le E (Union.union B C)
    have := card_union_le B C
    omega
  . intro small
    cases split_budget small; rename_i E a
    cases a; rename_i B a
    cases a; rename_i C a
    let y := fun i => if Membership.mem B i then z i else
      if Membership.mem C i then x i else (x i + z i) / 2
    refine Exists.intro E (Exists.intro B (Exists.intro C
      (And.intro a.1 (And.intro a.2.1 (And.intro a.2.2.1 (Exists.intro y ?_))))))
    have close : forall i, Membership.mem s i -> Not (Membership.mem E i) ->
        Not (Membership.mem B i) -> Not (Membership.mem C i) ->
        abs (x i - z i) <= 2 * err i := by
      intro i hs he hb hc
      apply le_of_not_gt
      intro gap
      exact ((a.2.2.2 i (mem_filter.mpr (And.intro hs gap))).resolve_left he).elim hb hc
    constructor
    . intro i hs he hb
      dsimp only [y]
      rw [if_neg hb]
      by_cases hc : Membership.mem C i
      . rw [if_pos hc, sub_self, abs_zero]
        exact h i
      rw [if_neg hc, abs_le]
      have := abs_le.mp (close i hs he hb hc)
      constructor <;> linarith
    . intro i hs he hc
      dsimp only [y]
      by_cases hb : Membership.mem B i
      . rw [if_pos hb, sub_self, abs_zero]
        exact h i
      rw [if_neg hb, if_neg hc, abs_le]
      have := abs_le.mp (close i hs he hb hc)
      constructor <;> linarith

/-- Equivalent form for protocols that return an exceptional set. -/
theorem outside {s : Finset I} {x z err : I -> Real} {e t : Nat}
    (h : forall i, 0 <= err i) :
    ambiguous s x z err e t <-> Exists fun d : Finset I =>
      d.card <= e + 2*t /\ forall i, Membership.mem (s \ d) i ->
        abs (x i-z i) <= 2*err i := by
  rw [threshold s x z err e t h]
  constructor
  . intro small
    refine Exists.intro (separated s x z err) (And.intro small ?_)
    intro i hi
    have k := mem_sdiff.mp hi
    exact le_of_not_gt (fun gap => k.2 (mem_filter.mpr (And.intro k.1 gap)))
  intro witness
  cases witness; rename_i d hd
  apply le_trans _ hd.1
  apply card_le_card
  intro i hi
  have k := mem_filter.mp hi
  by_contra miss
  exact not_le_of_gt k.2 (hd.2 i (mem_sdiff.mpr (And.intro k.1 miss)))

end Discovery.Additive
