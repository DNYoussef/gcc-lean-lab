import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/- Adapted from gcc-lean-lab dd86f67, Apache-2.0. Extracted the budget split,
additive threshold, decoder equivalence and report criterion. See NOTICE. -/
namespace Carse.Channel
open Finset
variable {I : Type} [DecidableEq I]

theorem split_budget {e t : Nat} {d : Finset I} (hd : d.card <= e + 2*t) :
    exists E B C : Finset I, E.card <= e /\ B.card <= t /\ C.card <= t /\
      forall i, Membership.mem d i -> Membership.mem E i \/ Membership.mem B i \/ Membership.mem C i := by
  cases exists_subset_card_eq (min_le_right e d.card)
  rename_i E he
  cases exists_subset_card_eq (min_le_right t (d \ E).card)
  rename_i B hb
  refine Exists.intro E (Exists.intro B (Exists.intro ((d \ E) \ B)
    (And.intro (by omega) (And.intro (by omega) (And.intro ?_ ?_)))))
  . have a := card_sdiff_of_subset he.1
    have b := card_sdiff_of_subset hb.1
    omega
  intro i hi
  by_cases u : Membership.mem E i
  . exact Or.inl u
  by_cases v : Membership.mem B i
  . exact Or.inr (.inl v)
  exact .inr (.inr (mem_sdiff.mpr (And.intro (mem_sdiff.mpr (And.intro hi u)) v)))

noncomputable section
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


section
variable {W R Y : Type} (can : W -> R -> Prop) (goal : W -> Y)
def Recovers := Exists fun read : R -> Y =>
  forall w r, can w r -> read r = goal w

variable [Nonempty Y]
theorem unique_iff : Recovers can goal <->
    forall r w v, can w r -> can v r -> goal w = goal v := by
  classical
  constructor
  . intro hh r w v hw hv
    cases hh; rename_i read h
    exact (h w r hw).symm.trans (h v r hv)
  intro h
  let read (r : R) := if a : Exists fun w => can w r then
    goal (Classical.choose a) else Classical.arbitrary Y
  refine Exists.intro read ?_
  intro w r hw
  have a : Exists fun v => can v r := Exists.intro w hw
  dsimp [read]
  rw [dif_pos a]
  exact h r _ w (Classical.choose_spec a) hw
end

variable {W Y : Type}
variable (s : Finset I) (x : W -> I -> Real) (err : I -> Real) (e t : Nat)

/-- The erased slots are visible. The faulty slots are unknown and
may differ between explanations of the same data. -/
def report (w : W) (r : Prod (Finset I) (I -> Real)) : Prop :=
  r.1.card <= e /\ Exists fun b : Finset I =>
    b.card <= t /\ fits s r.1 b (x w) r.2 err

omit [DecidableEq I] in
theorem overlap (u v : W) :
    (Exists fun r => report s x err e t u r /\ report s x err e t v r) <->
    ambiguous s (x u) (x v) err e t := by
  constructor
  . intro h
    cases h; rename_i r h
    have he := h.1.1
    cases h.1.2; rename_i b hb
    cases h.2.2; rename_i c hc
    exact Exists.intro r.1 (Exists.intro b (Exists.intro c (And.intro he
      (And.intro hb.1 (And.intro hc.1 (Exists.intro r.2 (And.intro hb.2 hc.2)))))))
  intro h
  cases h; rename_i E h
  cases h; rename_i b h
  cases h; rename_i c h
  cases h.2.2.2; rename_i y hy
  exact Exists.intro (E,y) (And.intro
    (And.intro h.1 (Exists.intro b (And.intro h.2.1 hy.1)))
    (And.intro h.1 (Exists.intro c (And.intro h.2.2.1 hy.2))))

theorem collision (he : forall i, 0 <= err i) (u v : W) :
    (Exists fun r => report s x err e t u r /\ report s x err e t v r) <->
      (separated s (x u) (x v) err).card <= e + 2*t :=
  (overlap s x err e t u v).trans (threshold s _ _ err e t he)

variable [Nonempty Y] (goal : W -> Y)

/-- Only pairs with different answers need to be separated. -/
theorem robust_iff (he : forall i, 0 <= err i) :
    Recovers (report s x err e t) goal <->
    forall u v, Ne (goal u) (goal v) ->
      e + 2*t < (separated s (x u) (x v) err).card := by
  rw [unique_iff]
  constructor
  . intro h u v ne
    apply lt_of_not_ge
    intro le
    cases (collision s x err e t he u v).mpr le
    rename_i r hr
    exact ne (h r u v hr.1 hr.2)
  intro h r u v hu hv
  by_contra ne
  have a := (collision s x err e t he u v).mp (Exists.intro r (And.intro hu hv))
  exact (not_le_of_gt (h u v ne)) a

end
end Carse.Channel
