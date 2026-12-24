import Carse.Communication

/- Inspired by the resistance and persistence arguments in gcc-lean-lab's
   RankNetwork and StableKnowledge. Here the score is a two-action gap.
   This is a quadratic evidence budget, not a claim about physical energy.
   The report channel and the later score perturbation have separate budgets. -/

set_option autoImplicit false

namespace Carse.Resilience
open Carse.Channel Carse.Communication Finset
open scoped Classical
noncomputable section

-- Two successive drops in the score difference. Positive r and s are
-- resistances, so each squared drop is weighted by its conductance.
def cost (r s x y : Real) : Real := x^2 / r + y^2 / s

theorem series_bound {r s : Real} (hr : 0 < r) (hs : 0 < s) (x y : Real) :
    (x+y)^2 <= (r+s) * cost r s x y := by
  unfold cost
  field_simp
  linarith only [sq_nonneg (s*x-r*y)]

-- Splitting the gap in proportion to resistance attains equality.
theorem tie_attained {r s : Real} (hr : 0 < r) (hs : 0 < s) (gap : Real) :
    exists x y, x+y = gap /\ (r+s) * cost r s x y = gap^2 := by
  have pos : 0 < r+s := add_pos hr hs
  refine Exists.intro (r*gap/(r+s)) (Exists.intro (s*gap/(r+s)) ?_)
  unfold cost
  constructor <;> field_simp

-- A closed budget at the threshold permits a tie, so the ranking test is strict.
theorem strict_budget_iff {r s gap B : Real}
    (hr : 0 < r) (hs : 0 < s) (ahead : 0 < gap) :
    (forall x y, cost r s x y <= B -> x+y < gap) <->
      (r+s)*B < gap^2 := by
  have pos := add_pos hr hs
  constructor
  . intro safe
    by_contra! big
    cases tie_attained hr hs gap with
    | intro x hx =>
      cases hx with
      | intro y h =>
        have le : cost r s x y <= B :=
          le_of_mul_le_mul_left (h.2.le.trans big) pos
        exact (ne_of_lt (safe x y le)) h.1
  . intro small x y le
    have low := (series_bound hr hs x y).trans (mul_le_mul_of_nonneg_left le pos.le)
    by_contra! bad
    have := mul_nonneg (sub_nonneg.mpr bad) (show 0 <= x+y+gap by linarith)
    linarith only [low, small, this]

-- Positive signed margin means the chosen action beats the alternative.
-- Choosing the other action flips the sign. All affordable score changes
-- must be tolerated, including a zero change.
def signedGap (gap : Real) (chosen correct : Prop) : Real :=
  if chosen = correct then gap else -gap

variable {W R : Type}

theorem protected_choice_iff (can : W -> R -> Prop) (goal : W -> Prop)
    (possible : exists w a, can w a) {r s gap B : Real}
    (hr : 0 < r) (hs : 0 < s) (ahead : 0 < gap) (budget : 0 <= B) :
    (exists choose : R -> Prop, forall w a, can w a ->
      forall x y, cost r s x y <= B -> x+y < signedGap gap (choose a) (goal w)) <->
    Recovers can goal /\ (r+s)*B < gap^2 := by
  constructor
  . intro h
    cases h with
    | intro choose safe =>
      have decoded (w : W) (a : R) (ok : can w a) : choose a = goal w := by
        have unchanged := safe w a ok 0 0 (by simpa [cost] using budget)
        by_contra wrong
        rw [signedGap, if_neg wrong] at unchanged
        linarith
      refine And.intro (Exists.intro choose decoded) ((strict_budget_iff hr hs ahead).mp ?_)
      cases possible with
      | intro w hw =>
        cases hw with
        | intro a ok =>
          simpa only [signedGap, decoded w a ok, if_true] using safe w a ok
  . intro both
    cases both.1 with
    | intro choose decoded =>
      refine Exists.intro choose ?_
      intro w a ok
      rw [signedGap, if_pos (decoded w a ok)]
      exact (strict_budget_iff hr hs ahead).mpr both.2

variable {I : Type} [DecidableEq I]

-- Replacement slots can compensate for losses. Count only reports that
-- answer the size-three question with error strictly below half a unit.
def persists (old new : Finset I) (e t : Nat) :=
  e + 2*t + (old \ new).card < old.card + (new \ old).card

theorem persists_iff (old new : Finset I) (e t : Nat) :
    persists old new e t <-> e + 2*t < new.card := by
  have left := card_sdiff_add_card old new
  have right := card_sdiff_add_card new old
  rw [union_comm] at right
  unfold persists
  omega

-- Given a baseline set of useful reports, this is the exact condition for
-- a protected choice after losses, additions, changes in precision and faults.
-- The sender's reserve can be any nonnegative rational in the four-peer model.
theorem cooperation_iff (old slots : Finset I) (size : I -> Nat) (err : I -> Real)
    (e t : Nat) (valid : forall i, 1 <= size i /\ size i <= 4)
    (positive : forall i, 0 <= err i) {r s gap B : Real}
    (hr : 0 < r) (hs : 0 < s) (ahead : 0 < gap) (budget : 0 <= B) :
    (exists choose : Prod (Finset I) (I -> Real) -> Prop,
      forall w a, report slots (message size) err e t w a ->
      forall x y, cost r s x y <= B ->
        x+y < signedGap gap (choose a) (decision w)) <->
    persists old (useful slots size err) e t /\ (r+s)*B < gap^2 := by
  have possible : exists w a, report slots (message size) err e t w a :=
    Exists.intro low (Exists.intro _ (cleanReport slots size err e t positive low))
  rw [protected_choice_iff _ _ possible hr hs ahead budget,
      recoveryBudget slots size err e t valid positive, persists_iff]

-- A baseline and a later receiver need not see the same data. Even their
-- error radii and fault counts may differ. They must be reporting the same
-- underlying reserve and must agree on what each size label means.
theorem decoder_agreement (before after : Finset I) (size : I -> Nat)
    (initial current : I -> Real) (e t f u : Nat)
    (h0 : forall i, 0 <= initial i) (h1 : forall i, 0 <= current i)
    (base : e + 2*t < (useful before size initial).card)
    (survives : persists (useful before size initial) (useful after size current) f u)
    {w : Reserve} {a b : Prod (Finset I) (I -> Real)}
    (ha : report before (message size) initial e t w a)
    (hb : report after (message size) current f u w b) :
    (t < (yesSlots before size initial a).card) <->
    (u < (yesSlots after size current b).card) := by
  have later := (persists_iff _ _ f u).mp survives
  exact (countDecoder before size initial e t h0 base w a ha).symm.trans
    (countDecoder after size current f u h1 later w b hb)

end
end Carse.Resilience
