import GlobalRecovery
import FullerRevisit

/-! Turn pairwise error thresholds into the existence of one decoder
that works on every compatible record. A supplementary packet travels
on a separate error-free channel. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Recovery
open Observer.Arrivals Observer.Resolution

variable {W Y I : Type} [DecidableEq I]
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

/-- With k supplementary bits and no record at the sender, only
different answers assigned the same code must clear the threshold. -/
theorem repair_iff (he : forall i, 0 <= err i) (k : Nat) :
    Blind (report s x err e t) goal k <->
    Exists fun code : W -> Fuller.Belief.Packet k =>
      forall u v, Ne (goal u) (goal v) -> code u = code v ->
        e + 2*t < (separated s (x u) (x v) err).card := by
  rw [blind_iff]
  apply exists_congr
  intro code
  constructor
  . intro h u v ne eq
    apply lt_of_not_ge
    intro le
    cases (collision s x err e t he u v).mpr le
    rename_i r hr
    exact ne (h r u v hr.1 hr.2 eq)
  intro h r u v hu hv eq
  by_contra ne
  have a := (collision s x err e t he u v).mp (Exists.intro r (And.intro hu hv))
  exact (not_le_of_gt (h u v ne eq)) a

theorem binary {R : Type} (can : Bool -> R -> Prop) (k : Nat) :
    Blind can id k <-> 1 <= k \/ Not (Exists fun r => can true r /\ can false r) := by
  rw [blind_iff]
  constructor
  . intro h
    cases h; rename_i code sep
    by_cases enough : 1 <= k
    . exact Or.inl enough
    right
    intro clash
    cases clash; rename_i r hr
    have e : k = 0 := by omega
    subst k
    have same : code true = code false := by funext i; exact Fin.elim0 i
    have bad : true = false := sep r true false hr.1 hr.2 same
    contradiction
  intro h
  refine Exists.intro (fun w _ => w) ?_
  intro r u v hu hv eq
  cases h with
  | inl hk => exact congrFun eq (Fin.mk 0 hk)
  | inr no =>
    cases u <;> cases v
    . rfl
    . exact (no (Exists.intro r (And.intro hv hu))).elim
    . exact (no (Exists.intro r (And.intro hu hv))).elim
    . rfl

open Synergetics Synergetics.Mite Synergetics.RationalTrig

/-- For the two mirror candidates exact decoding costs zero or one
extra bit, with a sharp transition at the noisy-anchor threshold. -/
theorem mirror_cost (a : I -> Point) (he : forall i, 0 <= err i) (k : Nat) :
    Blind (report s (fun b : Bool => fun i =>
      edgeSq (a i) (if b then apex else reflectedApex)) err e t) id k <->
    1 <= k \/ e + 2*t < count s err (fun i => 1-((a i) 0+(a i) 1+(a i) 2)) (4/3) := by
  rw [binary,overlap]
  exact or_congr Iff.rfl (Fuller.Revisit.detect s a err he e t)

end Observer.Recovery
