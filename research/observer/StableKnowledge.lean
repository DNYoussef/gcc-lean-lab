import RankNetwork
import ReportRecovery

/-! A decision under a one-second resistive readout, and the exact cost in
fault tolerance of losing access or precision in the scalar report model. -/
set_option autoImplicit false
noncomputable section

namespace Fuller.Rank
open Finset Real Discovery.Entropy

variable {I E : Type} [Fintype I] [Fintype E]
  (a b : E -> I) (g scale : E -> Real) (pre : I -> GK.Pos) (i : I)

/-- Each edge drives an isolated resistive load for one second at the
change in its log-odds voltage. No other device costs are counted. -/
def heat (post : I -> GK.Pos) : Real :=
  let volts := fun (p : I -> GK.Pos) (e : E) =>
    scale e * (log (p (a e)).val - log (p (b e)).val)
  univ.sum (fun e => g e * (volts post e - volts pre e)^2)

omit [Fintype I] in
theorem heat_eq (post : I -> GK.Pos) :
    heat a b g scale pre post =
      energy a b (fun e => g e * scale e ^ 2) (evidence pre post) := by
  apply Finset.sum_congr rfl
  intro e _
  unfold evidence
  ring

def strictWinner (score : I -> GK.Pos) (k : I) :=
  forall j, Ne j k -> (score j).val < (score k).val

/-- Exact open energy budget. Failure includes a tie. All positive normalized
updates are allowed. Zero scale removes an edge from the effective network. -/
theorem winner_budget_iff (hg : forall e, 0 <= g e)
    (path : forall j, Linked a b (fun e => g e * scale e ^ 2) i j)
    (wins : strictWinner pre i) {B : Real} (hb : 0 < B) :
    (forall post : I -> GK.Pos, univ.sum (fun k => (post k).val) = 1 ->
      heat a b g scale pre post < B -> strictWinner post i) <->
    forall j, Ne j i ->
      B * resistance a b (fun e => g e * scale e ^ 2) i j <=
        (log (pre i).val - log (pre j).val)^2 := by
  let w e := g e * scale e ^ 2
  have hw (e) : 0 <= w e := mul_nonneg (hg e) (sq_nonneg _)
  constructor
  . intro safe j ne
    let d := (log (pre i).val - log (pre j).val)^2
    have hd : 0 < d := sq_pos_of_pos (sub_pos.mpr (log_lt_log (pre j).property (wins j ne)))
    have key : B * (d / B) = d := by field_simp
    apply le_trans _ key.le
    apply mul_le_mul_of_nonneg_left _ hb.le
    apply (resistance_iff pre hw (path j) (wins j ne) (d/B) (div_pos hd hb).le).mp
    intro post total lost
    have low : B <= heat a b g scale pre post :=
      le_of_not_gt (fun small => (safe post total small j ne).not_ge lost)
    rw [heat_eq] at low
    exact key.ge.trans (by rw [mul_comm B]; exact mul_le_mul_of_nonneg_left low (div_pos hd hb).le)
  intro bound post total small j ne
  rw [heat_eq] at small
  have pos := (resistance_spec hw (path j) ne.symm).1
  by_contra! lost
  have low := (resistance_iff pre hw (path j) (wins j ne) _ pos.le).mpr
    le_rfl post total lost
  have bad := (bound j ne).trans low
  rw [mul_comm B] at bad
  exact (mul_lt_mul_of_pos_left small pos).not_ge bad

end Fuller.Rank

namespace Observer.Recovery
open Finset Observer.Arrivals Observer.Records

variable {I : Type} [DecidableEq I] (s q : Finset I)
  (r d : I -> Real) (e t f u : Nat)

/-- Slots which might cease to separate a pair of scalar predictions. -/
def lostSlots : Finset I :=
  s.filter (fun i => Not (Membership.mem q i) \/ r i < d i)

/-- The test is uniform over all predictions and all questions. A particular
model can be more tolerant. Even many new slots need not help in the worst
case, since all new predictions can agree. -/
theorem persistence_iff (hr : forall i, 0 <= r i) (hd : forall i, 0 <= d i) :
    (forall (W Y : Type) [Nonempty Y] (x : W -> I -> Real) (goal : W -> Y),
      Recovers (report s x r e t) goal -> Recovers (report q x d f u) goal) <->
    s.card <= e + 2*t \/ f + 2*u + (lostSlots s q r d).card <= e + 2*t := by
  let L := lostSlots s q r d
  constructor
  . intro all
    by_contra! bad
    let K := s.filter (fun i => Not (Not (Membership.mem q i) \/ r i < d i))
    have size : L.card + K.card = s.card :=
      card_filter_add_card_filter_not (s := s) (fun i => Not (Membership.mem q i) \/ r i < d i)
    have enough : e + 2*t + 1 - L.card <= K.card := by omega
    cases exists_subset_card_eq enough; rename_i H hh
    have dis : Disjoint L H := by
      apply disjoint_left.mpr
      intro i hi hj
      exact (mem_filter.mp (hh.1 hj)).2 (mem_filter.mp hi).2
    let y (i : I) : Real :=
      if Membership.mem L i then (if Membership.mem q i then 2*d i else 2*r i+1)
      else if Membership.mem H i then 2 * r i + 1 else 0
    let x (w : Bool) (i : I) : Real := if w then y i else 0
    have old : e + 2*t < (separated s y (fun _ => 0) r).card := by
      have sub : Subset (Union.union L H) (separated s y (fun _ => 0) r) := by
        intro i hi
        cases mem_union.mp hi with
        | inl h =>
          refine mem_filter.mpr (And.intro (mem_filter.mp h).1 ?_)
          rw [sub_zero]
          apply lt_of_lt_of_le _ (le_abs_self _)
          simp only [y, if_pos h]
          split
          . rename_i hq
            linarith [(mem_filter.mp h).2.resolve_left (not_not.mpr hq)]
          linarith
        | inr h =>
          refine mem_filter.mpr (And.intro (mem_filter.mp (hh.1 h)).1 ?_)
          rw [sub_zero]
          apply lt_of_lt_of_le _ (le_abs_self _)
          have no := disjoint_left.mp dis.symm h
          simp [y,no,h]
      have n := card_le_card sub
      rw [card_union_of_disjoint dis,hh.2] at n
      omega
    have before : Recovers (report s x r e t) id := by
      apply (robust_iff s x r e t id hr).mpr
      intro a b diff
      cases a <;> cases b
      . exact (diff rfl).elim
      . simpa [separated,x,abs_sub_comm] using old
      . exact old
      exact (diff rfl).elim
    have after := (robust_iff q x d f u id hd).mp
      (all Bool Bool x id before) true false (by decide)
    have sub : Subset (separated q y (fun _ => 0) d) H := by
      intro i hi
      have gap := (mem_filter.mp hi).2
      rw [sub_zero] at gap
      by_contra no
      by_cases h : Membership.mem L i
      . apply gap.not_ge
        rw [show y i = 2*d i by simp [y,h,(mem_filter.mp hi).1]]
        exact (abs_of_nonneg (by linarith [hd i] : 0 <= 2*d i)).le
      simp [y,h,no] at gap
      linarith [hd i]
    have fail := after.trans_le (card_le_card sub)
    rw [hh.2] at fail
    unfold L at fail
    omega
  intro bound W Y _ x goal known
  apply (robust_iff q x d f u goal hd).mpr
  intro a b diff
  have old := (robust_iff s x r e t goal hr).mp known a b diff
  have n := card_le_card (filter_subset (fun i => 2*r i < abs (x a i - x b i)) s)
  have sub : Subset (separated s (x a) (x b) r)
      (Union.union (separated q (x a) (x b) d) L) := by
    intro i hi
    have h := mem_filter.mp hi
    by_cases bad : Not (Membership.mem q i) \/ r i < d i
    . exact mem_union.mpr (Or.inr (mem_filter.mpr (And.intro h.1 bad)))
    simp only [not_or,not_not,not_lt] at bad
    exact mem_union.mpr (Or.inl (mem_filter.mpr (And.intro bad.1 (by linarith [h.2,bad.2]))))
  have m := (card_le_card sub).trans (card_union_le _ _)
  unfold L at m
  unfold separated at old m
  unfold separated
  omega

/-- Causal delivery and retention preserve access. Better precision on old
slots and no increase in the combined fault budget preserve recoverability. -/
theorem causal_persistence [Fintype I] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace Real V] (src : I -> Prod Real V) {p z : Prod Real V}
    (later : Observer.Frames.reaches p z)
    (hr : forall i, 0 <= r i) (hd : forall i, 0 <= d i)
    (precise : forall i, Membership.mem (available src p) i -> d i <= r i)
    (budget : f + 2*u <= e + 2*t)
    {W Y : Type} [Nonempty Y] (x : W -> I -> Real) (goal : W -> Y) :
    Recovers (report (available src p) x r e t) goal ->
    Recovers (report (available src z) x d f u) goal := by
  classical
  have clear : lostSlots (available src p) (available src z) r d = {} := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have h := mem_filter.mp hi
    have here : Membership.mem (available src z) i :=
      mem_filter.mpr (And.intro (mem_univ i) (causal_trans (mem_filter.mp h.1).2 later))
    exact h.2.elim (fun no => no here) (precise i h.1).not_gt
  apply (persistence_iff _ _ r d e t f u hr hd).mpr _ W Y x goal
  right
  simpa [clear] using budget

end Observer.Recovery

#print axioms Fuller.Rank.winner_budget_iff
#print axioms Observer.Recovery.persistence_iff
#print axioms Observer.Recovery.causal_persistence
