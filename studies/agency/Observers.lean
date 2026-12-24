import Substitution

set_option autoImplicit false
noncomputable section

namespace Observers
open Finset Substitution

variable {W X I V A : Type} [DecidableEq I]

-- A complete vector of possible reports can obey joint constraints.
-- The erasure mask is visible. Ignore the arbitrary values outside the live set.
def view (records : W -> (I -> V) -> Prop) (live : Finset I)
    (w : W) (y : I -> V) : Prop :=
  exists z, records w z /\ forall i, Membership.mem live i -> z i = y i

def durable (old : W -> X -> Prop) (records : W -> (I -> V) -> Prop)
    (menu : Type) (s : Finset I) (f : Nat) : Prop :=
  forall lost : Finset I, lost.card <= f ->
    keeps old (view records (s \ lost)) menu

def varying (s : Finset I) (rows : A -> I -> V) : Finset I := by
  classical
  exact s.filter (fun i => exists a b, Ne (rows a i) (rows b i))

-- 'Ne' is mathematical inequality. The columns need no equality procedure.
omit [DecidableEq I] in
theorem varies (s : Finset I) (rows : A -> I -> V) (i : I) :
    Membership.mem (varying s rows) i <->
    Membership.mem s i /\ exists a b, Ne (rows a i) (rows b i) := by
  classical
  exact mem_filter

def challenge (old : W -> X -> Prop) (records : W -> (I -> V) -> Prop)
    (world : A -> W) (rows : A -> I -> V) : Prop :=
  (forall a, records (world a) (rows a)) /\
    Not (exists x, forall a, old (world a) x)

-- Every old exclusion must survive every selection of full responses.
theorem preserve [Nonempty A] (old : W -> X -> Prop)
    (records : W -> (I -> V) -> Prop) (s : Finset I) (f : Nat) :
    durable old records A s f <->
    forall world : A -> W, forall rows, challenge old records world rows ->
      f < (varying s rows).card := by
  classical
  constructor
  . intro h world rows bad
    by_contra small
    let lost := varying s rows
    let a := Classical.choice (inferInstance : Nonempty A)
    refine bad.2 ((tupleTest _ _ A).mp (h lost (le_of_not_gt small)) (rows a) world ?_)
    intro b
    refine Exists.intro (rows b) (And.intro (bad.1 b) ?_)
    intro i hi
    have hh := mem_sdiff.mp hi
    by_contra diff
    exact hh.2 ((varies _ _ _).mpr (And.intro hh.1
      (Exists.intro b (Exists.intro a diff))))
  . intro h lost cost
    rw [tupleTest]
    intro y world obs
    by_contra bad
    let rows := fun a => Classical.choose (obs a)
    have spec := fun a => Classical.choose_spec (obs a)
    have sub : HasSubset.Subset (varying s rows) lost := by
      intro i hi
      have pair := (varies _ _ _).mp hi
      by_contra missing
      have live := mem_sdiff.mpr (And.intro pair.1 missing)
      have hpair := pair.2
      cases hpair; rename_i a ha
      cases ha; rename_i b diff
      exact diff (((spec a).2 i live).trans ((spec b).2 i live).symm)
    exact (not_lt_of_ge ((card_le_card sub).trans cost))
      (h world rows (And.intro (fun a => (spec a).1) bad))

-- Removing one observer breaks some promise exactly when the
-- observer participates in a tight test of the original set.
theorem indispensable [Nonempty A] (old : W -> X -> Prop)
    (records : W -> (I -> V) -> Prop) (s : Finset I) (f : Nat)
    (ok : durable old records A s f) (i : I) :
    Not (durable old records A (s.erase i) f) <->
      exists world : A -> W, exists rows, challenge old records world rows /\
        Membership.mem (varying s rows) i /\ (varying s rows).card = f+1 := by
  classical
  have del (rows : A -> I -> V) :
      varying (s.erase i) rows = (varying s rows).erase i := by
    ext j
    simp only [varies, mem_erase, and_assoc]
  rw [preserve]
  constructor
  . intro h
    push_neg at h
    cases h; rename_i w h
    cases h; rename_i rows h
    have upper := h.2
    rw [del] at upper
    have lo := (preserve _ _ _ _).mp ok w rows h.1
    have mem : Membership.mem (varying s rows) i := by
      by_contra miss
      rw [erase_eq_of_notMem miss] at upper
      exact (not_lt_of_ge upper) lo
    rw [card_erase_of_mem mem] at upper
    exact Exists.intro w (Exists.intro rows (And.intro h.1 (And.intro mem (by omega))))
  . rintro h all
    cases h; rename_i w h
    cases h; rename_i rows h
    have lo := all w rows h.1
    rw [del, card_erase_of_mem h.2.1, h.2.2] at lo
    omega


-- In two worlds, even the question "can the group be sure?" can
-- realize any monotone yes/no table with the usual endpoint values.
def pattern (good : Finset I -> Prop) (w : Bool) (z : I -> Bool) : Prop :=
  (w = false /\ forall i, z i = false) \/
  (w = true /\ exists b : Finset I, Not (good b) /\
    forall i, z i = if Membership.mem b i then false else true)

def original : Bool -> Bool -> Prop := Eq

theorem populated (good : Finset I -> Prop) (base : Not (good ({} : Finset I))) :
    forall w, exists z, pattern good w z := by
  intro w
  cases w
  . exact Exists.intro (fun _ => false) (Or.inl (And.intro rfl (fun _ => rfl)))
  . exact Exists.intro (fun _ => true) (Or.inr (And.intro rfl
      (Exists.intro ({} : Finset I) (And.intro base (by simp)))))

theorem realize (good : Finset I -> Prop) (mono : Monotone good) (s : Finset I) :
    keeps original (view (pattern good) s) Bool <-> good s := by
  classical
  constructor
  . intro copy
    by_contra fail
    have task : Frontier.Survival.Safe original original :=
      Exists.intro id (fun _ _ hit => hit)
    cases copy original task; rename_i decode correct
    let y := fun _ : I => false
    have off : original false (decode y) := correct false y
      (Exists.intro y (And.intro (Or.inl (And.intro rfl (fun _ => rfl))) (fun _ _ => rfl)))
    let z := fun i => if Membership.mem s i then false else true
    have on : original true (decode y) := correct true y
      (Exists.intro z (And.intro (Or.inr (And.intro rfl
        (Exists.intro s (And.intro fail (fun _ => rfl))))) (fun _ h => if_pos h)))
    exact Bool.false_ne_true (Eq.trans off (Eq.symm on))
  . intro ok
    let f (y : I -> Bool) := decide (exists i, Membership.mem s i /\ y i = true)
    have recover : forall w y, view (pattern good) s w y -> original w (f y) := by
      intro w y seen
      cases seen; rename_i z hz
      rcases hz.1 with quiet|change
      . have none : Not (exists i, Membership.mem s i /\ y i = true) := by
          intro ex
          cases ex; rename_i i hi
          exact Bool.false_ne_true ((quiet.2 i).symm.trans ((hz.2 i hi.1).trans hi.2))
        exact quiet.1.trans (decide_eq_false none).symm
      . have bchoice := change.2
        cases bchoice; rename_i b hb
        have sub : Not (HasSubset.Subset s b) := fun sub => hb.1 (mono sub ok)
        cases not_subset.mp sub; rename_i i hi
        have yes : exists i, Membership.mem s i /\ y i = true :=
          Exists.intro i (And.intro hi.1
            ((hz.2 i hi.1).symm.trans ((hb.2 i).trans (if_neg hi.2))))
        exact change.1.trans (decide_eq_true yes).symm
    exact (everyMenu original _).mpr (Exists.intro f recover) Bool

theorem erasures (good : Finset I -> Prop) (mono : Monotone good)
    (s : Finset I) (f : Nat) :
    durable original (pattern good) Bool s f <->
      forall lost : Finset I, lost.card <= f -> good (s \ lost) := by
  simp only [durable, realize good mono]

-- With two worlds and independent recombination inside each world,
-- observers matter only by whether each can distinguish the worlds.
def productForm (data : Bool -> (I -> V) -> Prop) : Prop :=
  forall w z, (forall i, exists x, data w x /\ z i = x i) -> data w z

def decisive (data : Bool -> (I -> V) -> Prop) (i : I) : Prop :=
  forall x y, data false x -> data true y -> Ne (x i) (y i)

def useful (data : Bool -> (I -> V) -> Prop) (s : Finset I) : Finset I := by
  classical
  exact s.filter (decisive data)

theorem independent (data : Bool -> (I -> V) -> Prop)
    (full : forall w, exists v, data w v) (prod : productForm data)
    (s : Finset I) (f : Nat) :
    durable original data Bool s f <-> f < (useful data s).card := by
  classical
  rw [preserve]
  constructor
  . intro price
    have pair (i : I) : exists z : Bool -> I -> V, (forall w, data w (z w)) /\
        (Not (decisive data i) -> z false i = z true i) := by
      by_cases dis : decisive data i
      . exact Exists.intro (fun w => Classical.choose (full w))
          (And.intro (fun w => Classical.choose_spec (full w))
            (fun n => False.elim (n dis)))
      . unfold decisive at dis
        push_neg at dis
        cases dis; rename_i x h
        cases h; rename_i y h
        refine Exists.intro (fun w => if w then y else x) (And.intro ?_ ?_)
        . intro w
          cases w
          . exact h.1
          . exact h.2.1
        . intro _
          exact h.2.2
    let row := fun (w : Bool) (i : I) => Classical.choose (pair i) w i
    have spec := fun i => Classical.choose_spec (pair i)
    have allowed : forall w, data w (row w) := by
      intro w
      apply prod
      intro i
      exact Exists.intro _ (And.intro ((spec i).1 w) rfl)
    have diff : challenge original data id row := by
      refine And.intro allowed ?_
      intro e
      cases e; rename_i bit same
      exact Bool.false_ne_true (Eq.trans (same false) (Eq.symm (same true)))
    apply (price _ _ diff).trans_le
    apply card_le_card
    intro i hi
    have a := (varies s row i).mp hi
    refine mem_filter.mpr (And.intro a.1 ?_)
    by_contra no
    have eq : row false i = row true i := (spec i).2 no
    have joint : forall x y, row x i = row y i := by
      intro x y
      cases x <;> cases y <;> simp only [eq]
    have b := a.2
    cases b; rename_i p b
    cases b; rename_i q nh
    exact nh (joint p q)
  . intro price world rows bad
    apply price.trans_le
    apply card_le_card
    intro i hit
    have a : Membership.mem s i /\ decisive data i := mem_filter.mp hit
    have apart : Ne (world false) (world true) := by
      intro eq
      apply bad.2
      refine Exists.intro (world true) ?_
      intro v
      cases v
      . exact eq
      . exact rfl
    apply (varies _ _ _).mpr
    refine And.intro a.1 ?_
    have x := bad.1 false
    have y := bad.1 true
    cases p : world false <;> cases q : world true <;> rw [p] at x <;> rw [q] at y
    . exact False.elim (apart (p.trans q.symm))
    . exact Exists.intro false (Exists.intro true (a.2 _ _ x y))
    . exact Exists.intro true (Exists.intro false (a.2 _ _ y x))
    . exact False.elim (apart (p.trans q.symm))

end Observers
