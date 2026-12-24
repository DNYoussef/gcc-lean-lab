import Chances
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section
namespace Deadline
open Finset Dispatch

-- m equally likely plans. Each plan can meet b requests, at most
-- once per request. Each request must occur at least d times.
theorem distribute {A : Type} [Fintype A] [DecidableEq A] (m b d : Nat)
    (each : d <= m) (cap : Fintype.card A * d <= m*b) :
    exists sets : Fin m -> Finset A, (forall j, (sets j).card <= b) /\
    forall a, d <= (univ.filter (fun j => Membership.mem (sets j) a)).card := by
  let menu := fun _ : A => (univ : Finset (Fin m))
  have cut (t : Finset A) :
      t.card * d <= univ.sum
        (fun j => min b ((Chances.need menu t j).card * 1)) := by
    have e (j : Fin m) : Chances.need menu t j = t := by simp [Chances.need,menu]
    simp only [e, Nat.mul_one, sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
    rcases le_total b t.card with h|h
    . rw [min_eq_left h]
      exact (Nat.mul_le_mul_right _ (card_le_univ t)).trans cap
    . rw [min_eq_right h, Nat.mul_comm m]
      exact Nat.mul_le_mul_left _ each
  cases Chances.counts menu d b 1 cut; rename_i f hf
  have unit (a : A) (j : Fin m) :
      (if 0 < tally f a j then 1 else 0) = tally f a j := by
    have le := hf.2.2 a j
    split <;> omega
  refine Exists.intro (fun j => univ.filter fun a => 0 < tally f a j) ?_
  constructor
  . intro j
    rw [card_filter]
    simp_rw [unit]
    exact hf.2.1 j
  . intro a
    simp only [mem_filter, mem_univ, true_and, card_filter, unit]
    exact (rows f a).ge

variable {A : Type} [LinearOrder A] [OrderTop A]

-- Dates in A except top are live decision dates. Top means "no change".
-- Along the history with no change the rule has a calendar and a first
-- blind switch (top means none). Past an observed change, follow it.
structure Rule (A : Type) where
  checks : Finset A
  guess : A

-- U contains the dates without a public check, including the sentinel.
def paid (u : Finset A) (r : Nat) (a : Rule A) : Prop :=
  Not (Membership.mem a.checks (Top.top : A)) /\ (Inter.inter a.checks u).card <= r

def correct (a : Rule A) (w : A) : Prop :=
  w <= a.guess /\ (w = a.guess \/ Membership.mem a.checks w)

theorem bound (u : Finset A) (r : Nat) (a : Rule A) (h : paid u r a)
    (s : Finset A) (sub : HasSubset.Subset s u)
    (win : forall x, Membership.mem s x -> correct a x) :
    s.card <= r+1 := by
  have incl : HasSubset.Subset s (insert a.guess (Inter.inter a.checks u)) := by
    intro w hw
    exact mem_insert.mpr ((win w hw).2.imp_right (fun c => mem_inter.mpr (And.intro c (sub hw))))
  exact (card_le_card incl).trans
    ((card_insert_le _ _).trans (Nat.succ_le_succ h.2))


variable [Fintype A]

-- To meet a requested set, inspect every requested date except
-- the last. A plan meeting "no change" also covers all public dates.
theorem implement (u : Finset A) (topin : Membership.mem u (Top.top : A))
    (r : Nat) (s : Finset A)
    (size : s.card <= r+1) :
    exists a : Rule A, paid u r a /\
      (forall x, Membership.mem s x -> correct a x) /\
      (Membership.mem s (Top.top : A) -> forall x, Not (Membership.mem u x) -> correct a x) := by
  by_cases ne : s.Nonempty
  . let b := s.max' ne
    let checks := Union.union (univ \ u) (s.erase b)
    have biggest (x : A) (hx : Membership.mem s x) : x <= b := le_max' s x hx
    have help (hs : Membership.mem s (Top.top : A)) : (Top.top : A) = b :=
      le_antisymm (biggest _ hs) le_top
    refine Exists.intro (Rule.mk checks b) ?_
    constructor
    . constructor
      . intro h
        rcases mem_union.mp h with hp|hp
        . exact (mem_sdiff.mp hp).2 topin
        . exact (mem_erase.mp hp).1 (help (mem_erase.mp hp).2)
      . have less : HasSubset.Subset (Inter.inter checks u) (s.erase b) := by
          intro x h
          have hh := mem_inter.mp h
          rcases mem_union.mp hh.1 with hx|hx
          . exact False.elim ((mem_sdiff.mp hx).2 hh.2)
          . exact hx
        apply (card_le_card less).trans
        rw [card_erase_of_mem (max'_mem s ne)]
        omega
    . constructor
      . intro x hx
        refine And.intro (biggest x hx) ?_
        by_cases eq : x = b
        . exact Or.inl eq
        . exact Or.inr (mem_union.mpr (Or.inr (mem_erase.mpr (And.intro eq hx))))
      . intro ht x outside
        have le : x <= b := le_top.trans_eq (help ht)
        exact And.intro le (Or.inr (mem_union.mpr
          (Or.inl (mem_sdiff.mpr (And.intro (mem_univ x) outside)))))
  . rw [not_nonempty_iff_eq_empty.mp ne]
    refine Exists.intro (Rule.mk ({} : Finset A) Top.top) ?_
    simp [paid]

def covered (m : Nat) (p : Fin m -> Rule A) (x : A) : Finset (Fin m) := by
  classical
  exact univ.filter (fun j => correct (p j) x)

def feasible (u : Finset A) (r m d : Nat) : Prop :=
  exists p : Fin m -> Rule A, (forall j, paid u r (p j)) /\
    forall x, d <= (covered m p x).card

omit [Fintype A] in
theorem necessary (u : Finset A)
    (r m d : Nat) (feas : feasible u r m d) :
    d <= m /\ u.card*d <= m*(r+1) := by
  classical
  cases feas; rename_i p hp
  have each (x : A) : d <= (covered m p x).card := hp.2 x
  constructor
  . have ok := (each Top.top).trans (card_le_univ _)
    simpa using ok
  . have lo : u.card*d <= u.sum (fun x => (covered m p x).card) := by
      simpa using (sum_le_sum (s:=u) (f:=fun _ => d)
        (g:=fun x => (covered m p x).card) (fun x _ => each x))
    apply lo.trans
    simp only [covered, card_filter]
    rw [sum_comm]
    have high (j : Fin m) :
        u.sum (fun x => if correct (p j) x then 1 else 0) <= r+1 := by
      rw [<- card_filter]
      exact bound u r _ (hp.1 j) _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
    simpa using (sum_le_sum (s:=univ) (g:=fun _ => r+1)
      (fun j _ => high j))

theorem sufficient (u : Finset A) (topin : Membership.mem u (Top.top : A))
    (r m d : Nat) (each : d <= m) (cap : u.card*d <= m*(r+1)) :
    feasible u r m d := by
  classical
  cases distribute (A:=u) m (r+1) d each (by simpa using cap)
  rename_i sets hs
  let demand (j : Fin m) : Finset A := (sets j).image Subtype.val
  have size (j : Fin m) : (demand j).card <= r+1 :=
    card_image_le.trans (hs.1 j)
  let p := fun j => Classical.choose (implement u topin r (demand j) (size j))
  have good (j : Fin m) := Classical.choose_spec (implement u topin r (demand j) (size j))
  refine Exists.intro p (And.intro (fun j => (good j).1) ?_)
  intro x
  by_cases hx : Membership.mem u x
  . apply (hs.2 (Subtype.mk x hx)).trans
    apply card_le_card
    intro j hj
    unfold covered
    exact mem_filter.mpr (And.intro (mem_univ j)
      ((good j).2.1 x (mem_image.mpr (Exists.intro (Subtype.mk x hx)
        (And.intro (mem_filter.mp hj).2 rfl)))))
  . apply (hs.2 (Subtype.mk Top.top topin)).trans
    apply card_le_card
    intro j hj
    unfold covered
    have hit : Membership.mem (demand j) (Top.top : A) :=
      mem_image.mpr (Exists.intro (Subtype.mk Top.top topin)
        (And.intro (mem_filter.mp hj).2 rfl))
    exact mem_filter.mpr (And.intro (mem_univ j) ((good j).2.2 hit x hx))

theorem exactCoverage (u : Finset A) (topin : Membership.mem u (Top.top : A))
    (r m d : Nat) :
    feasible u r m d <-> d <= m /\ u.card*d <= m*(r+1) :=
  Iff.intro (necessary u r m d) (fun h => sufficient u topin r m d h.1 h.2)

-- A public calendar removes its checked dates. A private calendar
-- lets each plan spend a limited number of checks on remaining dates.
theorem price (known : Finset A) (never : Not (Membership.mem known (Top.top : A)))
    (r m d : Nat) :
    feasible (univ \ known) r m d <->
      d <= m /\ (Fintype.card A - known.card)*d <= m*(r+1) := by
  rw [exactCoverage _ (mem_sdiff.mpr (And.intro (mem_univ _) never)),
      card_sdiff_of_subset (subset_univ _), card_univ]

theorem guaranteed (u : Finset A) (topin : Membership.mem u (Top.top : A))
    (r m : Nat) (pos : 0 < m) :
    feasible u r m m <-> u.card <= r+1 := by
  rw [exactCoverage u topin, and_iff_right (le_refl _), Nat.mul_comm m (r+1),
    Nat.mul_le_mul_right_iff pos]

theorem late (n m d : Nat) :
    feasible (univ : Finset (Fin (n+1))) 0 m d <-> (n+1)*d <= m := by
  rw [exactCoverage _ (mem_univ _), card_univ, Fintype.card_fin]
  constructor
  . intro h
    simpa using h.2
  . intro h
    simp only [Nat.add_mul, Nat.one_mul] at h
    simp only [Nat.add_mul, Nat.one_mul]
    omega

theorem emergency (p : Finset (Fin 1001))
    (h : Not (Membership.mem p (Top.top : Fin 1001))) (size : p.card = 10) :
    feasible (univ : Finset (Fin 1001)) 10 1001 11 /\
    Not (feasible (univ : Finset (Fin 1001)) 10 1001 12) /\
    feasible (univ \ p) 0 991 1 /\ Not (feasible (univ \ p) 0 991 2) := by
  rw [price _ h, price _ h, size, Fintype.card_fin,
    exactCoverage _ (mem_univ _), exactCoverage _ (mem_univ _),
    card_univ, Fintype.card_fin]
  decide

-- A deterministic response tree. An entry describes what the controller
-- would do on the full exogenous trace, including after its first error.
-- Each date's decision to check is based on the delayed prefix.
structure Tree (A : Type) where
  inspect : A -> Finset A
  act : A -> A -> Prop

def allowed (u : Finset A) (r : Nat) (a : Tree A) : Prop :=
  (forall w, Not (Membership.mem (a.inspect w) (Top.top : A)) /\
    (Inter.inter (a.inspect w) u).card <= r) /\
  (forall w t, t <= w ->
    (Membership.mem (a.inspect w) t <-> Membership.mem (a.inspect Top.top) t)) /\
  (forall w t, t <= w ->
    (t < w \/ Not (Membership.mem (a.inspect w) t)) ->
    (a.act w t <-> a.act Top.top t))

def survives (a : Tree A) (w : A) : Prop :=
  forall t, t < Top.top -> (a.act w t <-> w <= t)

-- Inspecting along the no-change trace and taking its first switch
-- gives a normal form at least as good on every world.
theorem reduceTree (u : Finset A) (r : Nat) (a : Tree A)
    (h : allowed u r a) :
    exists b : Rule A, paid u r b /\ forall w, survives a w -> correct b w := by
  classical
  let marked := univ.filter (fun t : A => a.act Top.top t \/ t = Top.top)
  have ms (t : A) : Membership.mem marked t <-> a.act Top.top t \/ t = Top.top := by
    simp [marked]
  have ne : marked.Nonempty := Exists.intro Top.top ((ms _).mpr (Or.inr rfl))
  let g := marked.min' ne
  have first (t : A) (m : a.act Top.top t \/ t = Top.top) : g <= t :=
    min'_le _ _ ((ms t).mpr m)
  refine Exists.intro (Rule.mk (a.inspect Top.top) g) (And.intro (h.1 _) ?_)
  intro w win
  have le : w <= g := by
    by_contra bad
    have lt := lt_of_not_ge bad
    have gt : g < Top.top := lt_of_lt_of_le lt le_top
    have yes := ((ms g).mp (min'_mem _ ne)).resolve_right (ne_of_lt gt)
    exact bad ((win g gt).mp ((h.2.2 w g lt.le (Or.inl lt)).mpr yes))
  refine And.intro le ?_
  by_cases chk : Membership.mem (a.inspect w) w
  . exact Or.inr ((h.2.1 w w le_rfl).mp chk)
  . apply Or.inl
    apply le_antisymm le
    apply first
    rcases lt_or_eq_of_le (show w <= Top.top from le_top) with lt|eq
    . exact Or.inl ((h.2.2 w w le_rfl (Or.inr chk)).mp ((win w lt).mpr le_rfl))
    . exact Or.inr eq

-- A rule can be executed using a delayed bit, a current check if
-- scheduled and one guess. Extra scheduled checks need not be used.
omit [Fintype A] in
theorem expandRule (u : Finset A) (r : Nat) (b : Rule A)
    (h : paid u r b) :
    exists a : Tree A, allowed u r a /\ forall w, correct b w -> survives a w := by
  let act := fun w t : A => w < t \/ (w = t /\ Membership.mem b.checks t) \/
    (t = b.guess /\ Not (Membership.mem b.checks t))
  refine Exists.intro (Tree.mk (fun _ => b.checks) act) ?_
  constructor
  . refine And.intro (fun _ => h) (And.intro (fun _ _ _ => Iff.rfl) ?_)
    intro w t le unsure
    change act w t <-> act Top.top t
    have no : Not (w = t /\ Membership.mem b.checks t) := by
      intro pair
      exact unsure.elim (fun l => (ne_of_gt l) pair.1) (fun miss => miss pair.2)
    have nt : Not ((Top.top : A) = t /\ Membership.mem b.checks t) := by
      intro pair
      exact h.1 (Eq.subst (motive:=fun i => Membership.mem b.checks i) pair.1.symm pair.2)
    simp only [act, not_lt_of_ge le, not_lt_of_ge (show t <= Top.top from le_top),
      no, nt, false_or]
  . intro w good t _
    change act w t <-> w <= t
    constructor
    . rintro (lt|eq|last)
      . exact lt.le
      . exact eq.1.le
      . rw [last.1]; exact good.1
    . intro le
      rcases lt_or_eq_of_le le with lt|eq
      . exact Or.inl lt
      . subst t
        by_cases mem : Membership.mem b.checks w
        . exact Or.inr (Or.inl (And.intro rfl mem))
        . exact Or.inr (Or.inr (And.intro (good.2.resolve_right mem) mem))

def attainable (u : Finset A) (r m d : Nat) : Prop := by
  classical
  exact exists a : Fin m -> Tree A, (forall j, allowed u r (a j)) /\
    forall x, d <= (univ.filter (fun j => survives (a j) x)).card

theorem adaptiveCoverage (u : Finset A) (topin : Membership.mem u (Top.top : A))
    (r m d : Nat) :
    attainable u r m d <-> d <= m /\ u.card*d <= m*(r+1) := by
  classical
  rw [<- exactCoverage u topin]
  constructor
  . intro witness
    cases witness; rename_i a rest
    have h := rest.1
    have ok := rest.2
    let b := fun j => Classical.choose (reduceTree u r (a j) (h j))
    have spec := fun j => Classical.choose_spec (reduceTree u r (a j) (h j))
    have hb := fun j => (spec j).1
    have win := fun j => (spec j).2
    refine Exists.intro b (And.intro hb ?_)
    intro x
    apply (ok x).trans
    apply card_le_card
    intro j hj
    exact mem_filter.mpr (And.intro (mem_univ j) (win j x (mem_filter.mp hj).2))
  . intro witness
    cases witness; rename_i b rest
    have h := rest.1
    have ok := rest.2
    let a := fun j => Classical.choose (expandRule u r (b j) (h j))
    have spec := fun j => Classical.choose_spec (expandRule u r (b j) (h j))
    have ha := fun j => (spec j).1
    have win := fun j => (spec j).2
    refine Exists.intro a (And.intro ha ?_)
    intro x
    apply (ok x).trans
    apply card_le_card
    intro j hj
    exact mem_filter.mpr (And.intro (mem_univ j) (win j x (mem_filter.mp hj).2))

end Deadline
