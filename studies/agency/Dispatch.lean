import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section
namespace Dispatch
open Finset

-- Count the weight leaving any group by rows, then by columns.
section Counts
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
theorem countSupport (c : A -> B -> Nat) (menu : A -> Finset B)
    (r s : Nat) (row : forall a, univ.sum (c a) = r)
    (col : forall b, univ.sum (fun a => c a b) <= s)
    (inc : forall a b, c a b > 0 -> Membership.mem (menu a) b)
    (g : Finset A) :
    g.card * r <= (g.biUnion menu).card * s := by
  let u := g.biUnion menu
  have eq (a : A) (ha : Membership.mem g a) : u.sum (c a) = r := by
    rw [<- row a]
    apply sum_subset (subset_univ _)
    intro b _ hb
    by_contra hp
    exact hb (mem_biUnion.mpr (Exists.intro a (And.intro ha (inc a b (Nat.pos_of_ne_zero hp)))))
  have tt := sum_const_nat eq
  rw [<- tt, sum_comm]
  have upper : u.sum (fun _ => s) = u.card * s := sum_const_nat (fun _ _ => rfl)
  rw [<- upper]
  exact sum_le_sum fun b _ => (sum_le_sum_of_subset (subset_univ _)).trans (col b)

-- A square regular matrix is a sum of permutation matrices.
theorem decompose {X : Type} [Fintype X] [DecidableEq X] (r : Nat)
    (c : X -> X -> Nat) (row : forall x, univ.sum (c x) = r)
    (col : forall y, univ.sum (fun x => c x y) = r) :
    exists f : Fin r -> X -> X, (forall i, Function.Injective (f i)) /\
      forall x y, univ.sum (fun i => if f i x = y then 1 else 0) = c x y := by
  induction r generalizing c with
  | zero =>
    refine Exists.intro (fun _ x => x) (And.intro (fun _ => Function.injective_id) ?_)
    intro x y
    have h := single_le_sum (s := univ) (f := c x) (fun _ _ => Nat.zero_le _) (mem_univ y)
    rw [row] at h
    simp [Nat.eq_zero_of_le_zero h]
  | succ k ih =>
    let t := fun x => univ.filter (fun y => c x y > 0)
    have hall (g : Finset X) : g.card <= (g.biUnion t).card := by
      have h := countSupport c t (k+1) (k+1) row (fun y => le_of_eq (col y))
        (fun _ _ h => mem_filter.mpr (And.intro (mem_univ _) h)) g
      exact Nat.le_of_mul_le_mul_right h (Nat.succ_pos _)
    have ex := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
    cases ex; rename_i p hpe
    have ip := hpe.1
    have hp := hpe.2
    have bp := (Fintype.bijective_iff_injective_and_card p).mpr (And.intro ip rfl)
    let d := fun x y => c x y - (if p x = y then 1 else 0)
    have plus (x y) : (if p x = y then 1 else 0) + d x y = c x y := by
      unfold d
      by_cases h : p x = y
      . subst y
        simp only [if_true]
        have pos : 0 < c x (p x) := (mem_filter.mp (hp x)).2
        omega
      . simp [h]
    have dr (x) : univ.sum (d x) = k := by
      have e := sum_congr (rfl : (univ : Finset X) = univ) (fun y _ => plus x y)
      rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ _), row] at e
      change 1 + univ.sum (d x) = k + 1 at e
      omega
    have dc (y) : univ.sum (fun x => d x y) = k := by
      have e := sum_congr (rfl : (univ : Finset X) = univ) (fun x _ => plus x y)
      have e1 : univ.sum (fun x => if p x = y then 1 else 0) = 1 := by
        rw [Fintype.sum_equiv (Equiv.ofBijective p bp) (fun x => if p x = y then 1 else 0) (fun z => if z = y then 1 else 0)
          (fun _ => rfl), sum_ite_eq', if_pos (mem_univ _)]
      rw [sum_add_distrib, e1, col] at e
      change 1 + univ.sum (fun x => d x y) = k + 1 at e
      omega
    have ex2 := ih d dr dc
    cases ex2; rename_i f eh
    have hf := eh.1
    have he := eh.2
    refine Exists.intro (Fin.cases p f) (And.intro ?_ ?_)
    . intro i
      cases i using Fin.cases
      . exact ip
      . exact hf _
    . intro x y
      rw [Fin.sum_univ_succ]
      change (if p x = y then 1 else 0) + univ.sum (fun i => if f i x = y then 1 else 0) = _
      rw [he, plus]
end Counts

-- Duplicate the rectangular table, transpose it and fill column deficits.
section Scheduling
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
def tally {I : Type} [Fintype I] (f : I -> A -> B) (a : A) (b : B) :=
  univ.sum (fun i => if f i a = b then 1 else 0)

theorem rounds (r : Nat) (c : A -> B -> Nat)
    (row : forall x, univ.sum (c x) = r)
    (col : forall y, univ.sum (fun x => c x y) <= r) :
    exists f : Fin r -> A -> B, (forall i, Function.Injective (f i)) /\
      forall x y, tally f x y = c x y := by
  classical
  let d : Sum A B -> Sum A B -> Nat
    | .inl _, .inl _ => 0
    | .inl a, .inr b => c a b
    | .inr b, .inl a => c a b
    | .inr b, .inr z => if b = z then r - univ.sum (fun a => c a b) else 0
  have symm (x y) : d x y = d y x := by
    cases x <;> cases y <;> try rfl
    rename_i b z
    by_cases e : b = z
    . rw [e]
    . simp [d, e, Ne.symm e]
  have dr (x) : univ.sum (d x) = r := by
    rw [Fintype.sum_sum_type]
    cases x
    . rename_i a
      simpa [d] using row a
    . rename_i b
      change univ.sum (fun a => c a b) + univ.sum
        (fun z => if b = z then r - univ.sum (fun a => c a b) else 0) = _
      rw [sum_ite_eq, if_pos (mem_univ b)]
      exact Nat.add_sub_of_le (col b)
  have dc (y) : univ.sum (fun x => d x y) = r := by
    simp_rw [fun x => symm x y]
    exact dr y
  cases decompose r d dr dc; rename_i g h
  have toB (i : Fin r) (a : A) : exists b : B, g i (.inl a) = .inr b := by
    cases eq : g i (.inl a)
    . rename_i x
      have hh := h.2 (.inl a) (.inl x)
      have ub := single_le_sum (s := univ)
        (f := fun j => if g j (.inl a) = .inl x then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      dsimp only at ub
      rw [hh, if_pos eq] at ub
      exact False.elim (Nat.not_succ_le_zero 0 ub)
    . exact Exists.intro _ rfl
  choose f hf using toB
  refine Exists.intro f (And.intro ?_ ?_)
  . intro i a a' e
    have w : g i (.inl a) = g i (.inl a') := by rw [hf, hf, e]
    exact Sum.inl.inj (h.1 i w)
  . intro a b
    have eq := h.2 (.inl a) (.inr b)
    simp only [hf, Sum.inr.injEq] at eq
    exact eq
end Scheduling

section Signals
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
variable {r : Nat}

omit [Fintype A] in
theorem rows (f : Fin r -> A -> B) (a : A) :
    univ.sum (tally f a) = r := by
  unfold tally
  rw [sum_comm]
  simp

omit [Fintype A] [Fintype B] in
theorem used (f : Fin r -> A -> B) (i : Fin r) (a : A) :
    tally f a (f i a) > 0 := by
  have ub := single_le_sum (s := univ)
    (f := fun j => if f j a = f i a then 1 else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  simp only [if_true] at ub
  exact ub

-- The dispatcher must be able to name an injection that omits any failed seat.
-- d valid symbols for each failure allow up to d-1 known unavailable symbols.
def plans (menu : A -> Finset B) (m d : Nat) : Prop :=
  exists f : Fin m -> A -> B, (forall i, Function.Injective (f i)) /\
    (forall i a, Membership.mem (menu a) (f i a)) /\
    forall b, d <= (univ.filter (fun i => Not (Membership.mem (univ.image (f i)) b))).card

omit [Fintype B] in
theorem book (f : Fin r -> A -> B) (inj : forall i, Function.Injective (f i)) (b : B) :
    univ.sum (fun a => tally f a b) +
      (univ.filter (fun i => Not (Membership.mem (univ.image (f i)) b))).card = r := by
  classical
  let w := fun i a => if f i a = b then 1 else (0 : Nat)
  let empty := fun i => Not (Membership.mem (univ.image (f i)) b)
  have one (i : Fin r) :
      univ.sum (w i) + (if empty i then 1 else 0) = 1 := by
    by_cases h : empty i
    . rw [if_pos h]
      have zero : univ.sum (w i) = 0 := by
        apply sum_eq_zero
        intro a ha
        exact if_neg (fun e => h (mem_image.mpr (Exists.intro a (And.intro ha e))))
      rw [zero]
    . rw [if_neg h]
      cases mem_image.mp (not_not.mp h); rename_i a ha
      have hh := ha.2
      subst b
      simp only [w, (inj i).eq_iff, sum_ite_eq', mem_univ, if_true, add_zero]
  have t := sum_const_nat (fun i (_ : Membership.mem univ i) => one i)
  rw [sum_add_distrib, sum_boole, card_univ, Fintype.card_fin, Nat.cast_id, mul_one] at t
  unfold tally
  rw [sum_comm]
  exact t


theorem publicReserve (menu : A -> Finset B) (m d : Nat) (hd : d <= m) :
    plans menu m d <-> forall g : Finset A,
      g.card * m <= (g.biUnion menu).card * (m-d) := by
  classical
  constructor
  . intro h
    cases h; rename_i f hf
    apply countSupport (tally f) _ _ _ (rows f)
    . intro b
      have t := book f hf.1 b
      have e := hf.2.2 b
      omega
    . intro a b h
      by_contra ne
      have hz : tally f a b = 0 := by
        apply sum_eq_zero
        intro i _
        apply if_neg
        intro e
        apply ne
        rw [<- e]
        exact hf.2.1 i a
      omega
  . intro cut
    let L := (univ : Finset (Fin m))
    let T := (univ : Finset (Fin (m-d)))
    let copies := fun z : Prod A (Fin m) => (menu z.1).product T
    have lift : forall u : Finset (Prod A (Fin m)), u.card <= (u.biUnion copies).card := by
      intro u
      let g := u.image Prod.fst
      have ub : u.card <= (g.product L).card := by
        apply card_le_card
        intro z hz
        exact mem_product.mpr (And.intro (mem_image_of_mem _ hz) (mem_univ _))
      have lb : ((g.biUnion menu).product T).card <= (u.biUnion copies).card := by
        apply card_le_card
        intro x hx
        have hp := mem_product.mp hx
        cases mem_biUnion.mp hp.1; rename_i a ha
        cases mem_image.mp ha.1; rename_i z hz
        have e : z.1 = a := hz.2
        subst a
        exact mem_biUnion.mpr (Exists.intro z
          (And.intro hz.1 (mem_product.mpr (And.intro ha.2 hp.2))))
      have e1 : (g.product L).card = g.card * m := by
        have e := card_product g L
        rw [show L.card = m from by simp [L]] at e
        exact e
      have e2 : ((g.biUnion menu).product T).card = (g.biUnion menu).card * (m-d) := by
        have e := card_product (g.biUnion menu) T
        rw [show T.card = m-d from by simp [T]] at e
        exact e
      rw [e1] at ub
      rw [e2] at lb
      exact ub.trans ((cut g).trans lb)
    cases (all_card_le_biUnion_card_iff_existsInjective' copies).mp lift
    rename_i g hg
    let p := fun i a => (g (a,i)).1
    have loadBound (b : B) : univ.sum (fun a => tally p a b) <= m-d := by
      let W := (univ : Finset (Prod A (Fin m))).filter (fun z => (g z).1 = b)
      have h : W.card <= T.card := by
        apply card_le_card_of_injOn (fun z => (g z).2)
        . intro z _
          exact mem_univ (g z).2
        . intro z hz w hw hEq
          exact hg.1 (Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) hEq)
      have e : W.card = univ.sum (fun a => tally p a b) := by
        unfold W tally p
        rw [card_filter, <- univ_product_univ, sum_product]
      rw [e] at h
      simpa [T] using h
    cases rounds m (tally p) (rows p)
      (fun b => (loadBound b).trans (Nat.sub_le m d))
    rename_i f hf
    refine Exists.intro f (And.intro hf.1 (And.intro ?_ ?_))
    . intro i a
      have pos := used f i a
      rw [hf.2] at pos
      by_contra ne
      have hz : tally p a (f i a) = 0 := by
        apply sum_eq_zero
        intro j _
        apply if_neg
        intro e
        have mem : Membership.mem (menu a) (p j a) :=
          (mem_product.mp (hg.2 (a,j))).1
        rw [e] at mem
        exact ne mem
      omega
    . intro b
      have t := book f hf.1 b
      simp_rw [hf.2] at t
      have e := loadBound b
      omega

end Signals

section Exercise
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

-- Public symbol only. One failed seat or none. No status input at a traveler.
def oneLoss (menu : A -> Finset B) (m : Nat) :=
  exists f : Fin m -> A -> B, (forall i, Function.Injective (f i)) /\
    (forall i a, Membership.mem (menu a) (f i a)) /\
    forall lost : Finset B, lost.card <= 1 ->
      exists i, forall a, Not (Membership.mem lost (f i a))

theorem oneLossIff (menu : A -> Finset B) (m : Nat) (hm : 0 < m) :
    oneLoss menu m <-> forall g : Finset A,
      g.card * m <= (g.biUnion menu).card * (m-1) := by
  rw [<- publicReserve menu m 1 hm]
  constructor
  . intro h
    cases h; rename_i f hf
    refine Exists.intro f (And.intro hf.1 (And.intro hf.2.1 ?_))
    intro b
    cases hf.2.2 (singleton b) (by simp); rename_i i hi
    apply card_pos.mpr
    refine Exists.intro i (mem_filter.mpr (And.intro (mem_univ i) ?_))
    intro e
    cases mem_image.mp e; rename_i a ha
    exact hi a (mem_singleton.mpr ha.2)
  . intro h
    cases h; rename_i f hf
    refine Exists.intro f (And.intro hf.1 (And.intro hf.2.1 ?_))
    intro lost small
    by_cases nonempty : lost.Nonempty
    . have he := Nat.le_antisymm small (card_pos.mpr nonempty)
      cases card_eq_one.mp he; rename_i b hb
      subst lost
      cases card_pos.mp (hf.2.2 b); rename_i i hi
      refine Exists.intro i ?_
      intro a e
      exact (mem_filter.mp hi).2 (mem_image.mpr
        (Exists.intro a (And.intro (mem_univ a) (mem_singleton.mp e))))
    . rw [not_nonempty_iff_eq_empty.mp nonempty]
      exact Exists.intro (Fin.mk 0 hm) (fun _ => notMem_empty _)

-- Different observation model. A traveler sees only whether its own primary
-- has failed. The common backup is outside the primary range.
omit [Fintype A] [Fintype B] in
theorem privateFallback (menu : A -> Finset B) (seat : A -> B) (spare : B)
    (inj : Function.Injective seat) (apart : forall a, Not (seat a = spare))
    (eligible : forall a, Membership.mem (menu a) (seat a) /\ Membership.mem (menu a) spare)
    (lost : Finset B) (small : lost.card <= 1) :
    let f := fun a => if Membership.mem lost (seat a) then spare else seat a
    Function.Injective f /\ forall a, Membership.mem (menu a) (f a) /\
      Not (Membership.mem lost (f a)) := by
  dsimp only
  have same := card_le_one.mp small
  constructor
  . intro a b eq
    by_cases ha : Membership.mem lost (seat a)
    . by_cases hb : Membership.mem lost (seat b)
      . exact inj (same _ ha _ hb)
      . simp only [if_pos ha, if_neg hb] at eq
        exact False.elim (apart b eq.symm)
    . by_cases hb : Membership.mem lost (seat b)
      . simp only [if_neg ha, if_pos hb] at eq
        exact False.elim (apart a eq)
      . simp only [if_neg ha, if_neg hb] at eq
        exact inj eq
  . intro a
    split
    . rename_i ha
      exact And.intro (eligible a).2 (fun h => apart a (same _ ha _ h))
    . rename_i ha
      exact And.intro (eligible a).1 ha
end Exercise

end Dispatch
