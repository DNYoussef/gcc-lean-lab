import Linking
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section
namespace LocalSeat
open Finset

variable {A B I : Type}

-- One distinct primary per person. All other seats are reserves.
def place [DecidableEq A] [DecidableEq B] (plan : A -> I -> B) (s : Finset (Sum A B))
    (j : I) (a : A) : Sum A B :=
  if Membership.mem s (Sum.inl a) then Sum.inr (plan a j) else Sum.inl a

def usable [DecidableEq A] [DecidableEq B] (plan : A -> I -> B)
    (s : Finset (Sum A B)) (j : I) : Prop :=
  Function.Injective (place plan s j) /\
    forall a, Not (Membership.mem s (place plan s j a))

def name (plan : A -> I -> B) : Sum A B -> I -> B
  | Sum.inl a => plan a
  | Sum.inr b => fun _ => b

def apart (plan : A -> I -> B) (s : Finset (Sum A B)) (j : I) : Prop :=
  forall x, Membership.mem s x -> forall y, Membership.mem s y ->
    name plan x j = name plan y j -> x = y

-- Failed primary seats need distinct reserves. Failed reserves occupy
-- their own labels, so separation also excludes sending anyone to them.
theorem exactRow [DecidableEq A] [DecidableEq B] (plan : A -> I -> B)
    (s : Finset (Sum A B)) (j : I) : usable plan s j <-> apart plan s j := by
  constructor
  . intro h x hx y hy eq
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        change plan a j = plan b j at eq
        exact congrArg Sum.inl (h.1 (by simp [place, hx, hy, eq]))
      | inr b =>
        change plan a j = b at eq
        exact False.elim (h.2 a (by simpa [place, hx, eq] using hy))
    | inr a =>
      cases y with
      | inl b =>
        change a = plan b j at eq
        exact False.elim (h.2 b (by simpa [place, hy, <- eq] using hx))
      | inr b =>
        change a = b at eq
        exact congrArg Sum.inr eq
  . intro h
    constructor
    . intro a b eq
      by_cases ha : Membership.mem s (Sum.inl a)
      . by_cases hb : Membership.mem s (Sum.inl b)
        . simp only [place, ha, hb, if_true, Sum.inr.injEq] at eq
          exact Sum.inl.inj (h _ ha _ hb eq)
        . simp [place, ha, hb] at eq
      . by_cases hb : Membership.mem s (Sum.inl b) <;> simp [place, ha, hb] at eq
        exact eq
    . intro a e
      by_cases ha : Membership.mem s (Sum.inl a)
      . simp only [place, ha, if_true] at e
        cases h _ ha _ e rfl
      . simp [place, ha] at e

def covers [DecidableEq A] [DecidableEq B] (plan : A -> I -> B)
    (k : Nat) (dead : Finset I) : Prop :=
  forall s : Finset (Sum A B), s.card <= k ->
    exists j : I, Not (Membership.mem dead j) /\ usable plan s j

theorem family [DecidableEq A] [DecidableEq B] (plan : A -> I -> B)
    (k : Nat) (dead : Finset I) :
    covers plan k dead <-> forall s : Finset (Sum A B), s.card <= k ->
    exists j : I, Not (Membership.mem dead j) /\ apart plan s j := by
  simp only [covers, exactRow]

theorem pairs [DecidableEq A] [DecidableEq B] (plan : A -> I -> B)
    (dead : Finset I) (live : exists j, Not (Membership.mem dead j)) :
    covers plan 2 dead <-> forall x y, Not (x = y) ->
      exists j : I, Not (Membership.mem dead j) /\
        Not (name plan x j = name plan y j) := by
  rw [family]
  constructor
  . intro h x y ne
    cases h {x,y} card_le_two
    rename_i i t
    exact Exists.intro i (And.intro t.1
      (fun eq => ne (t.2 x (by simp) y (by simp) eq)))
  . intro h s hs
    by_cases small : s.card <= 1
    . cases live
      rename_i i hi
      exact Exists.intro i (And.intro hi (fun x hx y hy _ => card_le_one.mp small x hx y hy))
    have two : s.card = 2 := by omega
    cases card_eq_two.mp two; rename_i x hx
    cases hx; rename_i y hy
    cases h _ _ hy.1; rename_i i hi
    refine Exists.intro i (And.intro hi.1 ?_)
    rw [hy.2]
    intro u hu v hv eq
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    . rfl
    . exact False.elim (hi.2 eq)
    . exact False.elim (hi.2 eq.symm)
    . rfl

theorem distance [Fintype I] [DecidableEq A] [DecidableEq B] [DecidableEq I]
    (plan : A -> I -> B) (d : Nat) (bound : d <= Fintype.card I) :
    (forall dead : Finset I, dead.card < d -> covers plan 2 dead) <->
    forall x y, Not (x = y) ->
      d <= (univ.filter (fun j => Not (name plan x j = name plan y j))).card := by
  constructor
  . intro h x y xy
    let w := univ.filter (fun j => Not (name plan x j = name plan y j))
    by_contra! small
    have live : exists j, Not (Membership.mem w j) := by
      by_contra! all
      have hsub : HasSubset.Subset univ w := fun j _ => all j
      have hle := card_le_card hsub
      rw [card_univ] at hle
      change w.card < d at small
      omega
    cases (pairs plan w live).mp (h w small) x y xy
    rename_i j hj
    exact hj.1 (mem_filter.mpr (And.intro (mem_univ j) hj.2))
  . intro h dead bad
    have live : exists j, Not (Membership.mem dead j) := by
      by_contra! all
      have hsub : HasSubset.Subset univ dead := fun j _ => all j
      have hle := card_le_card hsub
      rw [card_univ] at hle
      omega
    apply (pairs plan dead live).mpr
    intro x y xy
    by_contra neg
    have sub : HasSubset.Subset
        (univ.filter (fun j => Not (name plan x j = name plan y j))) dead := by
      intro j hj
      by_contra missing
      exact neg (Exists.intro j (And.intro missing (mem_filter.mp hj).2))
    exact Nat.not_le_of_lt bad ((h x y xy).trans (card_le_card sub))

theorem names [Nonempty I] [DecidableEq A] [DecidableEq B] (plan : A -> I -> B) :
    covers plan 2 ({} : Finset I) <-> Function.Injective (name plan) := by
  have live : exists i : I, Not (Membership.mem ({} : Finset I) i) := by
    cases (inferInstance : Nonempty I); rename_i i
    exact Exists.intro i (notMem_empty _)
  rw [pairs _ _ live]
  constructor
  . intro h x y e
    by_contra ne
    cases h _ _ ne
    rename_i j hj
    exact hj.2 (congrFun e j)
  . intro h x y xy
    by_contra all
    apply xy
    apply h
    funext j
    by_contra ne
    exact all (Exists.intro j (And.intro (notMem_empty _) ne))

def okWord (menu : Finset B) (w : I -> B) : Prop :=
  (forall i, Membership.mem menu (w i)) /\ forall b : B, Not (w = fun _ => b)

theorem columns [Nonempty I] [DecidableEq A] [DecidableEq B] (plan : A -> I -> B)
    (menu : A -> Finset B) :
    (covers plan 2 ({} : Finset I) /\ forall a i, Membership.mem (menu a) (plan a i)) <->
      Function.Injective plan /\ forall a, okWord (menu a) (plan a) := by
  rw [names]
  constructor
  . intro h
    exact And.intro (fun a b eq => Sum.inl.inj (show (Sum.inl a : Sum A B) = Sum.inl b from h.1 eq))
      (fun a => And.intro (h.2 a) (fun b eq => by
        have fail : (Sum.inl a : Sum A B) = Sum.inr b := h.1 eq
        cases fail))
  . intro h
    refine And.intro ?_ (fun a => (h.2 a).1)
    intro x y eq
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (h.1 eq)
      | inr b => exact False.elim ((h.2 a).2 b eq)
    | inr a =>
      cases y with
      | inl b => exact False.elim ((h.2 b).2 a eq.symm)
      | inr b =>
        cases (inferInstance : Nonempty I); rename_i i
        exact congrArg Sum.inr (congrFun eq i)

variable [Fintype A] [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq A]
    [DecidableEq I] [Nonempty I]

def words (I : Type) [Fintype I] [DecidableEq I] (menu : Finset B) : Finset (I -> B) := by
  classical
  exact univ.filter (okWord menu)

theorem menus (menu : A -> Finset B) :
    (exists plan : A -> I -> B, covers plan 2 ({} : Finset I) /\
       forall a i, Membership.mem (menu a) (plan a i)) <->
      forall s : Finset A, s.card <= (s.biUnion (fun a => words I (menu a))).card := by
  classical
  rw [all_card_le_biUnion_card_iff_existsInjective']
  simp only [columns, words, mem_filter, mem_univ, true_and]

theorem wordCount :
    (words I (univ : Finset B)).card =
      Fintype.card B ^ Fintype.card I - Fintype.card B := by
  classical
  let repeatSeat : B -> I -> B := fun b _ => b
  have inj : Function.Injective repeatSeat := by
    cases (inferInstance : Nonempty I); rename_i i
    exact fun _ _ eq => congrFun eq i
  have eq : words I (univ : Finset B) = univ \ (univ.image repeatSeat) := by
    ext w
    simp [words, okWord, repeatSeat, eq_comm]
  rw [eq, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ inj,
      card_univ, card_univ, Fintype.card_fun]

theorem capacity :
    (exists plan : A -> I -> B, covers plan 2 ({} : Finset I)) <->
    Fintype.card A <= Fintype.card B ^ Fintype.card I - Fintype.card B := by
  have h := menus (I:=I) (fun _ : A => (univ : Finset B))
  simp only [mem_univ, implies_true, and_true] at h
  rw [h, <- wordCount]
  constructor
  . intro rule
    have le := rule univ
    rw [card_univ] at le
    apply le.trans
    apply card_le_card
    intro w hw
    cases mem_biUnion.mp hw
    rename_i a ha
    exact ha.2
  . intro bound s
    by_cases ne : s.Nonempty
    . cases ne; rename_i a ha
      refine ((card_le_univ s).trans bound).trans (card_le_card ?_)
      exact fun w hw => mem_biUnion.mpr (Exists.intro a (And.intro ha hw))
    . simp [not_nonempty_iff_eq_empty.mp ne]

theorem countSeats (n s m : Nat) (pos : 0 < m) :
    (exists plan : Fin n -> Fin m -> Fin s, covers plan 2 ({} : Finset (Fin m))) <->
    n <= s^m - s := by
  letI : Nonempty (Fin m) := Nonempty.intro (Fin.mk 0 pos)
  rw [capacity]
  simp


section Price
open Linking Manuscript Frontier.Reserve Revision

theorem eight : capital (schedule 8) = 160/3 := by
  norm_num [schedule, capital, cutoff, year, max_def]

theorem nine : capital (schedule 9) = 60 := by
  norm_num [schedule, capital, cutoff, year, max_def]

def served {J : Type} [Fintype J] (v : J -> Real) (m : Nat) : Prop :=
  exists b : Nat, subscribed (schedule (6+b)) v /\
    exists plan : Fin 6 -> Fin m -> Fin b, covers plan 2 ({} : Finset (Fin m))

theorem sixTwo {J : Type} [Fintype J] (v : J -> Real) (pos : forall j, 0 <= v j) :
    served v 2 <-> 60 <= total v := by
  constructor
  . intro h
    cases h; rename_i b hb
    have low : 3 <= b := by
      have hq := (countSeats 6 b 2 (by decide)).mp hb.2
      by_contra lt
      have casesB : b = 0 \/ b = 1 \/ b = 2 := by omega
      rcases casesB with e | e | e <;> subst b <;> norm_num at hq
    have kb : (9 : Real) <= ((6+b : Nat) : Real) := by
      exact_mod_cast (show 9 <= 6+b by omega)
    have floor := priceFloor (6+b)
    have cp : 0 < capital (schedule (6+b)) := by linarith
    have cap := (financedPath _ v cp pos).mp hb.1
    linarith
  . intro h
    refine Exists.intro 3 (And.intro ?_ ((countSeats 6 3 2 (by decide)).mpr (by decide)))
    change subscribed (schedule 9) v
    exact (financedPath _ v (by rw [nine]; norm_num) pos).mpr (by rw [nine]; exact h)

theorem sixThree {J : Type} [Fintype J] (v : J -> Real) (pos : forall j, 0 <= v j) :
    served v 3 <-> 160/3 <= total v := by
  constructor
  . intro h
    cases h; rename_i b hb
    have low : 2 <= b := by
      have hq := (countSeats 6 b 3 (by decide)).mp hb.2
      by_contra lt
      have casesB : b = 0 \/ b = 1 := by omega
      rcases casesB with e | e <;> subst b <;> norm_num at hq
    have kb : (8 : Real) <= ((6+b : Nat) : Real) := by
      exact_mod_cast (show 8 <= 6+b by omega)
    have floor := priceFloor (6+b)
    have cp : 0 < capital (schedule (6+b)) := by linarith
    have cap := (financedPath _ v cp pos).mp hb.1
    linarith
  . intro h
    refine Exists.intro 2 (And.intro ?_ ((countSeats 6 2 3 (by decide)).mpr (by decide)))
    change subscribed (schedule 8) v
    exact (financedPath _ v (by rw [eight]; norm_num) pos).mpr (by rw [eight]; exact h)

end Price
end LocalSeat
