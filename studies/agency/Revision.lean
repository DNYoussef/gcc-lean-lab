import Bridges
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Carse.Cooperation
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section
namespace Revision
open Finset

section Exits
variable {Person Seat : Type} [Finite Person] [DecidableEq Seat]

-- Each traveler uses one seat. A dispatcher sees the failed seats first.
def reassign (menu : Person -> Finset Seat) (k : Nat) :=
  forall down : Finset Seat, down.card <= k ->
    exists f : Person -> Seat, Function.Injective f /\
      forall p, Membership.mem (SDiff.sdiff (menu p) down) (f p)

theorem sharedReserve (menu : Person -> Finset Seat) (k : Nat) :
    reassign menu k <-> forall group : Finset Person, group.Nonempty ->
      group.card + k <= (group.biUnion menu).card := by
  have residual (down : Finset Seat) (s : Finset Person) :
      s.biUnion (fun p => SDiff.sdiff (menu p) down) =
        SDiff.sdiff (s.biUnion menu) down := by
    ext x
    simp only [mem_sdiff, mem_biUnion]
    constructor
    . intro hp0; cases hp0; rename_i p hp
      exact And.intro (Exists.intro p (And.intro hp.1 hp.2.1)) hp.2.2
    . intro hh; have hx := hh.2; cases hh.1; rename_i p hp
      exact Exists.intro p (And.intro hp.1 (And.intro hp.2 hx))
  unfold reassign
  constructor
  . intro h s hs
    let u := s.biUnion menu
    cases exists_subset_card_eq (min_le_right k u.card); rename_i d hd
    have small : d.card <= k := hd.2.trans_le (min_le_left _ _)
    have bound := (all_card_le_biUnion_card_iff_existsInjective'
      (fun p => SDiff.sdiff (menu p) d)).mpr (h d small) s
    rw [residual, card_sdiff_of_subset hd.1] at bound
    have pos : 0 < s.card := card_pos.mpr hs
    change s.card <= u.card - d.card at bound
    change s.card + k <= u.card
    have eq : d.card = min k u.card := hd.2
    omega
  . intro h d small
    apply (all_card_le_biUnion_card_iff_existsInjective'
      (fun p => SDiff.sdiff (menu p) d)).mp
    intro s
    rw [residual]
    apply le_trans _ (le_card_sdiff d (s.biUnion menu))
    by_cases hs : s.Nonempty
    . have bound := h s hs
      omega
    . simp [not_nonempty_iff_eq_empty.mp hs]

-- Each traveler may switch among k+1 assigned seats. No cross-traveler sharing.
def exclusive (menu : Person -> Finset Seat) (k : Nat) :=
  exists f : Prod Person (Fin (k+1)) -> Seat, Function.Injective f /\
    forall z, Membership.mem (menu z.1) (f z)

theorem exclusiveReserve (menu : Person -> Finset Seat) (k : Nat) :
    exclusive menu k <-> forall group : Finset Person,
      group.card * (k+1) <= (group.biUnion menu).card := by
  classical
  letI := Fintype.ofFinite Person
  have size (s : Finset Person) :
      (s.product (univ : Finset (Fin (k+1)))).card = s.card * (k+1) := by
    have eq := card_product s (univ : Finset (Fin (k+1)))
    rw [card_univ, Fintype.card_fin] at eq
    exact eq
  let t := fun z : Prod Person (Fin (k+1)) => menu z.1
  change (exists f : Prod Person (Fin (k+1)) -> Seat, Function.Injective f /\ forall z, Membership.mem (t z) (f z)) <-> _
  rw [<- all_card_le_biUnion_card_iff_existsInjective']
  constructor
  . intro h s
    have bound := h (s.product (univ : Finset (Fin (k+1))))
    rw [size] at bound
    apply bound.trans
    apply card_le_card
    intro a ha
    cases mem_biUnion.mp ha; rename_i z hz
    exact mem_biUnion.mpr (Exists.intro z.1 (And.intro (mem_product.mp hz.1).1 hz.2))
  . intro h s
    have sub : forall z, Membership.mem s z ->
        Membership.mem ((s.image Prod.fst).product (univ : Finset (Fin (k+1)))) z := by
      intro z hz
      exact mem_product.mpr (And.intro (mem_image_of_mem _ hz) (mem_univ _))
    have bound := card_le_card (fun {z} hz => sub z hz)
    rw [size] at bound
    apply (bound.trans (h (s.image Prod.fst))).trans
    apply card_le_card
    intro a ha
    cases mem_biUnion.mp ha; rename_i p hp
    cases mem_image.mp hp.1; rename_i z hz
    apply mem_biUnion.mpr
    refine Exists.intro z (And.intro hz.1 ?_)
    unfold t
    rw [hz.2]
    exact hp.2
end Exits

section Signers
open Carse.Cooperation
variable {W I R A Message : Type}

-- All signers receive the same public symbol. On a restricted set,
-- they may use local rules chosen for that set. No world outside it matters.
def feasibleOn (obs : I -> W -> R) (ok : W -> A -> Prop) (U : W -> Prop) :=
  exists f : W -> A, (forall w, U w -> ok w (f w)) /\
    forall i, exists d : R -> A, forall w, U w -> d (obs i w) = f w

theorem publicCode (obs : I -> W -> R) (ok : W -> A -> Prop) (send : W -> Message) :
    (exists f, Implementable (fun i w => (obs i w, send w)) f /\ forall w, ok w (f w)) <->
    forall U : W -> Prop, (exists m, forall w, U w -> send w = m) ->
      feasibleOn obs ok U := by
  constructor
  . intro h U hc
    cases h; rename_i f hf
    cases hc; rename_i m hm
    refine Exists.intro f (And.intro (fun w _ => hf.2 w) ?_)
    intro i
    cases hf.1 i; rename_i d hd
    apply Exists.intro (fun r => d (r,m))
    intro w hw
    rw [<- hm w hw]
    exact hd w
  . intro h
    have each (m : Message) := h (fun w => send w = m)
      (Exists.intro m (fun _ hw => hw))
    choose f hf using each
    refine Exists.intro (fun w => f (send w) w) (And.intro ?_
      (fun w => (hf (send w)).1 w rfl))
    intro i
    choose d hd using fun m => (hf m).2 i
    exact Exists.intro (fun r => d r.2 r.1) (fun w => hd (send w) w rfl)

-- Two alternating partitions on the path 0,...,n.
def station (i : Bool) (j : Nat) := if i then (j+1)/2 else j/2
def views (n : Nat) (i : Bool) (w : Fin (n+1)) := station i w.val
def ends (n : Nat) (w : Fin (n+1)) (a : Bool) :=
  (w.val = 0 -> a = false) /\ (w.val = n -> a = true)

theorem minimalPath (n : Nat) (U : Fin (n+1) -> Prop) :
    feasibleOn (views n) (ends n) U <-> exists cut, Not (U cut) := by
  classical
  constructor
  . intro h
    by_contra! full
    cases h; rename_i f hf
    have constant (m : Nat) (hm : m <= n) :
        f (Fin.mk m (by omega)) = false := by
      induction m with
      | zero => exact (hf.1 _ (full _)).1 rfl
      | succ m ih =>
        let a : Fin (n+1) := Fin.mk m (by omega)
        let b : Fin (n+1) := Fin.mk (m+1) (by omega)
        have pair : exists i, views n i a = views n i b := by
          by_cases ev : m % 2 = 0
          . apply Exists.intro false
            simp only [views, station, a, b, Bool.false_eq_true, if_false]
            omega
          . apply Exists.intro true
            simp only [views, station, a, b, if_true]
            omega
        cases pair; rename_i i hi
        cases hf.2 i; rename_i d hd
        change f b = false
        rw [<- hd b (full b), <- hi, hd a (full a)]
        exact ih (by omega)
    have last := (hf.1 (Fin.mk n (Nat.lt_succ_self n)) (full _)).2 rfl
    exact Bool.false_ne_true ((constant n (le_refl n)).symm.trans last)
  . intro h
    cases h; rename_i c absent
    have apart (x : Fin (n+1)) (hx : U x) : x.val < c.val \/ c.val < x.val :=
      lt_or_gt_of_ne (fun he => absent (Eq.mp (congrArg U (Fin.ext he)) hx))
    refine Exists.intro (fun w => decide (c.val < w.val)) (And.intro ?_ ?_)
    . intro w hw
      have split := apart w hw
      constructor
      . intro hw0
        exact decide_eq_false (by omega)
      . intro hwn
        exact decide_eq_true (by omega)
    . intro i
      refine Exists.intro (fun r => decide (c.val < if i then 2*r else 2*r+1)) ?_
      intro w hw
      have split := apart w hw
      cases i <;> simp [views, station] <;> omega

-- The sender need only know whether this is the middle world.
-- It gives the same answer at the two endpoints.
theorem revealingMiddle :
    exists f, Implementable (fun i w => (views 2 i w, decide (w.val = 1))) f /\
      forall w, ends 2 w (f w) := by
  apply (publicCode (views 2) (ends 2) (fun w => decide (w.val = 1))).mpr
  intro U h
  cases h; rename_i m hm
  apply (minimalPath 2 U).mpr
  cases m
  . exact Exists.intro 1 (fun u => Bool.false_ne_true (hm _ u).symm)
  . exact Exists.intro 0 (fun u => Bool.false_ne_true (hm _ u))
end Signers

section Failures
open Frontier.Survival
variable {W I : Type} [DecidableEq I]

-- risk w E B permits visible erasures E and hidden bad interfaces B.
-- Reports include the visible erasures. Hidden faults may differ by world.
def fieldReport (s : Finset I) (x : W -> I -> Real) (err : I -> Real)
    (risk : W -> Finset I -> Finset I -> Prop)
    (w : W) (r : Prod (Finset I) (I -> Real)) :=
  exists b, risk w r.1 b /\ Carse.Channel.fits s r.1 b (x w) r.2 err

-- Without this separate coverage test an impossible world emits no report.
omit [DecidableEq I] in
theorem totalFieldReport (s : Finset I) (x : W -> I -> Real) (err : I -> Real)
    (risk : W -> Finset I -> Finset I -> Prop)
    (he : forall i, 0 <= err i) (w : W) :
    (exists r, fieldReport s x err risk w r) <-> exists er bad, risk w er bad := by
  constructor
  . intro h
    cases h; rename_i r hr
    cases hr; rename_i b hb
    exact Exists.intro r.1 (Exists.intro b hb.1)
  . intro h
    cases h; rename_i e hx
    cases hx; rename_i b hb
    refine Exists.intro (e,x w) (Exists.intro b (And.intro hb ?_))
    intro i _ _ _
    simpa using he i

theorem riskCover (s : Finset I) (x : W -> I -> Real) (err : I -> Real)
    (risk : W -> Finset I -> Finset I -> Prop)
    (he : forall i, 0 <= err i) (lo hi : W -> Real) :
    Safe (fieldReport s x err risk) (fun w a => lo w <= a /\ a <= hi w) <->
    forall u v, hi v < lo u -> forall E B C, risk u E B -> risk v E C ->
      Not (Subset (Carse.Channel.separated s (x u) (x v) err)
        (Union.union E (Union.union B C))) := by
  rw [intervals]
  constructor
  . intro rule u v bad E B C hb hc cover
    have one (i : I) : exists z : Real,
        Membership.mem s i -> Not (Membership.mem E i) ->
        (Not (Membership.mem B i) -> abs (z - x u i) <= err i) /\
        (Not (Membership.mem C i) -> abs (z - x v i) <= err i) := by
      by_cases left : Membership.mem B i
      . exact Exists.intro (x v i) (fun _ _ =>
          And.intro (fun h => False.elim (h left)) (fun _ => by simpa using he i))
      by_cases right : Membership.mem C i
      . exact Exists.intro (x u i) (fun _ _ =>
          And.intro (fun _ => by simpa using he i) (fun h => False.elim (h right)))
      refine Exists.intro ((x u i + x v i) / 2) ?_
      intro hs keep
      have close : abs (x u i - x v i) <= 2*err i := by
        by_contra! far
        have mem := cover (mem_filter.mpr (And.intro hs far))
        simp [keep, left, right] at mem
      have bound := abs_le.mp close
      constructor <;> intro <;> rw [abs_le] <;> constructor <;> linarith
    choose y hy using one
    apply (not_le_of_gt bad)
    exact rule u v (E,y)
      (Exists.intro B (And.intro hb (fun i h e => (hy i h e).1)))
      (Exists.intro C (And.intro hc (fun i h e => (hy i h e).2)))
  . intro test u v r left right
    cases left; rename_i B hb
    cases right; rename_i C hc
    apply le_of_not_gt
    intro bad
    apply test u v bad r.1 B C hb.1 hc.1
    intro i hi'
    by_contra omitted
    simp only [mem_union,not_or] at omitted
    have hs := (mem_filter.mp hi').1
    have b1 := abs_le.mp (hb.2 i hs omitted.1 omitted.2.1)
    have b2 := abs_le.mp (hc.2 i hs omitted.1 omitted.2.2)
    apply not_le_of_gt (mem_filter.mp hi').2
    rw [abs_le]
    constructor <;> linarith
end Failures

section Financing
open Manuscript Frontier.Reserve

variable {Sponsor Person Seat : Type} [Fintype Sponsor] [Finite Person] [DecidableEq Seat]

-- This section uses the principal-only refund game, without a bonus.
def subscribed (ys : List Year) (v : Sponsor -> Real) :=
  exists c, feasible ys (total c) /\ nash (capital ys) v c

-- Necessary first-year test for either shock. Later obligations can bind.
-- A seat counts only if its cost is included in the first-year required spend (y shock).need.
omit [Finite Person] in
theorem capacityBill (y : Year) (ys : List Year) (v : Sponsor -> Real)
    (hv : forall i, 0 <= v i) (pos : 0 < capital (y :: ys))
    (paid : subscribed (y :: ys) v) (shock : Bool) (group : Finset Person)
    (menu : Person -> Finset Seat) (bill : Nat) (p : Real) (rate : 0 <= p)
    (cost : p * ((group.biUnion menu).card : Real) <= (y shock).need)
    (size : bill <= (group.biUnion menu).card) :
    2 * (y shock).floor + p * (bill : Real) <=
      (y shock).income + (y shock).rate * total v := by
  have stock := (financedPath _ _ pos hv).mp paid
  have safe := (exactCapital _ _).mpr stock
  rw [feasible] at safe
  cases safe shock; rename_i spend h
  have m := h.1.2.2
  unfold half at m
  have bound := mul_le_mul_of_nonneg_left
    (show (bill : Real) <= ((group.biUnion menu).card : Real) by exact_mod_cast size) rate
  linarith only [h.1.2.1, cost, m, bound]

theorem sharedBill (y : Year) (ys : List Year) (v : Sponsor -> Real)
    (hv : forall i, 0 <= v i) (pos : 0 < capital (y :: ys))
    (paid : subscribed (y :: ys) v) (shock : Bool) (g : Finset Person) (ng : g.Nonempty)
    (menu : Person -> Finset Seat) (k : Nat) (p : Real) (rate : 0 <= p)
    (cost : p * ((g.biUnion menu).card : Real) <= (y shock).need)
    (service : reassign menu k) :
    2 * (y shock).floor + p * ((g.card + k : Nat) : Real) <=
      (y shock).income + (y shock).rate * total v :=
  capacityBill y ys v hv pos paid shock g menu _ p rate cost
    ((sharedReserve menu k).mp service g ng)

theorem exclusiveBill (y : Year) (ys : List Year) (v : Sponsor -> Real)
    (hv : forall i, 0 <= v i) (pos : 0 < capital (y :: ys))
    (paid : subscribed (y :: ys) v) (shock : Bool) (g : Finset Person)
    (menu : Person -> Finset Seat) (k : Nat) (p : Real) (rate : 0 <= p)
    (cost : p * ((g.biUnion menu).card : Real) <= (y shock).need)
    (service : exclusive menu k) :
    2 * (y shock).floor + p * ((g.card * (k+1) : Nat) : Real) <=
      (y shock).income + (y shock).rate * total v :=
  capacityBill y ys v hv pos paid shock g menu _ p rate cost
    ((exclusiveReserve menu k).mp service g)

end Financing

section Grid
-- A bid is an integer number of ticks. A successful tick costs q marks.
-- A failed tick is refunded and earns p marks from an outside underwriter.
-- V is the nonnegative project value in marks. Only this section has a bonus.
def gain (p q K V rest b : Int) :=
  if K <= rest + b then V - q*b else p*b

def best (p q K V totalBid c : Int) :=
  0 <= c /\ c <= K /\ forall b, 0 <= b -> b <= K ->
    gain p q K V (totalBid - c) b <= gain p q K V (totalBid - c) c

theorem atTarget (p q K V c : Int) (hp : 0 < p) (hq : 0 < q) (hv : 0 <= V) :
    best p q K V K c <-> 0 <= c /\ c <= K /\ c*(p+q) <= V+p := by
  unfold best gain
  constructor
  . intro h
    refine And.intro h.1 (And.intro h.2.1 ?_)
    by_cases z : c = 0
    . rw [z, zero_mul]
      omega
    have test := h.2.2 (c-1) (by omega) (by omega)
    rw [if_neg (by omega), if_pos (by omega)] at test
    linarith
  . intro h
    refine And.intro h.1 (And.intro h.2.1 ?_)
    intro b _ _
    rw [if_pos (show K <= K-c+c by omega)]
    split
    . exact sub_le_sub_left (mul_le_mul_of_nonneg_left (by omega) hq.le) _
    . have := mul_le_mul_of_nonneg_left (show b <= c-1 by omega) hp.le
      linarith [h.2.2]

theorem oneShort (p q K V c : Int) (hp : 0 < p) (hq : 0 < q) (fits : c < K) :
    best p q K V (K-1) c <-> 0 <= c /\ V-q <= c*(p+q) := by
  unfold best gain
  constructor
  . intro h
    refine And.intro h.1 ?_
    have test := h.2.2 (c+1) (by omega) (by omega)
    rw [if_pos (by omega), if_neg (by omega)] at test
    linarith
  . intro h
    refine And.intro h.1 (And.intro fits.le ?_)
    intro b _ _
    rw [if_neg (show Not (K <= K-1-c+c) by omega)]
    split
    . have := mul_le_mul_of_nonneg_left (show c+1 <= b by omega) hq.le
      linarith [h.2]
    . exact mul_le_mul_of_nonneg_left (by omega) hp.le

-- If the total exceeds K, pick a positive contributor to witness failure.
-- If nobody contributes, any one bidder tests the deviation to one tick.
theorem onlyTotals (p q K V t c : Int) (hp : 0 < p) (hq : 0 < q)
    (active : 0 < c \/ t = 0) (le : c <= t) (h : best p q K V t c) :
    K-1 <= t /\ t <= K := by
  have cap := h.2.1
  have bot := h.1
  constructor
  . by_contra! hi
    have more := h.2.2 (c+1) (by omega) (by omega)
    unfold gain at more
    rw [if_neg (by omega), if_neg (by omega)] at more
    linarith
  . by_contra! hi
    have less := h.2.2 (c-1) (by omega) (by omega)
    unfold gain at less
    rw [if_pos (by omega), if_pos (by omega)] at less
    linarith

variable {J : Type} [Fintype J]

def stable (p q K : Int) (V bid : J -> Int) :=
  forall j, best p q K (V j) (Finset.sum univ bid) (bid j)

theorem twoTotals [Nonempty J] (p q K : Int) (V bid : J -> Int)
    (hp : 0 < p) (hq : 0 < q) (h : stable p q K V bid) :
    Finset.sum univ bid = K \/ Finset.sum univ bid = K-1 := by
  have positive : forall j, 0 <= bid j := fun j => (h j).1
  have pick : exists j, 0 < bid j \/ Finset.sum univ bid = 0 := by
    by_cases z : Finset.sum univ bid = 0
    . exact Exists.intro (Classical.arbitrary J) (Or.inr z)
    cases exists_ne_zero_of_sum_ne_zero z; rename_i j both
    have ne := both.2
    exact Exists.intro j (Or.inl (lt_of_le_of_ne (positive j) (Ne.symm ne)))
  cases pick; rename_i j active
  have le : bid j <= Finset.sum univ bid :=
    single_le_sum (fun i _ => positive i) (mem_univ j)
  have := onlyTotals _ _ _ _ _ _ hp hq active le (h j)
  omega

-- Split a whole number into integer parts respecting caps.
omit [Fintype J] in
theorem splitTotal (s : Finset J) (limit : J -> Int)
    (nonneg : forall j, 0 <= limit j) (t : Int) (lo : 0 <= t) (hi : t <= Finset.sum s limit) :
    exists f : J -> Int, Finset.sum s f = t /\ forall j, 0 <= f j /\ f j <= limit j := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    simp at hi
    exact Exists.intro (fun _ => 0) (And.intro (by simp; omega)
      (fun j => And.intro le_rfl (nonneg j)))
  | @insert i s fresh ih =>
    rw [sum_insert fresh] at hi
    have ok := nonneg i
    have slack := sum_nonneg (s := s) (f := limit) (fun j _ => nonneg j)
    let a := min (limit i) t
    have a0 : 0 <= a := le_min ok lo
    have ax : a <= limit i := min_le_left _ _
    have atr : a <= t := min_le_right _ _
    have rem : t-a <= Finset.sum s limit := by
      change t <= limit i + Finset.sum s limit at hi
      change 0 <= Finset.sum s limit at slack
      by_cases h : limit i <= t
      . unfold a; rw [min_eq_left h]; omega
      . unfold a; rw [min_eq_right (le_of_not_ge h)]; omega
    cases ih (t-a) (by omega) rem; rename_i f both
    have fst := both.1
    have bounds := both.2
    refine Exists.intro (fun j => if j = i then a else f j) (And.intro ?_ ?_)
    . rw [sum_insert fresh, if_pos rfl]
      have eq : Finset.sum s (fun j => if j = i then a else f j) = Finset.sum s f := by
        apply sum_congr rfl
        intro j hj
        exact if_neg (by intro ji; exact fresh (Eq.mp (congrArg (fun k => Membership.mem s k) ji) hj))
      rw [eq, fst]
      omega
    . intro j
      by_cases eq : j = i
      . subst j
        simp only
        exact And.intro a0 ax
      . simp only [if_neg eq]
        exact bounds j

-- Funded profiles exist exactly when the individual caps add to enough.
theorem atTargetExists (p q K : Int) (V : J -> Int) (hp : 0 < p)
    (hq : 0 < q) (pos : 0 < K) (hv : forall j, 0 <= V j) :
    (exists bid, stable p q K V bid /\ Finset.sum univ bid = K) <->
    K <= Finset.sum univ (fun j => (V j+p)/(p+q)) := by
  have den : 0 < p+q := by omega
  constructor
  . intro ex
    cases ex; rename_i bid h
    have cap (j : J) : bid j <= (V j+p)/(p+q) := by
      have bestAt := h.1 j
      rw [h.2, atTarget _ _ _ _ _ hp hq (hv j)] at bestAt
      exact (Int.le_ediv_iff_mul_le den).mpr bestAt.2.2
    exact le_trans h.2.ge (sum_le_sum (fun j _ => cap j))
  . intro enough
    have good (j : J) : 0 <= (V j+p)/(p+q) :=
      Int.ediv_nonneg (add_nonneg (hv j) hp.le) den.le
    cases splitTotal univ _ good K pos.le enough; rename_i bid h
    refine Exists.intro bid (And.intro ?_ h.1)
    intro j
    rw [h.1, atTarget _ _ _ _ _ hp hq (hv j)]
    have le : bid j <= Finset.sum univ bid :=
      single_le_sum (fun i _ => (h.2 i).1) (mem_univ j)
    exact And.intro (h.2 j).1 (And.intro (le.trans h.1.le)
      ((Int.le_ediv_iff_mul_le den).mp (h.2 j).2))

-- Smallest stable bid in the one-tick-short profile, rounded upward.
def floorBid (p q V : Int) := max 0 (-((q-V)/(p+q)))

theorem floorTest (p q V c : Int) (hp : 0 < p) (hq : 0 < q) :
    floorBid p q V <= c <-> 0 <= c /\ V-q <= c*(p+q) := by
  have d := Int.le_ediv_iff_mul_le (a := -c) (b := q-V) (show 0 < p+q by omega)
  rw [neg_mul] at d
  unfold floorBid
  omega

-- With any one contributor available, surplus above the lower bounds can
-- be assigned to that contributor. At K-1 no bid can reach K by itself.
theorem oneShortExists [Nonempty J] (p q K : Int) (V : J -> Int)
    (hp : 0 < p) (hq : 0 < q) :
    (exists bid, stable p q K V bid /\ Finset.sum univ bid = K-1) <->
    Finset.sum univ (fun j => floorBid p q (V j)) <= K-1 := by
  classical
  let L := fun j => floorBid p q (V j)
  have nonneg (j : J) : 0 <= L j := le_max_left _ _
  constructor
  . intro ex
    cases ex; rename_i bid h
    have bound (j : J) : L j <= bid j := by
      have le : bid j <= Finset.sum univ bid :=
        single_le_sum (fun i _ => (h.1 i).1) (mem_univ j)
      have atBid := h.1 j
      rw [h.2, oneShort _ _ _ _ _ hp hq (by have := h.2; omega)] at atBid
      exact (floorTest _ _ _ _ hp hq).mpr atBid
    exact le_trans (sum_le_sum (fun j _ => bound j)) h.2.le
  . intro enough
    let i := Classical.arbitrary J
    let extra := K-1-Finset.sum univ L
    let bid := fun j => L j + if i = j then extra else 0
    have total : Finset.sum univ bid = K-1 := by
      unfold bid
      rw [sum_add_distrib, Finset.sum_ite_eq, if_pos (mem_univ i)]
      change Finset.sum univ L + extra = K-1
      unfold extra; omega
    have bound (j : J) : L j <= bid j := by
      have el : 0 <= extra := sub_nonneg.mpr enough
      unfold bid
      split <;> omega
    refine Exists.intro bid (And.intro ?_ total)
    intro j
    have le : bid j <= Finset.sum univ bid :=
      single_le_sum (fun k _ => le_trans (nonneg k) (bound k)) (mem_univ j)
    rw [total, oneShort _ _ _ _ _ hp hq (by omega)]
    exact (floorTest _ _ _ _ hp hq).mp (bound j)


-- Three project values, 9, 8 and 7, with m ticks per unit. A failed
-- pledge earns one mark per tick, so the bonus rate is 1/q.
def worth (q m : Int) : Fin 3 -> Int := ![q*(9*m), q*(8*m), q*(7*m)]
def equilibrium (q m : Int) := stable 1 q (20*m) (worth q m)

theorem worthPositive (q m : Int) (hq : 0 < q) (hm : 0 < m) :
    forall j, 0 <= worth q m j := by
  intro j
  have cases3 : j = 0 \/ j = 1 \/ j = 2 := by omega
  rcases cases3 with h | h | h <;> rw [h] <;> simp [worth] <;>
    exact mul_nonneg hq.le (by omega)

def tickCap (v : Int) := (5*v+1)/6

theorem capsSum (m : Int) :
    tickCap (9*m) + tickCap (8*m) + tickCap (7*m) =
      if m % 6 = 0 then 20*m else 20*m-1 := by
  unfold tickCap
  have decomp : m = 6*(m/6) + m%6 := (Int.mul_ediv_add_emod m 6).symm
  have cases6 : m%6 = 0 \/ m%6 = 1 \/ m%6 = 2 \/ m%6 = 3 \/ m%6 = 4 \/ m%6 = 5 := by omega
  rcases cases6 with h | h | h | h | h | h <;> split <;> omega


-- There exists a funded pure equilibrium precisely at the listed resolutions.
theorem capacityProfile (m : Int) (hm : 0 < m) :
    (exists bid, equilibrium 5 m bid /\ Finset.sum univ bid = 20*m) <-> m%6 = 0 := by
  unfold equilibrium
  rw [atTargetExists _ _ _ _ (by decide) (by decide) (by omega)
    (worthPositive _ _ (by decide) hm), Fin.sum_univ_three]
  change 20*m <= tickCap (9*m) + tickCap (8*m) + tickCap (7*m) <-> _
  rw [capsSum]
  split <;> omega

theorem shortProfile (m : Int) (hm : 0 < m) :
    (exists bid, equilibrium 5 m bid /\ Finset.sum univ bid = 20*m-1) <-> Not (m%6 = 0) := by
  unfold equilibrium
  rw [oneShortExists _ _ _ _ (by decide) (by decide), Fin.sum_univ_three]
  simp [floorBid, worth]
  have decomp : m = 6*(m/6) + m%6 := (Int.mul_ediv_add_emod m 6).symm
  have cases6 : m%6 = 0 \/ m%6 = 1 \/ m%6 = 2 \/ m%6 = 3 \/ m%6 = 4 \/ m%6 = 5 := by omega
  rcases cases6 with h | h | h | h | h | h <;> omega

theorem resolution (m : Int) (hm : 0 < m) :
    (exists bid, equilibrium 5 m bid) /\
    forall bid, equilibrium 5 m bid -> (20*m <= Finset.sum univ bid <-> m%6 = 0) := by
  have yes := capacityProfile m hm
  have no := shortProfile m hm
  constructor
  . by_cases ok : m%6 = 0
    . cases yes.mpr ok; rename_i bid h
      exact Exists.intro bid h.1
    . cases no.mpr ok; rename_i bid h
      exact Exists.intro bid h.1
  . intro bid h
    cases twoTotals 1 5 (20*m) (worth 5 m) bid (by decide) (by decide) h with
    | inl exactTotal =>
      have := yes.mp (Exists.intro bid (And.intro h exactTotal))
      omega
    | inr short =>
      have := no.mp (Exists.intro bid (And.intro h short))
      omega

-- A strictly smaller bonus. On the unit grid both outcomes occur.
-- At (7,6,6) the sponsor valuing success at eight is indifferent about topping up.
-- All finer grids eliminate the unfunded pure equilibrium.
theorem interior (m : Int) (hm : 0 < m) :
    (exists bid, equilibrium 6 m bid /\ Finset.sum univ bid = 20*m) /\
    ((exists bid, equilibrium 6 m bid /\ Finset.sum univ bid = 20*m-1) <-> m = 1) := by
  unfold equilibrium
  rw [atTargetExists _ _ _ _ (by decide) (by decide) (by omega)
    (worthPositive _ _ (by decide) hm), oneShortExists _ _ _ _ (by decide) (by decide),
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp [floorBid, worth]
  have decomp : m = 7*(m/7) + m%7 := (Int.mul_ediv_add_emod m 7).symm
  have cases7 : m%7 = 0 \/ m%7 = 1 \/ m%7 = 2 \/ m%7 = 3 \/ m%7 = 4 \/ m%7 = 5 \/
      m%7 = 6 := by omega
  rcases cases7 with h | h | h | h | h | h | h <;> omega

end Grid


section OutsideSupport
-- The probability of an outside intervention is only bounded above by cap.
-- Its direction may be favorable to either side. Margins are peace less bid.
def supportMargin (base favorable adverse activity hostile : Real) :=
  (1-activity)*base + activity*((1-hostile)*favorable + hostile*adverse)

def survives (base favorable adverse cap : Real) :=
  forall t h, 0 <= t -> t <= cap -> 0 <= h -> h <= 1 ->
    0 < supportMargin base favorable adverse t h

theorem extremes (base favorable adverse cap : Real) (cc : 0 <= cap) :
    survives base favorable adverse cap <->
    0 < base /\ 0 < (1-cap)*base + cap*favorable /\ 0 < (1-cap)*base + cap*adverse := by
  constructor
  . intro test
    have a := test 0 0 le_rfl cc le_rfl zero_le_one
    have b := test cap 0 cc le_rfl le_rfl zero_le_one
    have c := test cap 1 cc le_rfl zero_le_one le_rfl
    unfold supportMargin at a b c
    exact And.intro (by linarith) (And.intro (by linarith) (by linarith))
  . intro tests t h ht low hh hi
    have bound (d : Real) (endpt : 0 < (1-cap)*base + cap*d) :
        0 < (1-t)*base + t*d := by
      rcases le_total base d with p | p
      . linarith [tests.1, mul_nonneg ht (sub_nonneg.mpr p)]
      . linarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr p)]
    have y := bound favorable tests.2.1
    have z := bound adverse tests.2.2
    unfold supportMargin
    rcases le_total favorable adverse with p | p
    . linarith [mul_nonneg (mul_nonneg ht hh) (sub_nonneg.mpr p)]
    . linarith [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hi)) (sub_nonneg.mpr p)]

-- Ex ante, before intervention is known, for the leading owner at budget one.
-- Python checks the calibration and other coalitions.
theorem earlySupport (cap : Real) (cc : 0 <= cap) :
    survives (18-46*(8/22)) (18-46*(8/26)) (18-46*(12/26)) cap <-> cap < 13/46 := by
  rw [extremes _ _ _ _ cc]
  constructor
  . intro h
    linarith [h.2.2]
  . intro h
    exact And.intro (by norm_num) (And.intro (by linarith) (by linarith))

end OutsideSupport

end Revision
