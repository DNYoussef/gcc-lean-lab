import Intervals
import Mathlib.Tactic.IntervalCases

/-! Missing events remove all incident records. A corrupted directed
comparison changes the flag "incomparable" at one ordered pair. We do
not assume the received flags are symmetric or transitive. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Damage
open Finset Observer.Intervals

variable {E : Type} [PartialOrder E] [DecidableLE E] [DecidableEq E]

def flags (s : Finset E) : Finset (Prod E E) :=
  s.offDiag.filter (fun p => Not (p.1 <= p.2) /\ Not (p.2 <= p.1))

omit [DecidableEq E] in
theorem flags_card (s : Finset E) : (flags s).card = apart s := by
  have eq : flags s = (SProd.sprod s s).filter
      (fun p => Not (p.2 <= p.1) /\ Not (p.1 <= p.2)) := by
    ext p
    simp only [flags,mem_filter,mem_offDiag,mem_product]
    constructor
    . intro h
      exact And.intro (And.intro h.1.1 h.1.2.1) h.2.symm
    . intro h
      have ne : Ne p.1 p.2 := fun e => h.2.2 e.le
      exact And.intro (And.intro h.1.1 (And.intro h.1.2 ne)) h.2.symm
  rw [eq,apart]
  simpa only [sum_boole,Nat.cast_id] using
    (sum_product (s := s) (t := s) (f := fun p : Prod E E =>
      if Not (p.2 <= p.1) /\ Not (p.1 <= p.2) then (1 : Nat) else 0))

def lost (n m : Nat) := (n*n-n) - (m*m-m)

theorem erasure {s w : Finset E} (sub : Subset s w) :
    apart s <= apart w /\ apart w <= apart s + lost w.card s.card := by
  rw [<- flags_card, <- flags_card]
  have h : Subset (flags s) (flags w) := by
    intro p hp
    have f := mem_filter.mp hp
    exact mem_filter.mpr (And.intro (offDiag_mono sub f.1) f.2)
  have d : Subset (flags w \ flags s) (w.offDiag \ s.offDiag) := by
    intro p hp
    have r := mem_sdiff.mp hp
    have f := mem_filter.mp r.1
    exact mem_sdiff.mpr (And.intro f.1 (fun hs => r.2 (mem_filter.mpr (And.intro hs f.2))))
  have c := card_le_card d
  rw [card_sdiff_of_subset h,card_sdiff_of_subset (offDiag_mono sub),
    offDiag_card,offDiag_card] at c
  exact And.intro (card_le_card h) (by unfold lost; omega)

/-- Total count of false positives and false negatives. -/
def errors (r : Finset (Prod E E)) (s : Finset E) :=
  (r \ flags s).card + (flags s \ r).card

theorem count_bounds {s w : Finset E} (sub : Subset s w)
    (r : Finset (Prod E E)) {d : Nat} (hd : errors r s <= d) :
    r.card <= apart w + d /\ apart w <= r.card + d + lost w.card s.card := by
  have l := erasure sub
  have h := card_sdiff_add_card_inter r (flags s)
  have k := card_sdiff_add_card_inter (flags s) r
  rw [inter_comm, flags_card] at k
  unfold errors at hd
  omega

/-- A necessary test on a proposed unsigned squared interval. n is the
full event count, m the survivor count, r the received flag count. -/
def fits (n m r d q : Nat) : Prop :=
  2*r <= n*q + 2*d /\ n*q <= 2*(r + d + lost n m)

theorem unique {n m r d p q : Nat} (x : fits n m r d p) (y : fits n m r d q)
    (budget : 2 * (2*d + lost n m) < n) : p = q := by
  unfold fits at x y
  have step {i j : Nat} (lt : i < j) : n*i+n <= n*j := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left n lt
  rcases lt_trichotomy p q with h | h | h
  . have := step h
    omega
  . exact h
  . have := step h
    omega


/-- Exact record count on a grid. Use counts of ticks including both
endpoints. Each direction contributes one fewer steps than ticks. -/
theorem mass (x y : Grid) :
    let w := uIcc x y
    w.card * (((uIcc x.1 y.1).card - 1) * ((uIcc x.2 y.2).card - 1)) =
      2 * apart w := by
  let u := uIcc x.1 y.1
  let v := uIcc x.2 y.2
  have hu : 1 <= u.card := card_pos.mpr nonempty_uIcc
  have hv : 1 <= v.card := card_pos.mpr nonempty_uIcc
  have ar := accounting (SProd.sprod u v)
  rw [card_product] at ar
  change (SProd.sprod u v).card * ((u.card-1) * (v.card-1)) =
    2 * apart (SProd.sprod u v)
  rw [card_product]
  have rr := rectangle u v
  generalize u.card = a at *
  generalize v.card = b at *
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [Nat.succ_sub_one] at *
      nlinarith only [ar,rr]

/-- The count test applies to any ordered sample inside the known grid. -/
theorem sound {x y : Grid} {s : Finset Grid} (sub : Subset s (uIcc x y))
    (r : Finset (Prod Grid Grid)) {d : Nat} (hd : errors r s <= d) :
    fits (uIcc x y).card s.card r.card d
      (((uIcc x.1 y.1).card - 1) * ((uIcc x.2 y.2).card - 1)) := by
  have bounds := count_bounds sub r hd
  unfold fits
  have h := mass x y
  dsimp only at h
  rw [h]
  omega

/-- Any incomparable neighbor must differ on both axes. Charge both
directions to an erased endpoint, never more than twice the area. -/
theorem incident {x y : Grid} {s : Finset Grid} (sub : Subset s (uIcc x y)) :
    apart (uIcc x y) <= apart s + ((uIcc x y).card - s.card) *
      (2 * (((uIcc x.1 y.1).card - 1) * ((uIcc x.2 y.2).card - 1))) := by
  let w := uIcc x y
  let u := uIcc x.1 y.1
  let v := uIcc x.2 y.2
  let box (p : Grid) := SProd.sprod (u.erase p.1) (v.erase p.2)
  let incidentTo (p : Grid) := Union.union (SProd.sprod ({p} : Finset Grid) (box p))
    (SProd.sprod (box p) ({p} : Finset Grid))
  have bound := card_biUnion_le_card_mul (w \ s) incidentTo
    (2 * ((u.card-1)*(v.card-1))) (by
      intro p hp
      have pm : Membership.mem (SProd.sprod u v) p := (mem_sdiff.mp hp).1
      have m := mem_product.mp pm
      unfold incidentTo box
      apply le_trans (card_union_le _ _)
      simp only [card_product,card_singleton,card_erase_of_mem m.1,
        card_erase_of_mem m.2,one_mul,mul_one,two_mul,le_refl])
  have cover : Subset (flags w \ flags s) ((w \ s).biUnion incidentTo) := by
    intro z hz
    have inw := mem_filter.mp (mem_sdiff.mp hz).1
    have both := mem_offDiag.mp inw.1
    have ha : Membership.mem (SProd.sprod u v) z.1 := both.1
    have hb : Membership.mem (SProd.sprod u v) z.2 := both.2.1
    have diff : Ne z.1.1 z.2.1 /\ Ne z.1.2 z.2.2 := by
      have g := inw.2
      simp only [Prod.le_def] at g
      omega
    apply mem_biUnion.mpr
    by_cases left : Membership.mem s z.1
    . have right : Not (Membership.mem s z.2) := fun h =>
        (mem_sdiff.mp hz).2 (mem_filter.mpr (And.intro
          (mem_offDiag.mpr (And.intro left (And.intro h both.2.2))) inw.2))
      refine Exists.intro z.2 (And.intro (mem_sdiff.mpr (And.intro hb right)) ?_)
      simp [incidentTo,box,mem_product.mp ha,diff.1,diff.2]
    . refine Exists.intro z.1 (And.intro (mem_sdiff.mpr (And.intro ha left)) ?_)
      simp [incidentTo,box,mem_product.mp hb,Ne.symm diff.1,Ne.symm diff.2]
  have card := (card_le_card cover).trans bound
  have h : Subset (flags s) (flags w) := by
    intro p hp
    have f := mem_filter.mp hp
    exact mem_filter.mpr (And.intro (offDiag_mono sub f.1) f.2)
  rw [card_sdiff_of_subset h,card_sdiff_of_subset sub,flags_card,flags_card] at card
  rw [Nat.add_comm]
  exact Nat.sub_le_iff_le_add.mp card

theorem tight {x y : Grid} {s : Finset Grid} (sub : Subset s (uIcc x y))
    (r : Finset (Prod Grid Grid)) {d : Nat} (hd : errors r s <= d) :
    let n := (uIcc x y).card
    let q := ((uIcc x.1 y.1).card - 1) * ((uIcc x.2 y.2).card - 1)
    2*r.card <= n*q + 2*d /\ n*q <= 2*(r.card + d + (n-s.card) * (2*q)) := by
  have u := incident sub
  have l := count_bounds sub r hd
  have k := (count_bounds (Subset.refl s) r hd).2
  simp only [lost,Nat.sub_self, Nat.add_zero] at k
  have h := mass x y
  dsimp only at h
  dsimp only
  rw [h]
  omega

/-- Classify possible step products when the complete window has 14 events. -/
theorem shape (a b : Nat) (f : (a+1)*(b+1) = 14) : a*b = 0 \/ a*b = 6 := by
  have h : a <= 13 := by nlinarith
  interval_cases a <;> omega

/-- One loss and fourteen wrong directed comparisons can coexist.
The marked endpoints' sign is a separate observation. -/
theorem fourteen {x y : Grid} {s : Finset Grid} (sub : Subset s (uIcc x y))
    (n : (uIcc x y).card = 14) (m : s.card = 13)
    (r : Finset (Prod Grid Grid)) (hd : errors r s <= 14) :
    abs (square (chart x) (chart y)) = if 14 < r.card then 6 else 0 := by
  let q := ((uIcc x.1 y.1).card - 1) * ((uIcc x.2 y.2).card - 1)
  have a : q = 0 \/ q = 6 := by
    apply shape
    rw [Nat.sub_add_cancel (card_pos.mpr nonempty_uIcc),
      Nat.sub_add_cancel (card_pos.mpr nonempty_uIcc), <- card_uIcc_prod, n]
  have t := tight sub r hd
  change 2*r.card <= (uIcc x y).card*q + 2*14 /\
    (uIcc x y).card*q <= 2*(r.card + 14 + ((uIcc x y).card-s.card)*(2*q)) at t
  rw [n,m] at t
  have val : (14 : Nat) * q = 2 * apart (uIcc x y) := by
    have e := mass x y
    dsimp only at e
    rw [n] at e
    exact e
  have value := from_incomparability (uIcc x y) x y id (fun _ _ => Iff.rfl) (by simp)
  simp only [id_eq,n] at value
  rw [value]
  split
  . rw [show apart (uIcc x y) = 42 by omega]
    norm_num
  . rw [show apart (uIcc x y) = 0 by omega]
    norm_num

/-- Raising the error budget to fifteen would fail for any decoder that
uses only the reported total. Delete one event in each complete grid. -/
theorem sharp :
    let flat := (uIcc (0,0) (0,13) : Finset Grid).erase (0,1)
    let wide := (uIcc (0,0) (1,6) : Finset Grid).erase (1,0)
    flat.card = 13 /\ wide.card = 13 /\
    abs (square (chart (0,0)) (chart (0,13))) = 0 /\
    abs (square (chart (0,0)) (chart (1,6))) = 6 /\
    Exists fun r : Finset (Prod Grid Grid) => Exists fun t : Finset (Prod Grid Grid) =>
      Subset r flat.offDiag /\ Subset t wide.offDiag /\
      r.card = 15 /\ t.card = 15 /\ errors r flat = 15 /\ errors t wide = 15 := by
  intro flat wide
  have f : flat.card = 13 := by decide +kernel
  have g : wide.card = 13 := by decide +kernel
  have h : (flags flat).card = 0 := by decide +kernel
  have z : (flags wide).card = 30 := by decide +kernel
  refine And.intro f (And.intro g (And.intro (by norm_num [chart,square])
    (And.intro (by norm_num [chart,square]) ?_)))
  cases exists_subset_card_eq (show 15 <= flat.offDiag.card by rw [offDiag_card,f]; decide)
  rename_i r hr
  cases exists_subset_card_eq (show 15 <= (flags wide).card by omega)
  rename_i t ht
  refine Exists.intro r (Exists.intro t (And.intro hr.1
    (And.intro (ht.1.trans (filter_subset _ _)) (And.intro hr.2 (And.intro ht.2 ?_)))))
  rw [errors,errors,card_eq_zero.mp h,sdiff_empty,empty_sdiff,
    sdiff_eq_empty_iff_subset.mpr ht.1,card_sdiff_of_subset ht.1,hr.2,ht.2,z]
  decide

end Observer.Damage
#print axioms Observer.Damage.sharp
#print axioms Observer.Damage.flags_card
#print axioms Observer.Damage.erasure
#print axioms Observer.Damage.count_bounds
#print axioms Observer.Damage.unique
#print axioms Observer.Damage.mass
#print axioms Observer.Damage.sound
#print axioms Observer.Damage.incident
#print axioms Observer.Damage.tight
#print axioms Observer.Damage.shape
#print axioms Observer.Damage.fourteen
