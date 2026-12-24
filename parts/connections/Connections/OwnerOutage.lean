import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin

/-! Reassignment after the loss of every seat controlled by one owner. -/
namespace Connections.OwnerOutage
open Finset

variable {Person Seat Owner : Type} [DecidableEq Seat] [DecidableEq Owner]
  (menu : Person -> Finset Seat) (owner : Seat -> Owner)

/-- Count distinct seats in the group's menu lost together. -/
def lost (g : Finset Person) (o : Owner) :=
  ((g.biUnion menu).filter (fun b => owner b = o)).card

/-- New seats are protected from the modeled failures and usable by everyone. -/
def available (n : Nat) (o : Owner) (a : Person) : Finset (Sum Seat (Fin n)) :=
  ((menu a).filter (fun b => Not (owner b = o))).disjSum univ

/-- A dispatcher observes the failed owner before assigning distinct seats. -/
def serves (n : Nat) :=
  forall o, exists f : Person -> Sum Seat (Fin n), Function.Injective f /\
    forall a, Membership.mem (available menu owner n o a) (f a)

private theorem pool (n : Nat) (o : Owner) (g : Finset Person) (hg : g.Nonempty) :
    g.biUnion (available menu owner n o) =
    ((g.biUnion menu).filter (fun b => Not (owner b = o))).disjSum univ := by
  ext b
  cases b with
  | inl b =>
    simp only [available, mem_biUnion, inl_mem_disjSum, mem_filter]
    constructor
    . intro h
      exact And.intro (Exists.intro h.choose
        (And.intro h.choose_spec.1 h.choose_spec.2.1)) h.choose_spec.2.2
    . intro h
      exact Exists.intro h.1.choose
        (And.intro h.1.choose_spec.1 (And.intro h.1.choose_spec.2 h.2))
  | inr b =>
    simp only [available, mem_biUnion, inr_mem_disjSum, mem_univ, and_true]
    exact iff_true_intro hg

/-- Each group must have room for its travelers and its largest single-owner loss. -/
theorem concentration [Finite Person] (n : Nat) :
    serves menu owner n <-> forall o (g : Finset Person),
      g.card + lost menu owner g o <= (g.biUnion menu).card + n := by
  unfold serves
  apply forall_congr'
  intro o
  rw [<- all_card_le_biUnion_card_iff_existsInjective']
  apply forall_congr'
  intro g
  by_cases hg : g.Nonempty
  . rw [pool menu owner n o g hg, card_disjSum, card_univ, Fintype.card_fin]
    have total := card_filter_add_card_filter_not (s := g.biUnion menu) (fun b => owner b = o)
    unfold lost
    omega
  . simp [not_nonempty_iff_eq_empty.mp hg, lost]

/-- The largest seat deficit over all owner and group combinations, truncated at zero. -/
def spares [Fintype Person] [DecidableEq Person] [Fintype Owner] : Nat :=
  univ.sup fun o => univ.sup fun g : Finset Person =>
    g.card + lost menu owner g o - (g.biUnion menu).card

theorem exactSpares [Fintype Person] [DecidableEq Person] [Fintype Owner] (n : Nat) :
    serves menu owner n <-> spares menu owner <= n := by
  rw [concentration]
  simp only [spares, Finset.sup_le_iff, mem_univ, forall_const]
  apply forall_congr'
  intro o
  apply forall_congr'
  intro g
  omega

/-- For unrestricted menus the entire population is the tightest group. -/
theorem common [Fintype Person] [Nonempty Person] (seats : Finset Seat) (n : Nat) :
    serves (fun _ : Person => seats) owner n <-> forall o,
      Fintype.card Person + (seats.filter (fun b => owner b = o)).card <= seats.card + n := by
  have allSeats (g : Finset Person) (hg : g.Nonempty) :
      g.biUnion (fun _ => seats) = seats := by
    ext b
    simp only [mem_biUnion]
    exact Iff.intro (fun h => h.choose_spec.2)
      (fun h => Exists.intro hg.choose (And.intro hg.choose_spec h))
  rw [concentration]
  constructor
  . intro h o
    have ok := h o univ
    unfold lost at ok
    rwa [allSeats univ univ_nonempty, card_univ] at ok
  . intro h o g
    by_cases hg : g.Nonempty
    . unfold lost
      rw [allSeats g hg]
      exact le_trans (Nat.add_le_add_right (card_le_univ g) _) (h o)
    . simp [not_nonempty_iff_eq_empty.mp hg, lost]

def shared (b : Fin 3) : Bool := decide (b.val < 2)

/-- With two travelers, three seats and distinct owners, one loss is tolerable. -/
theorem independent : serves (fun _ : Bool => (univ : Finset (Fin 3))) id 0 := by
  rw [common]
  decide

/-- Even with shared ownership a lone traveler still has a seat. -/
theorem alone : serves (fun _ : Unit => (univ : Finset (Fin 3))) shared 0 := by
  rw [common]
  decide

/-- With the same shared ownership, exactly one protected spare is necessary and sufficient. -/
theorem repair (n : Nat) :
    serves (fun _ : Bool => (univ : Finset (Fin 3))) shared n <-> 1 <= n := by
  rw [common]
  have counts : forall o, (univ.filter (fun b => shared b = o)).card =
      if o then 2 else 1 := by decide
  simp only [counts, card_univ, Fintype.card_fin, Fintype.card_bool, Bool.forall_bool]
  simp
  omega

end Connections.OwnerOutage
