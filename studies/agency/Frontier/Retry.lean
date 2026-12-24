import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card

/- A deadline in whole attempts, all individually affordable together.
   Success terminates. Until then every answer is just failure. A policy
   reads the number of failures. Repeating a provider is allowed. -/
set_option autoImplicit false
namespace Frontier.Retry
open Finset

variable {P : Type} [DecidableEq P] {n : Nat}

def wins (choose : Fin n -> P) (k : Nat) :=
  forall down : Finset P, down.card <= k -> exists i, Not (Membership.mem down (choose i))

theorem exactTest (choose : Fin n -> P) (k : Nat) :
    wins choose k <-> k < (univ.image choose).card := by
  constructor
  . intro h
    by_contra! le
    cases h _ le; rename_i i no
    exact no (mem_image.mpr (Exists.intro i (And.intro (mem_univ i) rfl)))
  . intro h down small
    by_contra! fail
    have sub : forall p, Membership.mem (univ.image choose) p -> Membership.mem down p := by
      intro p hp
      cases mem_image.mp hp; rename_i i hi
      rw [<- hi.2]
      exact fail i
    exact (not_le_of_gt h) ((card_le_card (fun {p} a => sub p a)).trans small)

theorem deadline (choose : Fin n -> P) {k : Nat} (h : wins choose k) : k < n := by
  have bound := lt_of_lt_of_le ((exactTest choose k).mp h) card_image_le
  simpa using bound

theorem independent (choose : Fin n -> P) (inj : Function.Injective choose) (k : Nat) :
    wins choose k <-> k < n := by
  rw [exactTest, card_image_of_injective _ inj]
  simp

omit [DecidableEq P] in
theorem sharedPort (n : Nat) (p : P) :
    Not (wins (fun _ : Fin n => p) 1) := by
  intro h
  cases h {p} (by simp); rename_i i hi
  exact hi (by simp)

-- Adaptive outage after the next attempt is known.
omit [DecidableEq P] in
theorem moving (choose : Fin n -> P) :
    exists down : Fin n -> Finset P, forall i,
      (down i).card = 1 /\ Membership.mem (down i) (choose i) := by
  exact Exists.intro (fun i => {choose i}) (fun i => by simp)

end Frontier.Retry
