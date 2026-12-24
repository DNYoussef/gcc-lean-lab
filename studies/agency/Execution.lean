import Revision

/- Exclusive backups are useful only with a way to choose a live seat.
   The local observation consists of the working indices in one's own block.
   No traveler sees the working indices of another traveler. -/
set_option autoImplicit false
noncomputable section
namespace Execution
open Finset
variable {Person Seat : Type} [DecidableEq Seat] {k : Nat}

def working (f : Prod Person (Fin (k+1)) -> Seat)
    (p : Person) (down : Finset Seat) : Finset (Fin (k+1)) :=
  univ.filter fun i => Not (Membership.mem down (f (p, i)))

def pick (s : Finset (Fin (k+1))) : Fin (k+1) :=
  if h : s.Nonempty then s.min' h else 0

def trip (f : Prod Person (Fin (k+1)) -> Seat) (down : Finset Seat)
    (p : Person) := f (p, pick (working f p down))

theorem canChoose (f : Prod Person (Fin (k+1)) -> Seat) (hf : Function.Injective f)
    (p : Person) (down : Finset Seat) (small : down.card <= k) :
    Not (Membership.mem down (trip f down p)) := by
  have ok : (working f p down).Nonempty := by
    by_contra h
    let seats := fun i => f (p, i)
    have inj : Function.Injective seats := by
      intro a b eq
      exact congrArg Prod.snd (hf eq)
    have span : forall x, Membership.mem (univ.image seats) x -> Membership.mem down x := by
      intro x hx
      cases mem_image.mp hx; rename_i i hi
      rw [<- hi.2]
      by_contra live
      exact h (Exists.intro i (mem_filter.mpr (And.intro (mem_univ _) live)))
    have bound := card_le_card (fun {x} hx => span x hx)
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin] at bound
    omega
  unfold trip pick
  rw [dif_pos ok]
  exact (mem_filter.mp (min'_mem _ ok)).2

theorem localExecution [Finite Person] (menu : Person -> Finset Seat) (k : Nat) :
    (exists f : Prod Person (Fin (k+1)) -> Seat,
      (Function.Injective f /\ forall z, Membership.mem (menu z.1) (f z)) /\
      forall down : Finset Seat, down.card <= k ->
        Function.Injective (trip f down) /\
        forall p, Membership.mem (SDiff.sdiff (menu p) down) (trip f down p)) <->
      forall group : Finset Person, group.card * (k+1) <= (group.biUnion menu).card := by
  rw [<- Revision.exclusiveReserve]
  constructor
  . intro h; cases h; rename_i f hf
    exact Exists.intro f hf.1
  . intro h; cases h; rename_i f hf
    refine Exists.intro f (And.intro hf ?_)
    intro down small
    constructor
    . intro p q eq
      exact congrArg Prod.fst (hf.1 eq)
    . intro p
      exact mem_sdiff.mpr (And.intro (hf.2 (p, _)) (canChoose f hf.1 p down small))

-- Even one possible outage defeats every fixed, single-attempt plan.
omit [DecidableEq Seat] in
theorem fixedFails (p : Person) (plan : Person -> Seat) :
    exists down : Finset Seat, down.card = 1 /\ Membership.mem down (plan p) :=
  Exists.intro {plan p} (And.intro (card_singleton _) (mem_singleton_self _))

end Execution
