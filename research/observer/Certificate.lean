import Chain
import Damage

/-! Given the original event count and an independent error bound,
the reported total can certify that a trusted chain has full length. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Damage
open Finset Observer.Intervals

/-- The test reads the original count, a chain length, the reported total
and an error budget. There is no assumption that the chain is maximal. -/
def certifies (n len reports budget : Nat) : Prop :=
  n * (n - len) + 2 * budget < 2 * reports + n

theorem certified_chain {x y : Grid} {s c : Finset Grid}
    (inside : Subset s (uIcc x y)) (kept : Subset c s) (trusted : ordered c)
    (r : Finset (Prod Grid Grid)) {d : Nat} (hd : errors r s <= d)
    (test : certifies (uIcc x y).card c.card r.card d) :
    c.card = height (uIcc x y) /\
    abs (square (chart x) (chart y)) = ((uIcc x y).card : Real) - c.card := by
  let a := (uIcc x.1 y.1).card
  let b := (uIcc x.2 y.2).card
  let n := (uIcc x y).card
  let q := (a-1)*(b-1)
  have h : c.card <= height (uIcc x y) := le_height (kept.trans inside) trusted
  have sum : height (uIcc x y) + q = n := by
    have g : height (uIcc x y) + 1 = a+b := grid_height x y
    have pos : 0 < a := card_pos.mpr nonempty_uIcc
    have pos' : 0 < b := card_pos.mpr nonempty_uIcc
    have p : n = a*b := card_uIcc_prod x y
    have m : (a-1+1)*(b-1+1) = n := by
      rw [Nat.sub_add_cancel pos,Nat.sub_add_cancel pos',p]
    unfold q
    rw [add_mul,mul_add,mul_one,one_mul] at m
    omega
  have lower : 2*r.card <= n*q + 2*d := (tight inside r hd).1
  have eq : c.card = height (uIcc x y) := by
    by_contra ne
    have smaller : q + 1 <= n - c.card := by omega
    have gap := Nat.mul_le_mul_left n smaller
    rw [Nat.mul_add,Nat.mul_one] at gap
    change n * (n - c.card) + 2*d < 2*r.card + n at test
    omega
  exact And.intro eq (by rw [eq,count_minus_height])

/-- Delete the second event on the lower row of a two by seven grid.
The exact report has 40 flags and passes with a budget of four.
Other reports within that budget can fail this sufficient test. -/
theorem witness :
    let s := (uIcc (0,0) (1,6) : Finset Grid).erase (0,1)
    let c : Finset Grid := {(0,0),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6)}
    Subset c s /\ ordered c /\ errors (flags s) s <= 4 /\
    (flags s).card = 40 /\ certifies 14 c.card (flags s).card 4 := by
  intro s c
  have k : (flags s).card = 40 := by decide +kernel
  refine And.intro (by decide +kernel) (And.intro ?_ (And.intro ?_ (And.intro k ?_)))
  . unfold ordered
    decide +kernel
  . simp [errors]
  . rw [k]
    unfold certifies
    decide +kernel

end Observer.Damage
#print axioms Observer.Damage.certified_chain
#print axioms Observer.Damage.witness
