import UnknownCount
import Mathlib.Algebra.Group.Int.Units

/-! Only a square and its neighboring rectangle can tie in height when
the event totals differ by one. A numerical tie does not certify that
the observed order admits both explanations. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Intervals
open Finset

theorem shape_gap {a b x y : Nat} (sum : a + b = x + y)
    (gap : x*y = a*b + 1) :
    x = y /\ ((a+1 = x /\ b = x+1) \/ (b+1 = x /\ a = x+1)) := by
  have s : (a : Int) + b = x + (y : Int) := by exact_mod_cast sum
  have g : (x : Int)*y = (a : Int)*b + 1 := by exact_mod_cast gap
  have unit : ((x : Int)-a) * ((b : Int)-x) = 1 := by
    have mul := congrArg (fun z : Int => (x : Int)*z) s
    dsimp at mul
    linarith
  rw [Int.mul_eq_one_iff_eq_one_or_neg_one] at unit
  omega

def shape (h n : Nat) : Prop :=
  exists x y : Nat, x + y = h + 1 /\ x*y = n

def separated (m h : Nat) : Prop :=
  Not (exists k : Nat, h + 1 = k + k /\ m + 1 = k*k)

theorem even_or_nonsquare {m h : Nat}
    (test : h % 2 = 0 \/ Not (exists k : Nat, m + 1 = k*k)) : separated m h := by
  intro clash
  cases clash
  rename_i k hk
  rcases test with he | hn
  . omega
  . exact hn (Exists.intro k hk.2)

open scoped Classical in
def inferCount (m h : Nat) : Nat := if shape h m then m else m + 1

theorem infer_count_eq {m h n : Nat} (lo : m <= n) (hi : n <= m + 1)
    (fits : shape h n) (test : separated m h) : inferCount m h = n := by
  unfold inferCount
  split
  . rename_i small
    by_contra ne
    cases small
    rename_i a ha
    cases ha
    rename_i b hab
    cases fits
    rename_i x hx
    cases hx
    rename_i y hxy
    have gap : x*y = a*b + 1 := by omega
    have sq := (shape_gap (hab.1.trans hxy.1.symm) gap).1
    apply test
    subst y
    exact Exists.intro x (And.intro hxy.1.symm (by omega))
  . rename_i no
    have ne : Not (m = n) := by
      intro eq
      rw [eq] at no
      exact no fits
    omega

variable {E : Type} [PartialOrder E]

theorem shape_recover (s : Finset E) (a b : E) (f : E -> Grid)
    (hf : forall x y, f x <= f y <-> x <= y)
    (inside : Subset (s.image f) (uIcc (f a) (f b)))
    (budget : (uIcc (f a) (f b)).card <= s.card + 1)
    (survival : height (s.image f) = height (uIcc (f a) (f b)))
    (test : separated s.card (height s)) :
    (inferCount s.card (height s) : Real) - height s =
      abs (square (chart (f a)) (chart (f b))) := by
  refine chain_recover s a b f hf inside _ ?_ survival.ge
  have inj : Function.Injective f := fun x y e =>
    le_antisymm ((hf x y).mp e.le) ((hf y x).mp e.ge)
  have lo := card_le_card inside
  rw [card_image_of_injective s inj] at lo
  refine infer_count_eq lo budget ?_ test
  rw [<- height_relabel s f hf,survival]
  exact Exists.intro (uIcc (f a).1 (f b).1).card (Exists.intro (uIcc (f a).2 (f b).2).card
    (And.intro (grid_height _ _).symm (card_uIcc_prod _ _).symm))

end Observer.Intervals
#print axioms Observer.Intervals.shape_gap
#print axioms Observer.Intervals.even_or_nonsquare
#print axioms Observer.Intervals.infer_count_eq
#print axioms Observer.Intervals.shape_recover
