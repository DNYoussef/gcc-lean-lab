import Chain
import Mathlib.Data.Nat.Prime.Defs

/-! Unknown count with at most one loss. The visible order is exact. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Intervals
open Finset

def row (i : Fin 3) : Grid := (i.val,0)
def bend (i : Fin 3) : Grid := (min 1 i.val,i.val / 2)

/-- Identical order on all three surviving labels with the same two marks.
Both explanations preserve the original height. -/
theorem ambiguous_count :
    (forall i j, row i <= row j <-> i <= j) /\
    (forall i j, bend i <= bend j <-> i <= j) /\
    univ.image row = uIcc (row 0) (row 2) /\
    univ.image bend = (uIcc (bend 0) (bend 2)).erase (0,1) /\
    (uIcc (row 0) (row 2)).card = 3 /\
    (uIcc (bend 0) (bend 2)).card = 4 /\
    height (univ.image bend) = height (uIcc (bend 0) (bend 2)) /\
    abs (square (chart (row 0)) (chart (row 2))) = 0 /\
    abs (square (chart (bend 0)) (chart (bend 2))) = 1 := by
  have eq : univ.image bend = (uIcc (bend 0) (bend 2)).erase (0,1) := by decide +kernel
  refine And.intro (by decide +kernel) (And.intro (by decide +kernel)
    (And.intro (by decide +kernel) (And.intro eq (And.intro (by decide +kernel)
      (And.intro (by decide +kernel) (And.intro ?_ ?_))))))
  . rw [eq]
    apply one_erasure <;> decide +kernel
  . norm_num [row,bend,square,chart]

variable {E : Type} [PartialOrder E]

private theorem spans {s : Finset E} {a b : Grid} {f : E -> Grid}
    (hf : forall x y, f x <= f y <-> x <= y)
    (inside : Subset (s.image f) (uIcc a b)) (pair : Not (ordered s)) :
    Not (a.1 = b.1) /\ Not (a.2 = b.2) := by
  have pos (x : E) (hx : Membership.mem s x) :
      (min a.1 b.1 <= (f x).1 /\ (f x).1 <= max a.1 b.1) /\
      (min a.2 b.2 <= (f x).2 /\ (f x).2 <= max a.2 b.2) := by
    have h : Membership.mem (SProd.sprod (Icc (min a.1 b.1) (max a.1 b.1))
      (Icc (min a.2 b.2) (max a.2 b.2))) (f x) := inside (mem_image_of_mem f hx)
    simpa only [mem_product,mem_Icc] using h
  constructor <;> intro h <;> apply pair <;> intro x hx y hy <;>
    rw [<- hf x y,<- hf y x] <;> simp only [Prod.le_def] <;>
    have px := pos x hx <;> have py := pos y hy <;> omega

theorem full_not_prime {s : Finset E} {a b : Grid} {f : E -> Grid}
    (hf : forall x y, f x <= f y <-> x <= y)
    (inside : Subset (s.image f) (uIcc a b)) (pair : Not (ordered s)) :
    Not (Nat.Prime (uIcc a b).card) := by
  have h := spans hf inside pair
  have ticks2 (i j : Nat) (ne : Not (i = j)) : 2 <= (uIcc i j).card := by
    change 2 <= (Icc (min i j) (max i j)).card
    rw [Nat.card_Icc]
    omega
  have x := ticks2 _ _ h.1
  have y := ticks2 _ _ h.2
  rw [card_uIcc_prod,Nat.prime_iff_not_exists_mul_eq]
  intro hp
  apply hp.2
  exact Exists.intro (uIcc a.1 b.1).card (Exists.intro (uIcc a.2 b.2).card
    (And.intro (by nlinarith) (And.intro (by nlinarith) rfl)))

/-- The next total is impossible. No hypothesis on chain survival is needed. -/
theorem prime_next_recover (s : Finset E) (a b : E) (f : E -> Grid)
    (hf : forall x y, f x <= f y <-> x <= y)
    (inside : Subset (s.image f) (uIcc (f a) (f b)))
    (budget : (uIcc (f a) (f b)).card <= s.card + 1)
    (pair : Not (ordered s)) (prime : Nat.Prime (s.card + 1)) :
    s.image f = uIcc (f a) (f b) /\
    (s.card : Real) - height s = abs (square (chart (f a)) (chart (f b))) := by
  have ne : Not ((uIcc (f a) (f b)).card = s.card + 1) :=
    fun e => full_not_prime hf inside pair (by rw [e]; exact prime)
  have inj : Function.Injective f := fun x y e =>
    le_antisymm ((hf x y).mp e.le) ((hf y x).mp e.ge)
  have eq := card_image_of_injective s inj
  have full := eq_of_subset_of_card_le inside (by omega)
  exact And.intro full (chain_recover s a b f hf inside s.card
    (by rw [<- full,eq]) (by rw [full]))

/-- Surviving comparable marks protect the extrema. An incomparable pair
rules out a one-dimensional window. These checks certify height survival. -/
theorem marked_height (s : Finset E) (a b : E) (f : E -> Grid)
    (hf : forall x y, f x <= f y <-> x <= y)
    (inside : Subset (s.image f) (uIcc (f a) (f b)))
    (budget : (uIcc (f a) (f b)).card <= s.card + 1)
    (pair : Not (ordered s)) (ha : Membership.mem s a) (hb : Membership.mem s b)
    (ab : a <= b \/ b <= a) :
    height (s.image f) = height (uIcc (f a) (f b)) := by
  have inj : Function.Injective f := fun x y e =>
    le_antisymm ((hf x y).mp e.le) ((hf y x).mp e.ge)
  rw [<- card_image_of_injective s inj] at budget
  rcases le_or_gt (uIcc (f a) (f b)).card (s.image f).card with ge | lt
  . rw [eq_of_subset_of_card_le inside ge]
  cases exists_mem_notMem_of_card_lt_card lt
  rename_i z hz
  have erased : s.image f = (uIcc (f a) (f b)).erase z := by
    apply eq_of_subset_of_card_le (subset_erase.mpr (And.intro inside hz.2))
    rw [card_erase_of_mem hz.1]
    omega
  have axes := spans hf inside pair
  have za : Not (z = f a) := fun e => hz.2 (by rw [e]; exact mem_image_of_mem f ha)
  have zb : Not (z = f b) := fun e => hz.2 (by rw [e]; exact mem_image_of_mem f hb)
  rw [erased]
  rw [<- hf a b,<- hf b a] at ab
  simp only [Prod.le_def] at ab
  simp only [Prod.ext_iff] at za zb
  apply one_erasure axes.1 axes.2 <;> simp only [Prod.ext_iff] <;> omega

/-- With an incomparable surviving pair and at most one loss, a prime
survivor count forces exactly one loss. Comparable surviving marks
protect the order extrema, so one loss cannot change height. -/
theorem prime_seen_recover (s : Finset E) (a b : E) (f : E -> Grid)
    (hf : forall x y, f x <= f y <-> x <= y)
    (inside : Subset (s.image f) (uIcc (f a) (f b)))
    (budget : (uIcc (f a) (f b)).card <= s.card + 1)
    (pair : Not (ordered s)) (prime : Nat.Prime s.card)
    (ha : Membership.mem s a) (hb : Membership.mem s b) (ab : a <= b \/ b <= a) :
    (uIcc (f a) (f b)).card = s.card + 1 /\
    ((s.card + 1 : Nat) : Real) - height s = abs (square (chart (f a)) (chart (f b))) := by
  have inj : Function.Injective f := fun x y e =>
    le_antisymm ((hf x y).mp e.le) ((hf y x).mp e.ge)
  have eq := card_image_of_injective s inj
  have ne : Not ((uIcc (f a) (f b)).card = s.card) :=
    fun e => full_not_prime hf inside pair (by rw [e]; exact prime)
  have lower := card_le_card inside
  have n : (uIcc (f a) (f b)).card = s.card + 1 := by omega
  exact And.intro n (chain_recover s a b f hf inside _ n.symm
    (marked_height s a b f hf inside budget pair ha hb ab).ge)

end Observer.Intervals
#print axioms Observer.Intervals.ambiguous_count
#print axioms Observer.Intervals.full_not_prime
#print axioms Observer.Intervals.prime_next_recover
#print axioms Observer.Intervals.marked_height
#print axioms Observer.Intervals.prime_seen_recover
