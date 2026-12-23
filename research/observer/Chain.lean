import Intervals

/-! Exact reconstruction of the absolute squared interval with a known full count and an intact longest chain.
Height counts vertices. No coordinates are read by the decoder. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Intervals
open Finset
variable {E : Type} [PartialOrder E]

def ordered (t : Finset E) : Prop :=
  forall x, Membership.mem t x -> forall y, Membership.mem t y -> x <= y \/ y <= x

open scoped Classical in
def height (s : Finset E) : Nat :=
  s.powerset.sup fun t => if ordered t then t.card else 0

theorem height_le {s : Finset E} {n : Nat}
    (h : forall t, Subset t s -> ordered t -> t.card <= n) : height s <= n := by
  apply Finset.sup_le_iff.mpr
  intro t ht
  split
  . exact h t (mem_powerset.mp ht) (by assumption)
  . exact Nat.zero_le _

theorem le_height {s t : Finset E} (sub : Subset t s) (ht : ordered t) :
    t.card <= height s := by
  unfold height
  apply Finset.le_sup_of_le (mem_powerset.mpr sub)
  rw [if_pos ht]

theorem height_mono {s t : Finset E} (sub : Subset t s) : height t <= height s :=
  height_le fun _ hs => le_height (Subset.trans hs sub)

theorem height_relabel (s : Finset E) (f : E -> Grid)
    (hf : forall x y, f x <= f y <-> x <= y) : height (s.image f) = height s := by
  have inj : Function.Injective f := fun x y h =>
    le_antisymm ((hf x y).mp h.le) ((hf y x).mp h.ge)
  apply le_antisymm
  . apply height_le
    intro t ht
    cases subset_image_iff.mp ht
    rename_i u hu'
    cases hu'
    rename_i hu equ
    subst_vars
    intro h
    rw [card_image_of_injective _ inj]
    apply le_height hu
    intro x hx y hy
    simpa only [hf] using h (f x) (mem_image_of_mem f hx) (f y) (mem_image_of_mem f hy)
  . apply height_le
    intro t ht h
    rw [<- card_image_of_injective t inj]
    apply le_height (image_mono f ht)
    intro x hx y hy
    cases mem_image.mp hx
    rename_i i hi'
    cases hi'
    rename_i hi eqi
    subst_vars
    cases mem_image.mp hy
    rename_i j hj'
    cases hj'
    rename_i hj eqj
    subst_vars
    simpa only [hf] using h i hi j hj

def perimeter (a b p : Grid) : Finset Grid :=
  Union.union (SProd.sprod (uIcc a.1 b.1) ({p.2} : Finset Nat)) (SProd.sprod ({p.1} : Finset Nat) (uIcc a.2 b.2))

def turn (a b p : Grid) : Prop :=
  (p.1 = min a.1 b.1 /\ p.2 = max a.2 b.2) \/
  (p.1 = max a.1 b.1 /\ p.2 = min a.2 b.2)

private theorem mem_ticks {i j x : Nat} : Membership.mem (uIcc i j) x <->
    min i j <= x /\ x <= max i j := by
  change Membership.mem (Icc (min i j) (max i j)) x <-> _
  exact mem_Icc

private theorem edge {a b p : Grid} (h : turn a b p) :
    Subset (perimeter a b p) (uIcc a b) /\ ordered (perimeter a b p) /\
    (perimeter a b p).card + 1 = (uIcc a.1 b.1).card + (uIcc a.2 b.2).card := by
  unfold turn at h
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro x hx
    change Membership.mem (SProd.sprod (uIcc a.1 b.1) (uIcc a.2 b.2)) x
    simp only [perimeter,mem_union,mem_product,mem_singleton,mem_ticks] at *
    omega
  . intro x hx y hy
    simp only [perimeter,mem_union,mem_product,mem_singleton,mem_ticks,
      Prod.le_def] at *
    omega
  . have eq : Inter.inter (SProd.sprod (uIcc a.1 b.1) ({p.2} : Finset Nat))
        (SProd.sprod ({p.1} : Finset Nat) (uIcc a.2 b.2)) = ({p} : Finset Grid) := by
      ext x
      simp only [mem_inter,mem_product,mem_singleton,mem_ticks,Prod.ext_iff]
      omega
    have e := card_union_add_card_inter (SProd.sprod (uIcc a.1 b.1) ({p.2} : Finset Nat))
      (SProd.sprod ({p.1} : Finset Nat) (uIcc a.2 b.2))
    rw [eq,card_singleton,card_product,card_product,card_singleton,card_singleton,
      mul_one,one_mul] at e
    exact e

theorem grid_height (a b : Grid) :
    height (uIcc a b) + 1 = (uIcc a.1 b.1).card + (uIcc a.2 b.2).card := by
  have e := edge (a := a) (b := b) (p := (min a.1 b.1,max a.2 b.2))
    (Or.inl (And.intro rfl rfl))
  have low := le_height e.1 e.2.1
  let ranks := Icc (min a.1 b.1 + min a.2 b.2) (max a.1 b.1 + max a.2 b.2)
  have high : height (uIcc a b) <= ranks.card := by
    apply height_le
    intro t ht chain
    apply card_le_card_of_injOn (fun x : Grid => x.1 + x.2)
    . intro x hx
      have h : Membership.mem (SProd.sprod (uIcc a.1 b.1) (uIcc a.2 b.2)) x := ht hx
      change Membership.mem ranks (x.1 + x.2)
      unfold ranks
      rw [mem_Icc]
      simp only [mem_product,mem_ticks] at h
      omega
    . intro x hx y hy eq
      change x.1 + x.2 = y.1 + y.2 at eq
      have comp := chain x hx y hy
      simp only [Prod.le_def] at comp
      apply Prod.ext <;> omega
  have path := e.2.2
  change height (uIcc a b) + 1 =
    (Icc (min a.1 b.1) (max a.1 b.1)).card + (Icc (min a.2 b.2) (max a.2 b.2)).card
  apply le_antisymm
  . unfold ranks at high
    simp only [Nat.card_Icc] at high
    simp only [Nat.card_Icc]
    omega
  . exact path.ge.trans (Nat.add_le_add_right low 1)

/-- Either intact two-edge route suffices, regardless of the other erasures. -/
theorem perimeter_survives {a b p : Grid} {s : Finset Grid}
    (inside : Subset s (uIcc a b)) (corner : turn a b p)
    (kept : Subset (perimeter a b p) s) : height s = height (uIcc a b) := by
  have e := edge corner
  have h := le_height kept e.2.1
  have eq := e.2.2
  have full := grid_height a b
  exact le_antisymm (height_mono inside) (by omega)

/-- In a genuine rectangle, one deletion away from the two order extrema
cannot hit both perimeter routes. Either axis may run backwards. -/
theorem one_erasure {a b z : Grid} (hx : Not (a.1 = b.1)) (hy : Not (a.2 = b.2))
    (lo : Not (z = (min a.1 b.1,min a.2 b.2)))
    (hi : Not (z = (max a.1 b.1,max a.2 b.2))) :
    height ((uIcc a b).erase z) = height (uIcc a b) := by
  let p : Grid := (min a.1 b.1,max a.2 b.2)
  let q : Grid := (max a.1 b.1,min a.2 b.2)
  have hp : turn a b p := Or.inl (And.intro rfl rfl)
  have hq : turn a b q := Or.inr (And.intro rfl rfl)
  have keep (r : Grid) (hr : turn a b r) (hz : Not (Membership.mem (perimeter a b r) z)) :
      height ((uIcc a b).erase z) = height (uIcc a b) := by
    apply perimeter_survives (erase_subset _ _) hr
    intro x h
    apply mem_erase.mpr
    exact And.intro (fun e => hz (by rw [<- e]; exact h)) ((edge hr).1 h)
  by_cases h : Membership.mem (perimeter a b p) z
  . apply keep q hq
    intro k
    simp only [perimeter,p,q,mem_union,mem_product,mem_ticks,mem_singleton] at h k
    simp only [Prod.ext_iff] at lo hi
    omega
  . exact keep p hp h

private theorem ticks (a b : Nat) :
    ((uIcc a b).card : Real) = abs ((b : Real) - a) + 1 := by
  change ((Icc (min a b) (max a b)).card : Real) = _
  rw [Nat.card_Icc, Nat.cast_sub (by omega)]
  push_cast
  rcases le_total (a : Real) (b : Real) with h | h
  . rw [min_eq_left h,max_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  . rw [min_eq_right h,max_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring

theorem count_minus_height (a b : Grid) :
    ((uIcc a b).card : Real) - height (uIcc a b) = abs (square (chart a) (chart b)) := by
  have h : (height (uIcc a b) : Real) + 1 =
      ((uIcc a.1 b.1).card : Real) + (uIcc a.2 b.2).card := by exact_mod_cast grid_height a b
  have eq : square (chart a) (chart b) =
      ((b.1 : Real)-a.1) * ((b.2 : Real)-a.2) := by unfold square chart; dsimp; ring
  rw [eq,abs_mul,card_uIcc_prod,Nat.cast_mul,ticks,ticks]
  rw [ticks,ticks] at h
  linarith

theorem chain_recover (s : Finset E) (a b : E) (f : E -> Grid)
    (hf : forall x y, f x <= f y <-> x <= y)
    (inside : Subset (s.image f) (uIcc (f a) (f b)))
    (N : Nat) (count : N = (uIcc (f a) (f b)).card)
    (survives : height (uIcc (f a) (f b)) <= height (s.image f)) :
    (N : Real) - height s = abs (square (chart (f a)) (chart (f b))) := by
  rw [count,<- height_relabel s f hf,le_antisymm (height_mono inside) survives]
  exact count_minus_height _ _

#print axioms one_erasure
end Observer.Intervals
#print axioms Observer.Intervals.height_le
#print axioms Observer.Intervals.le_height
#print axioms Observer.Intervals.height_mono
#print axioms Observer.Intervals.height_relabel
#print axioms Observer.Intervals.grid_height
#print axioms Observer.Intervals.perimeter_survives
#print axioms Observer.Intervals.count_minus_height
#print axioms Observer.Intervals.chain_recover
