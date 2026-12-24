import Readings
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.Order

namespace Reading
open Finset
open scoped Classical

variable {X A : Type} [Fintype X]

private theorem in_fiber (f : X -> A) (x y : X) :
    Membership.mem (fiber f x) y <-> f x = f y := by simp [fiber]

/-- In sorted order only the first and last cells of a record can be partial. -/
theorem sorted_cells [Nonempty X] (f : X -> A) (M L : Nat) (hM : 0 < M) (hL : 0 < L)
    (he : Fintype.card X = M*L) :
    Exists fun u : X -> Fin M => And
      (forall i, (Finset.univ.filter (fun x => u x = i)).card = L)
      (forall x, ((fiber f x).image u).card * L <= (fiber f x).card + 2*L) := by
  -- Sorting and the cell count also work without positivity.
  have _positive : 0 < M*L := Nat.mul_pos hM hL
  letI : LinearOrder A := IsWellOrder.linearOrder WellOrderingRel
  let e := (Fintype.equivFinOfCardEq he).symm
  let g := fun i => f (e i)
  let q := ((finProdFinEquiv : Equiv (Prod (Fin M) (Fin L)) (Fin (M*L))).trans
    (Tuple.sort g)).trans e
  let u := fun x => (q.symm x).1
  have cell (i : Fin M) : (univ.filter (fun x => u x = i)).card = L := by
    suffices (univ.filter (fun x => u x = i)).card = (univ : Finset (Fin L)).card by
      simpa using this
    apply card_bij (fun x _ => (q.symm x).2)
    . intro x _
      exact mem_univ _
    . intro a ha b hb hab
      apply q.symm.injective
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
    . intro j _
      refine Exists.intro (q (i,j)) ?_
      simp [u]
  refine Exists.intro u (And.intro cell ?_)
  intro x
  let S := (fiber f x).image u
  have hS : S.Nonempty := by
    exact Exists.intro (u x) (mem_image_of_mem u (by simp [fiber]))
  let lo := S.min' hS
  let hi := S.max' hS
  let ends : Finset (Fin M) := {lo, hi}
  let inner := S \ ends
  have mono (a b : X) (h : u a < u b) : f a <= f b := by
    suffices forall i j : Prod (Fin M) (Fin L), i.1 < j.1 -> f (q i) <= f (q j) by
      simpa using this (q.symm a) (q.symm b) h
    intro i j hij
    apply Tuple.monotone_sort g (a := finProdFinEquiv i) (b := finProdFinEquiv j)
    change i.2.val + L*i.1.val <= j.2.val + L*j.1.val
    have step := Nat.mul_le_mul_left L (show i.1.val + 1 <= j.1.val from hij)
    rw [Nat.mul_add, Nat.mul_one] at step
    omega
  have mema := mem_image.mp (S.min'_mem hS)
  let a := mema.choose
  have ea : u a = lo := mema.choose_spec.2
  have memb := mem_image.mp (S.max'_mem hS)
  let b := memb.choose
  have eb : u b = hi := memb.choose_spec.2
  have inside (i : Fin M) (hi' : Membership.mem inner i) (j : Fin L) : Membership.mem (fiber f x) (q (i,j)) := by
    have hs := (mem_sdiff.mp hi').1
    have hne := (mem_sdiff.mp hi').2
    simp only [ends, mem_insert, mem_singleton, not_or] at hne
    have l : lo < i := lt_of_le_of_ne (S.min'_le i hs) (Ne.symm hne.1)
    have r : i < hi := lt_of_le_of_ne (S.le_max' i hs) hne.2
    have eq : u (q (i,j)) = i := by simp [u]
    apply (in_fiber _ _ _).mpr
    exact le_antisymm
      (le_trans ((in_fiber f x a).mp mema.choose_spec.1).le (mono a _ (by rw [ea, eq]; exact l)))
      (le_trans (mono _ b (by rw [eb, eq]; exact r)) ((in_fiber f x b).mp memb.choose_spec.1).ge)
  have hinner : inner.card * L <= (fiber f x).card := by
    have sub : HasSubset.Subset ((inner.product (univ : Finset (Fin L))).image q) (fiber f x) := by
      intro y hy
      have hyq := mem_image.mp hy
      let p := hyq.choose
      have hp := hyq.choose_spec.1
      rw [<- hyq.choose_spec.2]
      exact inside p.1 (mem_product.mp hp).1 p.2
    simpa [card_image_of_injective _ q.injective] using card_le_card sub
  have hn : ends.card <= 2 := by
    simpa using card_insert_le lo {hi}
  have bound : S.card <= inner.card + 2 :=
    le_trans card_le_card_sdiff_add_card (Nat.add_le_add_left hn _)
  exact le_trans (Nat.mul_le_mul_right L bound)
    (by rw [Nat.add_mul]; exact Nat.add_le_add_right hinner _)

end Reading

#print axioms Reading.sorted_cells
