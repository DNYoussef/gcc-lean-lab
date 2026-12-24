import Readings

namespace Reading
open Finset
open scoped Classical
noncomputable section

variable {X A B : Type} [Fintype X] [Nonempty X]

private theorem cancel (x y : Real) (hy : 0 < y) : y * (x / y) = x := by
  rw [<- mul_div_assoc, mul_comm, mul_div_assoc, div_self hy.ne', mul_one]

theorem conditional_support (f : X -> A) (u : X -> B) :
    H (paired f u) - H f <= avg (fun x => Real.log (((fiber f x).image u).card : Real)) := by
  have hn : 0 < (Fintype.card X : Real) := by exact_mod_cast Fintype.card_pos
  unfold H avg
  rw [<- sub_div]
  apply div_le_div_of_nonneg_right _ hn.le
  rw [<- sub_nonpos, <- sum_sub_distrib, <- sum_sub_distrib]
  rw [<- sum_fiberwise_of_maps_to (s := univ) (g := f) (t := univ.image f)
    (fun _ hx => mem_image_of_mem f hx)]
  apply sum_nonpos
  intro a ha
  let r := univ.filter fun x => f x = a
  let t := r.image u
  obtain hxa := mem_image.mp ha
  cases hxa with
  | intro x hxa =>
  have hx := hxa.1
  have ex := hxa.2
  have hrx : Membership.mem r x := mem_filter.mpr (And.intro hx ex)
  have hr : 0 < (r.card : Real) := by exact_mod_cast card_pos.mpr (Exists.intro x hrx)
  have ht : 0 < (t.card : Real) := by
    exact_mod_cast card_pos.mpr (Exists.intro (u x) (mem_image_of_mem u hrx))
  let q := (r.card : Real) / t.card
  apply le_trans (b := r.sum fun y => q / (fiber (paired f u) y).card - 1)
  . apply sum_le_sum
    intro y hy
    have ey := (mem_filter.mp hy).2
    have er : fiber f y = r := by
      ext w
      simp [fiber, r, ey, eq_comm]
    have hz : 0 < ((fiber (paired f u) y).card : Real) := by
      exact_mod_cast card_pos.mpr (Exists.intro y (by simp [fiber]))
    have hq : 0 < q := div_pos hr ht
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq hz)
    rw [Real.log_div hq.ne' hz.ne', show Real.log q = _ from Real.log_div hr.ne' ht.ne'] at hlog
    unfold surprise
    rw [er, Real.log_div hn.ne' hz.ne', Real.log_div hn.ne' hr.ne']
    change _ - Real.log (t.card : Real) <= _
    linarith
  rw [sum_sub_distrib, sub_nonpos, <- sum_fiberwise_of_maps_to (s := r) (g := u)
    (t := t) (fun _ hy => mem_image_of_mem u hy)]
  apply le_trans (b := t.sum fun _ => q)
  . apply sum_le_sum
    intro b hb
    let c := r.filter fun y => u y = b
    obtain hyb := mem_image.mp hb
    cases hyb with
    | intro y hyb =>
    have hy := hyb.1
    have eb := hyb.2
    have hc : 0 < (c.card : Real) := by
      exact_mod_cast card_pos.mpr (Exists.intro y (mem_filter.mpr (And.intro hy eb)))
    apply le_of_eq
    trans c.sum fun _ => q / c.card
    . apply sum_congr rfl
      intro w hw
      obtain hww := mem_filter.mp hw
      have hw' := hww.1
      have ew := hww.2
      have ec : fiber (paired f u) w = c := by
        ext v
        simp [fiber, paired, c, r, (mem_filter.mp hw').2, ew, eq_comm]
      rw [ec]
    rw [sum_const, nsmul_eq_mul, cancel _ _ hc]
  simp only [sum_const, nsmul_eq_mul, mul_one, q, cancel _ _ ht, le_refl]

theorem uniform_entropy {M L : Nat} (u : X -> Fin M) (hL : 0 < L)
    (he : Fintype.card X = M * L)
    (h : forall i, (Finset.univ.filter fun x => u x = i).card = L) :
    H u = Real.log M := by
  have hn : 0 < (Fintype.card X : Real) := by exact_mod_cast Fintype.card_pos
  have hl : 0 < (L : Real) := by exact_mod_cast hL
  have hs : surprise u = fun _ => Real.log M := by
    funext x
    have e : fiber u x = univ.filter fun y => u y = u x := by
      ext y
      simp [fiber, eq_comm]
    rw [surprise, e, h, he, Nat.cast_mul, mul_div_assoc, div_self hl.ne', mul_one]
  rw [H, avg, hs, sum_const, card_univ, nsmul_eq_mul, mul_comm, mul_div_assoc, div_self hn.ne', mul_one]

#print axioms conditional_support
#print axioms uniform_entropy
end
end Reading

