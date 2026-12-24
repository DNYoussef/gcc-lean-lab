import ExampleDistance

namespace Reading
open Finset Real
open scoped Classical
noncomputable section
variable {X A B C : Type} [Fintype X]

private def size (f : X -> A) (x : X) : Real := (fiber f x).card

private theorem same_label {f : X -> A} {x y : X} (h : Membership.mem (fiber f x) y) :
    f x = f y := (mem_filter.mp h).2

private theorem spos (f : X -> A) (x : X) : 0 < size f x :=
  Nat.cast_pos.mpr (card_pos.mpr (Exists.intro x (by simp [fiber])))

omit [Fintype X] in
private theorem swap (s t : Finset X) (f : X -> A) (w : X -> Real) :
    s.sum (fun x => ((t.filter fun z => f x = f z).card : Real) * w x) =
    t.sum (fun z => (s.filter fun x => f z = f x).sum w) := by
  simp only [<- nsmul_eq_mul, <- sum_const, sum_filter]
  rw [sum_comm]
  simp only [eq_comm]

-- For a fixed (f,g) class, count the sizes of all (g,h) classes it meets.
private theorem local_bound (f : X -> A) (g : X -> B) (h : X -> C) (y : X) :
    (fiber (paired f g) y).sum (fun x =>
      size (paired g h) x * (1 / size (paired (paired f g) h) x)) <= size g y := by
  let u := paired f g
  let s := fiber u y
  let t := fiber g y
  let w := fun x => 1 / size (paired u h) x
  have row : s.sum (fun x => size (paired g h) x * w x) =
      s.sum (fun x => ((t.filter fun z => h x = h z).card : Real) * w x) := by
    apply sum_congr rfl
    intro x hx
    have e : g y = g x := congrArg Prod.snd (same_label hx)
    have same : fiber (paired g h) x = t.filter (fun z => h x = h z) := by
      ext z
      simp [fiber, t, paired, e]
    rw [size, same]
  refine le_trans (le_of_eq (row.trans (swap s t h w))) ?_
  have total : size g y = t.sum (fun _ => (1 : Real)) := by simp [size, t]
  rw [total]
  apply sum_le_sum
  intro z _
  let cell := s.filter (fun x => h z = h x)
  have e : cell.sum w = cell.sum (fun _ => 1 / (cell.card : Real)) := by
    apply sum_congr rfl
    intro x hx
    have a : u y = u x := same_label (mem_filter.mp hx).1
    have b : h z = h x := (mem_filter.mp hx).2
    have same : fiber (paired u h) x = cell := by
      ext j
      simp only [fiber, cell, s, mem_filter, mem_univ, true_and, paired, Prod.mk.injEq, a, b]
    unfold w size
    rw [same]
  change cell.sum w <= 1
  rw [e, sum_const, nsmul_eq_mul]
  by_cases h0 : cell.card = 0
  . simp [h0]
  have hn : Ne (cell.card : Real) 0 := by exact_mod_cast h0
  exact le_of_eq (by field_simp)

private theorem ratio_bound (f : X -> A) (g : X -> B) (h : X -> C) :
    univ.sum (fun x => size (paired f g) x * size (paired g h) x /
      (size g x * size (paired (paired f g) h) x)) <= (Fintype.card X : Real) := by
  let u := paired f g
  let v := paired g h
  let w := fun x => size v x * (1 / size (paired u h) x) / size g x
  have e : univ.sum (fun x => size u x * size v x / (size g x * size (paired u h) x)) =
      univ.sum (fun x => size u x * w x) := by
    apply sum_congr rfl
    intro x _
    unfold w
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
    ring
  refine le_trans (le_of_eq (e.trans (swap univ univ u w))) ?_
  have total : (Fintype.card X : Real) = univ.sum (fun _ : X => (1 : Real)) := by simp
  rw [total]
  apply sum_le_sum
  intro y _
  have eq : (fiber u y).sum w = (fiber u y).sum
      (fun x => size v x * (1 / size (paired u h) x)) / size g y := by
    rw [div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro x hx
    have eg : g y = g x := congrArg Prod.snd (same_label hx)
    have same : fiber g y = fiber g x := by simp [fiber, eg]
    unfold w size
    rw [same, div_eq_mul_inv]
  exact le_trans (le_of_eq eq) ((div_le_one (spos g y)).mpr (local_bound f g h y))

variable [Nonempty X]

theorem strong_subadditivity (f : X -> A) (g : X -> B) (h : X -> C) :
    H (paired (paired f g) h) + H g <= H (paired f g) + H (paired g h) := by
  let u := paired f g
  let v := paired g h
  let t := paired u h
  let ratio := fun x => size u x * size v x / (size g x * size t x)
  have point (x : X) :
      surprise t x + surprise g x - (surprise u x + surprise v x) <= ratio x - 1 := by
    have n : 0 < (Fintype.card X : Real) := Nat.cast_pos.mpr Fintype.card_pos
    have hu := spos u x
    have hv := spos v x
    have hg := spos g x
    have ht := spos t x
    have bound := log_le_sub_one_of_pos (div_pos (mul_pos hu hv) (mul_pos hg ht))
    rw [log_div (mul_pos hu hv).ne' (mul_pos hg ht).ne',
        log_mul hu.ne' hv.ne', log_mul hg.ne' ht.ne'] at bound
    unfold surprise
    unfold size at hu hv hg ht bound
    unfold ratio size
    rw [log_div n.ne' ht.ne', log_div n.ne' hg.ne', log_div n.ne' hu.ne', log_div n.ne' hv.ne']
    linarith only [bound]
  unfold H avg
  rw [<- add_div, <- add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [<- sum_add_distrib, <- sum_add_distrib, <- sub_nonpos, <- sum_sub_distrib]
  refine le_trans (sum_le_sum (fun x _ => point x)) ?_
  rw [sum_sub_distrib, sub_nonpos]
  simpa using ratio_bound f g h

theorem conditional_triangle (f : X -> A) (g : X -> B) (h : X -> C) :
    H (paired f h) - H h <= (H (paired f g) - H g) + (H (paired g h) - H h) := by
  have refines : H (paired f h) <= H (paired (paired f g) h) := by
    apply H_refinement
    intro x y he
    exact congrArg (fun p : Prod (Prod A B) C => (p.1.1, p.2)) he
  linarith only [refines, strong_subadditivity f g h]

end
end Reading

#print axioms Reading.strong_subadditivity
#print axioms Reading.conditional_triangle
