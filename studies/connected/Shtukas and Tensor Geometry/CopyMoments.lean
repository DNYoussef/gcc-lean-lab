import Readings
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Reading
open Finset
open scoped Classical

variable {X A : Type} [Fintype X]

private theorem fiber_pos (f : X -> A) (x : X) : 0 < (fiber f x).card :=
  card_pos.mpr (Exists.intro x (mem_filter.mpr (And.intro (mem_univ x) rfl)))

theorem H_nonneg (f : X -> A) : 0 <= H f := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro x _
  apply Real.log_nonneg
  apply (one_le_div (Nat.cast_pos.mpr (fiber_pos f x))).mpr
  exact Nat.cast_le.mpr (card_le_univ _)

theorem variance_nonneg (f : X -> A) : 0 <= variance f :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

private theorem avg_add (g h : X -> Real) :
    avg (fun x => g x + h x) = avg g + avg h := by
  simp only [avg, sum_add_distrib, add_div]

private theorem avg_mul (a : Real) (g : X -> Real) :
    avg (fun x => a * g x) = a * avg g := by
  simp only [avg, <- mul_sum, mul_div_assoc]

private theorem avg_succ (n : Nat) (g : (Fin (n+1) -> X) -> Real) :
    avg g = avg (fun x : X => avg (fun w : Fin n -> X =>
      g (Fin.consEquiv (fun _ : Fin (n+1) => X) (x, w)))) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
  unfold avg
  rw [<- e.sum_comp g, Fintype.sum_prod_type, <- Fintype.card_congr e, Fintype.card_prod]
  simp only [Nat.cast_mul, div_eq_mul_inv, <- sum_mul, mul_inv_rev, mul_assoc]
  rfl

variable [Nonempty X]

private theorem avg_const (a : Real) : avg (fun _ : X => a) = a := by
  have hx : 0 < (Fintype.card X : Real) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem H_le_log_card (f : X -> A) : H f <= Real.log (Fintype.card X) := by
  have hx : 0 < (Fintype.card X : Real) := Nat.cast_pos.mpr Fintype.card_pos
  rw [<- avg_const (X := X) (Real.log _)]
  apply div_le_div_of_nonneg_right _ hx.le
  apply sum_le_sum
  intro x _
  exact Real.log_le_log (div_pos hx (Nat.cast_pos.mpr (fiber_pos f x)))
    (div_le_self hx.le (Nat.one_le_cast.mpr (fiber_pos f x)))

private theorem surprise_succ (f : X -> A) (n : Nat) (x : X) (w : Fin n -> X) :
    surprise (copies f (n+1)) (Fin.consEquiv (fun _ : Fin (n+1) => X) (x,w)) =
      surprise f x + surprise (copies f n) w := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
  have split : fiber (copies f (n+1)) (e (x,w)) =
      (SProd.sprod (fiber f x) (fiber (copies f n) w)).map e.toEmbedding := by
    ext z
    rw [mem_map_equiv]
    simp only [fiber, mem_filter, mem_univ, true_and, mem_product, copies, e,
      Fin.consEquiv_symm_apply, funext_iff, Fin.forall_fin_succ, Fin.consEquiv_apply,
      Fin.cons_zero, Fin.cons_succ, Fin.tail]
  have hp (Y : Type) [Fintype Y] [Nonempty Y] : 0 < (Fintype.card Y : Real) :=
    Nat.cast_pos.mpr Fintype.card_pos
  unfold surprise
  rw [split, card_map, card_product, <- Fintype.card_congr e, Fintype.card_prod,
      Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm,
      Real.log_mul (div_pos (hp X) (Nat.cast_pos.mpr (fiber_pos f x))).ne'
        (div_pos (hp _) (Nat.cast_pos.mpr (fiber_pos (copies f n) w))).ne']

omit [Nonempty X] in
private theorem surprise_zero (f : X -> A) (w : Fin 0 -> X) :
    surprise (copies f 0) w = 0 := by
  have all : fiber (copies f 0) w = univ := by
    ext y
    simp [fiber, Subsingleton.elim (copies f 0 w) (copies f 0 y)]
  simp [surprise, all]

private theorem H_succ (f : X -> A) (n : Nat) :
    H (copies f (n+1)) = H f + H (copies f n) := by
  unfold H
  rw [avg_succ]
  simp only [surprise_succ, avg_add, avg_const]

theorem H_copies (f : X -> A) (n : Nat) : H (copies f n) = (n : Real) * H f := by
  induction n with
  | zero => simp [H, avg, surprise_zero]
  | succ n ih =>
    rw [H_succ, ih, Nat.cast_succ]
    ring

private theorem centered (f : X -> A) : avg (fun x => surprise f x - H f) = 0 := by
  simp only [sub_eq_add_neg, avg_add, avg_const, H, add_neg_cancel]

theorem variance_copies (f : X -> A) (n : Nat) :
    variance (copies f n) = (n : Real) * variance f := by
  induction n with
  | zero => simp [variance, H, avg, surprise_zero]
  | succ n ih =>
    have expand (a b c d : Real) :
        (a + b - (c + d))^2 = (a-c)^2 + 2*(a-c)*(b-d) + (b-d)^2 := by ring
    unfold variance at *
    rw [avg_succ, H_succ]
    simp only [surprise_succ, expand, avg_add, avg_const, avg_mul, centered,
      mul_zero, add_zero, ih, Nat.cast_succ]
    ring

end Reading

#print axioms Reading.H_nonneg
#print axioms Reading.H_le_log_card
#print axioms Reading.variance_nonneg
#print axioms Reading.H_copies
#print axioms Reading.variance_copies
