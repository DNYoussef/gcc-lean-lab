import CellEntropy
import Mathlib.Data.Real.Sqrt

namespace Reading
open Finset
open scoped Classical
noncomputable section

variable {X A : Type} [Fintype X] [Nonempty X]

private theorem deviation (g : X -> Real) :
    avg (fun x => abs (g x)) <= Real.sqrt (avg fun x => (g x)^2) := by
  have hn : 0 < (Fintype.card X : Real) := by exact_mod_cast Fintype.card_pos
  let a := avg fun x => abs (g x)
  have ha : a * Fintype.card X = univ.sum (fun x => abs (g x)) :=
    (eq_div_iff hn.ne').mp rfl
  have hs : (univ.sum fun x => 2*a*abs (g x)) <=
      univ.sum (fun x => (g x)^2 + a^2) := by
    apply sum_le_sum
    intro x _
    nlinarith only [sq_nonneg (abs (g x) - a), sq_abs (g x)]
  rw [<- mul_sum, <- ha, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hs
  apply Real.le_sqrt_of_sq_le
  change a^2 <= _ / (Fintype.card X : Real)
  apply le_of_mul_le_mul_right _ hn
  rw [show (univ.sum (fun x => (g x)^2)) / (Fintype.card X : Real) * Fintype.card X = _ from
    (eq_div_iff hn.ne').mp rfl]
  linarith only [hs]

theorem cell_error (f : X -> A) {M L : Nat} (u : X -> Fin M)
    (hM : 0 < M) (hL : 0 < L) (he : Fintype.card X = M * L)
    (rate : Real.log M <= H f)
    (cover : forall x, ((fiber f x).image u).card * L <= (fiber f x).card + 2*L) :
    H (paired f u) - H f <= Real.log 3 + Real.sqrt (variance f) := by
  have hn : 0 < (Fintype.card X : Real) := by exact_mod_cast Fintype.card_pos
  have hm : 0 < (M : Real) := by exact_mod_cast hM
  have hl : 0 < (L : Real) := by exact_mod_cast hL
  apply (conditional_support f u).trans
  apply le_trans _ (add_le_add_right (deviation fun x => surprise f x - H f) (Real.log 3))
  unfold avg
  have e3 : Real.log 3 = (Fintype.card X : Real) * Real.log 3 / Fintype.card X :=
    (eq_div_iff hn.ne').mpr (mul_comm _ _)
  rw [e3, <- add_div]
  apply div_le_div_of_nonneg_right _ hn.le
  rw [<- card_univ, <- nsmul_eq_mul, <- sum_const, <- sum_add_distrib]
  apply sum_le_sum
  intro x _
  letI : DecidableEq (Fin M) := Classical.typeDecidableEq _
  let t := ((fiber f x).image u).card
  let r := (fiber f x).card
  have hx : Membership.mem (fiber f x) x := by simp [fiber]
  have hr : 0 < (r : Real) := by exact_mod_cast card_pos.mpr (Exists.intro x hx)
  have ht : 0 < (t : Real) := by
    exact_mod_cast card_pos.mpr (Exists.intro (u x) (mem_image_of_mem u hx))
  have hc : (t : Real) * L <= r + 2*(L : Real) := by
    have hh := cover x
    rw [Subsingleton.elim (instDecidableEqFin M) (Classical.typeDecidableEq (Fin M))] at hh
    exact_mod_cast hh
  change Real.log (t : Real) <= Real.log 3 + abs (surprise f x - H f)
  rcases le_total (r : Real) (L : Real) with h | h
  . have h3 : (t : Real) <= 3 := by
      apply le_of_mul_le_mul_right _ hl
      linarith only [hc, h]
    exact (Real.log_le_log ht h3).trans (le_add_of_nonneg_right (abs_nonneg _))
  have h3 : (t : Real) * L <= 3 * (r : Real) := by linarith only [hc, h]
  have hlog := Real.log_le_log (mul_pos ht hl) h3
  rw [Real.log_mul ht.ne' hl.ne', Real.log_mul (by norm_num) hr.ne'] at hlog
  have e : surprise f x = Real.log M + Real.log L - Real.log r := by
    rw [surprise, Real.log_div hn.ne' hr.ne', he, Nat.cast_mul, Real.log_mul hm.ne' hl.ne']
  linarith only [hlog, rate, e, neg_le_abs (surprise f x - H f)]

#print axioms cell_error
end
end Reading

