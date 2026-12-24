import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

namespace IntervalMessages

-- Midpoints of m adjacent closed cells, including the last right endpoint.
private theorem cover (l d x : Real) (m : Nat) (hm : 0 < m)
    (hx : l <= x) (hy : x <= l + 2*m*d) :
    exists j : Fin m, |l + 2*j.val*d + d - x| <= d := by
  induction m with
  | zero => exact False.elim (Nat.lt_irrefl _ hm)
  | succ n ih =>
    by_cases h : l + 2*n*d <= x
    . refine Exists.intro (Fin.last n) ?_
      rw [Fin.val_last, abs_le]
      push_cast at hy
      constructor <;> linarith
    have hn : 0 < n := by
      by_contra! hz
      have he := Nat.eq_zero_of_le_zero hz
      subst n
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at h
      exact h hx
    cases ih hn (le_of_not_ge h) with
    | intro j hj => exact Exists.intro j.castSucc hj

theorem optimal (a b e : Real) (m : Nat) (hb : 0 <= b) (hm : 0 < m) :
    (exists guess : Fin m -> Real, forall x : Real, a-b <= x -> x <= a+b ->
      exists j, |guess j - x| <= e) <-> b <= m*e := by
  have hmr : (0 : Real) < m := by exact_mod_cast hm
  let d := b / m
  have hd : 0 <= d := div_nonneg hb hmr.le
  have width : d * m = b := ((div_eq_iff hmr.ne').mp (rfl : b / m = d)).symm
  constructor
  . intro h
    cases h with
    | intro guess good =>
      let point := fun i : Fin (m+1) => a-b + 2*i.val*d
      have pick (i : Fin (m+1)) : exists j, |guess j - point i| <= e := by
        apply good
        . unfold point
          exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hd)
        have hi : (i.val : Real) <= m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
        unfold point
        linarith [mul_le_mul_of_nonneg_right hi hd]
      let code := fun i => (pick i).choose
      by_contra! bad
      have strict : e < d := by
        by_contra! le
        linarith [mul_le_mul_of_nonneg_right le hmr.le]
      have different (i j : Fin (m+1)) (lt : i < j) : Ne (code i) (code j) := by
        intro same
        have step : (i.val : Real) + 1 <= j.val := by
          exact_mod_cast (show i.val + 1 <= j.val from lt)
        have left : guess (code i) - point i <= e := (abs_le.mp (pick i).choose_spec).2
        have right : -e <= guess (code j) - point j := (abs_le.mp (pick j).choose_spec).1
        rw [same] at left
        unfold point at left right
        linarith [mul_le_mul_of_nonneg_right step hd]
      have inj : Function.Injective code := by
        intro i j eq
        exact le_antisymm (le_of_not_gt fun h => different j i h eq.symm)
          (le_of_not_gt fun h => different i j h eq)
      have size := Fintype.card_le_of_injective code inj
      simp at size
  intro bound
  have small : d <= e := by
    by_contra! big
    linarith [mul_lt_mul_of_pos_right big hmr]
  refine Exists.intro (fun j => a-b + 2*j.val*d + d) ?_
  intro x hx hy
  cases cover (a-b) d x m hm hx (by linarith) with
  | intro j hj => exact Exists.intro j (hj.trans small)

end IntervalMessages

#print axioms IntervalMessages.optimal
