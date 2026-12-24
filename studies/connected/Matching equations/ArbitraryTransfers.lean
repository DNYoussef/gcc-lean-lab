import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace ArbitraryTransfers
open Finset
variable {A : Type} [Fintype A] [DecidableEq A]

/-- The lower cut is tightest on the accounts selecting the first term. -/
private theorem lower_cut (a c : A -> Real) :
    (forall I : Finset A, I.sum a <= (Compl.compl I).sum c) <->
    univ.sum (fun i => max (a i) (-c i)) <= 0 := by
  let f := fun i => max (a i) (-c i)
  constructor
  . intro h
    let I := univ.filter (fun i => -c i <= a i)
    have e : I.sum f = I.sum a := by
      apply sum_congr rfl
      intro i hi
      exact max_eq_left (mem_filter.mp hi).2
    have d : (Compl.compl I).sum f = -(Compl.compl I).sum c := by
      rw [<- sum_neg_distrib]
      apply sum_congr rfl
      intro i hi
      have hn := mem_compl.mp hi
      simp only [I, mem_filter, mem_univ, true_and, not_le] at hn
      exact max_eq_right hn.le
    change univ.sum f <= 0
    rw [<- sum_add_sum_compl I f, e, d]
    linarith [h I]
  intro h I
  have e : I.sum a <= I.sum f := sum_le_sum fun i _ => le_max_left _ _
  have d : -(Compl.compl I).sum c <= (Compl.compl I).sum f := by
    rw [<- sum_neg_distrib]
    exact sum_le_sum fun i _ => le_max_right _ _
  change univ.sum f <= 0 at h
  rw [<- sum_add_sum_compl I f] at h
  linarith

omit [DecidableEq A] in
private theorem interpolate (a b : A -> Real) (ok : forall i, a i <= b i)
    (lo : univ.sum a <= 0) (hi : 0 <= univ.sum b) :
    exists d : A -> Real, univ.sum d = 0 /\ forall i, a i <= d i /\ d i <= b i := by
  by_cases hz : univ.sum a = 0
  . exact Exists.intro a (And.intro hz (fun i => And.intro le_rfl (ok i)))
  let w := univ.sum b - univ.sum a
  have hw : 0 < w := sub_pos.mpr ((lt_of_le_of_ne lo hz).trans_le hi)
  let t := -univ.sum a / w
  have ht : 0 <= t := div_nonneg (neg_nonneg.mpr lo) hw.le
  have he : t <= 1 := (div_le_one hw).mpr (by unfold w; linarith)
  refine Exists.intro (fun i => a i + t*(b i-a i)) (And.intro ?_ ?_)
  . rw [sum_add_distrib, <- mul_sum, sum_sub_distrib]
    change univ.sum a + (-univ.sum a / w)*w = 0
    rw [(div_eq_iff hw.ne').mp (rfl : -univ.sum a / w = -univ.sum a / w) |>.symm, add_neg_cancel]
  intro i
  have hn := sub_nonneg.mpr (ok i)
  exact And.intro (le_add_of_nonneg_right (mul_nonneg ht hn))
    (by linarith [mul_le_mul_of_nonneg_right he hn])

/-- One transfer. A nonempty intersection already forces ordered bounds
    and nonnegative caps, so neither is an additional hypothesis. -/
theorem edge_iff (p lo hi c : A -> Real) :
    (exists q : A -> Real, univ.sum q = univ.sum p /\ forall i,
      lo i <= q i /\ q i <= hi i /\ p i-c i <= q i /\ q i <= p i+c i) <->
    (forall i, max (lo i) (p i-c i) <= min (hi i) (p i+c i)) /\
    (forall I : Finset A, I.sum (fun i => lo i-p i) <= (Compl.compl I).sum c) /\
    (forall I : Finset A, I.sum (fun i => p i-hi i) <= (Compl.compl I).sum c) := by
  rw [lower_cut, lower_cut]
  let a := fun i => max (lo i-p i) (-c i)
  let b := fun i => -max (p i-hi i) (-c i)
  constructor
  . intro h
    cases h with
    | intro q hq =>
      refine And.intro ?_ (And.intro ?_ ?_)
      . intro i
        have v := hq.2 i
        exact le_trans (max_le v.1 v.2.2.1) (le_min v.2.1 v.2.2.2)
      . apply le_trans (b := univ.sum fun i => q i-p i)
        . apply sum_le_sum
          intro i _
          exact max_le (by linarith [(hq.2 i).1]) (by linarith [(hq.2 i).2.2.1])
        rw [sum_sub_distrib, hq.1, sub_self]
      . apply le_trans (b := univ.sum fun i => p i-q i)
        . apply sum_le_sum
          intro i _
          exact max_le (by linarith [(hq.2 i).2.1]) (by linarith [(hq.2 i).2.2.2])
        rw [sum_sub_distrib, hq.1, sub_self]
  intro h
  have ok : forall i, a i <= b i := by
    intro i
    have v := max_le_iff.mp (h.1 i)
    have u := le_min_iff.mp v.1
    have w := le_min_iff.mp v.2
    unfold a b
    rw [le_neg, max_le_iff]
    constructor <;> rw [le_neg, max_le_iff] <;> constructor <;> linarith [u.1,u.2,w.1,w.2]
  have upper : 0 <= univ.sum b := by
    unfold b
    rw [sum_neg_distrib]
    exact neg_nonneg.mpr h.2.2
  cases interpolate a b ok h.2.1 upper with
  | intro d hd =>
    refine Exists.intro (fun i => p i + d i) (And.intro ?_ ?_)
    . rw [sum_add_distrib, hd.1, add_zero]
    intro i
    have l := max_le_iff.mp (hd.2 i).1
    have u := max_le_iff.mp (le_neg.mp (hd.2 i).2)
    exact And.intro (by linarith [l.1]) (And.intro (by linarith [u.1])
      (And.intro (by linarith [l.2]) (by linarith [u.2])))

end ArbitraryTransfers

#print axioms ArbitraryTransfers.edge_iff
