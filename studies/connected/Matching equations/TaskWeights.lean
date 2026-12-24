import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/- Each task has one loss difference and one weight shared by both policies.
   These are totals. Dividing both by the same positive sum preserves signs. -/
namespace TaskWeights
open Finset
noncomputable section

variable {I : Type} [Fintype I] (d : I -> Real) (R : Real)

def P := univ.sum fun i => max (d i) 0
def N := univ.sum fun i => max (-d i) 0
def total (w : I -> Real) := univ.sum fun i => w i * d i
def allowed (w : I -> Real) := forall i, 1 <= w i /\ w i <= R

def low (i : I) := if 0 <= d i then 1 else R
def high (i : I) := if 0 <= d i then R else 1

theorem bounds (w : I -> Real) (hw : allowed R w) :
    P d - R * N d <= total d w /\ total d w <= R * P d - N d := by
  unfold P N total
  rw [mul_sum, mul_sum, <- sum_sub_distrib, <- sum_sub_distrib]
  constructor <;> apply sum_le_sum <;> intro i _
  . rcases le_total 0 (d i) with h | h
    . rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), mul_zero, sub_zero]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw i).1 h
    rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), mul_neg, zero_sub, neg_neg]
    exact mul_le_mul_of_nonpos_right (hw i).2 h
  rcases le_total 0 (d i) with h | h
  . rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    exact mul_le_mul_of_nonneg_right (hw i).2 h
  rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), mul_zero, zero_sub, neg_neg]
  simpa only [one_mul] using mul_le_mul_of_nonpos_right (hw i).1 h

theorem extrema (hR : 1 <= R) :
    (allowed R (low d R) /\ total d (low d R) = P d - R * N d) /\
    (allowed R (high d R) /\ total d (high d R) = R * P d - N d) := by
  unfold allowed low high total P N
  rw [mul_sum, mul_sum, <- sum_sub_distrib, <- sum_sub_distrib]
  constructor <;> constructor
  . intro i; split <;> simp [hR]
  . apply sum_congr rfl
    intro i _
    dsimp only
    split
    . rename_i h
      simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    rename_i h
    simp [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
  . intro i; split <;> simp [hR]
  apply sum_congr rfl
  intro i _
  dsimp only
  split
  . rename_i h
    simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  rename_i h
  simp [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]

theorem baseline : total d (fun _ => 1) = P d - N d := by
  have h := (extrema d 1 le_rfl).1.2
  simpa [total, low] using h

theorem reversal_iff (hR : 1 <= R) (lead : N d < P d) (loss : 0 < N d) :
    (0 < total d (fun _ => 1) /\ exists w, allowed R w /\ total d w < 0) <->
      P d / N d < R := by
  have cancel : P d / N d * N d = P d := by field_simp
  rw [baseline]
  conv_rhs => rw [<- mul_lt_mul_iff_of_pos_right loss, cancel]
  constructor
  . intro ok
    cases ok.2; rename_i w h
    linarith only [(bounds d R w h.1).1, h.2]
  intro h
  have best := (extrema d R hR).1
  exact And.intro (sub_pos.mpr lead) (Exists.intro _ (And.intro best.1 (by rw [best.2]; linarith)))

theorem tie (lead : N d < P d) (loss : 0 < N d) :
    let r := P d / N d
    allowed r (low d r) /\ total d (low d r) = 0 /\
      forall w, allowed r w -> 0 <= total d w := by
  have hr := (one_le_div loss).mpr lead.le
  have zero : P d - P d / N d * N d = 0 := by field_simp; simp
  have best := (extrema d _ hr).1
  exact And.intro best.1 (And.intro (best.2.trans zero)
    (fun w hw => zero.ge.trans (bounds d _ w hw).1))

end
#print axioms bounds
#print axioms extrema
#print axioms baseline
#print axioms reversal_iff
#print axioms tie
end TaskWeights
