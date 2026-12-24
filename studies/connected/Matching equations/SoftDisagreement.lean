import RepeatedReports

/- Finite nonempty supports, real scores, positive temperatures.
   All equalities of probability weights concern the specified support. -/
namespace SoftDisagreement
open Finset Real CrossMath.Maslov
noncomputable section
variable {A : Type} (s : Finset A)

def weight (w : Real) (x : A -> Real) (i : A) :=
  exp (x i / w) / s.sum (fun j => exp (x j / w))

def D (p q : A -> Real) := s.sum fun i => p i * log (p i / q i)

variable {s} (hs : s.Nonempty)
include hs in
private theorem partition_pos (w : Real) (x : A -> Real) :
    0 < s.sum (fun i => exp (x i / w)) :=
  sum_pos (fun _ _ => exp_pos _) hs

include hs in
theorem weight_pos (w : Real) (x : A -> Real) (i : A) : 0 < weight s w x i :=
  div_pos (exp_pos _) (partition_pos hs w x)

include hs in
theorem weight_sum (w : Real) (x : A -> Real) : s.sum (weight s w x) = 1 := by
  unfold weight
  rw [<- sum_div, div_self (partition_pos hs w x).ne']

include hs in
theorem log_weight {w : Real} (hw : 0 < w) (x : A -> Real) (i : A) :
    w * log (weight s w x i) = x i - finiteSoft s x w := by
  rw [weight, log_div (exp_pos _).ne' (partition_pos hs w x).ne', log_exp, mul_sub]
  unfold finiteSoft
  have cancel : w * (x i / w) = x i := by field_simp
  rw [cancel]

include hs in
theorem gap_identity {w t : Real} (hw : 0 < w) (ht : 0 < t) (x y z : A -> Real) :
    let r := weight s (w+t) z
    finiteSoft s x w + finiteSoft s y t - finiteSoft s z (w+t) =
      s.sum (fun i => r i * (x i + y i - z i)) +
      w * D s r (weight s w x) + t * D s r (weight s t y) := by
  let r := weight s (w+t) z
  let gap := finiteSoft s x w + finiteSoft s y t - finiteSoft s z (w+t)
  have avg : gap = s.sum (fun i => r i * gap) := by
    rw [<- sum_mul, weight_sum hs, one_mul]
  dsimp only
  refine avg.trans ?_
  rw [D, D, mul_sum, mul_sum, <- sum_add_distrib, <- sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hr := (weight_pos hs (w+t) z i).ne'
  rw [log_div hr (weight_pos hs w x i).ne', log_div hr (weight_pos hs t y i).ne']
  unfold r gap
  linear_combination (weight s (w+t) z i) *
    (log_weight hs hw x i + log_weight hs ht y i - log_weight hs (add_pos hw ht) z i)

private theorem atom {a b : Real} (ha : 0 < a) (hb : 0 < b) :
    0 <= a * log (a/b) - a + b /\ (a * log (a/b) - a + b = 0 <-> a = b) := by
  by_cases eq : a = b
  . subst b
    simp [ha.ne']
  have ne : Ne (b/a) 1 := by
    intro h
    exact eq ((div_eq_iff ha.ne').mp h |>.trans (one_mul a)).symm
  have bound := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hb ha) ne) ha
  have cancel : a * (b/a) = b := by field_simp
  rw [log_div hb.ne' ha.ne', mul_sub a (b/a) 1, cancel] at bound
  rw [log_div ha.ne' hb.ne']
  have strict : 0 < a * (log a - log b) - a + b := by linarith
  exact And.intro strict.le (iff_of_false strict.ne' eq)

theorem D_spec (p q : A -> Real)
    (hp : forall i, Membership.mem s i -> 0 < p i)
    (hq : forall i, Membership.mem s i -> 0 < q i)
    (sp : s.sum p = 1) (sq : s.sum q = 1) :
    0 <= D s p q /\ (D s p q = 0 <-> forall i, Membership.mem s i -> p i = q i) := by
  have e : D s p q = s.sum (fun i => p i * log (p i/q i) - p i + q i) := by
    rw [sum_add_distrib, sum_sub_distrib, sp, sq, sub_add_cancel, D]
  rw [e]
  have nn := fun i hi => (atom (hp i hi) (hq i hi)).1
  refine And.intro (sum_nonneg nn) ?_
  rw [sum_eq_zero_iff_of_nonneg nn]
  exact forall_congr' fun i => forall_congr' fun hi => (atom (hp i hi) (hq i hi)).2

include hs in
theorem gap_zero_iff {w t : Real} (hw : 0 < w) (ht : 0 < t) (x y z : A -> Real)
    (bound : forall i, Membership.mem s i -> z i <= x i + y i) :
    let r := weight s (w+t) z
    finiteSoft s x w + finiteSoft s y t - finiteSoft s z (w+t) = 0 <->
      forall i, Membership.mem s i ->
        z i = x i + y i /\ r i = weight s w x i /\ r i = weight s t y i := by
  let r := weight s (w+t) z
  have pos := weight_pos hs (w+t) z
  have spec := fun (a : Real) (v : A -> Real) =>
    D_spec r (weight s a v) (fun i _ => pos i) (fun i _ => weight_pos hs a v i)
      (weight_sum hs (w+t) z) (weight_sum hs a v)
  have g := spec w x
  have f := spec t y
  have nn := fun i hi => mul_nonneg (pos i).le (sub_nonneg.mpr (bound i hi))
  dsimp only
  rw [gap_identity hs hw ht]
  constructor
  . intro h
    have hg := mul_nonneg hw.le g.1
    have hf := mul_nonneg ht.le f.1
    have ha := sum_nonneg nn
    unfold r at *
    have zero := (sum_eq_zero_iff_of_nonneg nn).mp (by linarith)
    have zg := g.2.mp ((mul_eq_zero.mp (show w * D s (weight s (w+t) z) (weight s w x) = 0
      by linarith)).resolve_left hw.ne')
    have zf := f.2.mp ((mul_eq_zero.mp (show t * D s (weight s (w+t) z) (weight s t y) = 0
      by linarith)).resolve_left ht.ne')
    intro i hi
    exact And.intro (sub_eq_zero.mp ((mul_eq_zero.mp (zero i hi)).resolve_left (pos i).ne')).symm
      (And.intro (zg i hi) (zf i hi))
  intro h
  have zg := g.2.mpr (fun i hi => (h i hi).2.1)
  have zf := f.2.mpr (fun i hi => (h i hi).2.2)
  unfold r at zg zf
  rw [zg, zf, mul_zero, mul_zero, add_zero, add_zero]
  exact sum_eq_zero fun i hi => by rw [(h i hi).1, sub_self, mul_zero]

end
end SoftDisagreement

#print axioms SoftDisagreement.weight_pos
#print axioms SoftDisagreement.weight_sum
#print axioms SoftDisagreement.log_weight
#print axioms SoftDisagreement.gap_identity
#print axioms SoftDisagreement.D_spec
#print axioms SoftDisagreement.gap_zero_iff
