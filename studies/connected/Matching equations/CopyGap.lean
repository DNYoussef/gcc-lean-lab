import RepeatedReports

/- Scalar rules for the specified direct-sum scores only. At width zero
   the maximum of a nonempty constant list is its common entry. -/
namespace CopyGap
open Finset Real CrossMath.Maslov
noncomputable section

def gap (x z F theta : Real) := x + theta * log F - z

def repeatedSoft (n : Nat) (x w : Real) :=
  if 0 < w then finiteSoft univ (fun _ : Fin n => x) w else x

variable {n : Nat} {w F theta : Real} (x z : Real)

theorem score (hn : 0 < n) (hw : 0 <= w) :
    repeatedSoft n x w = x + w * log n := by
  rcases hw.eq_or_lt with e | h
  . subst w; simp [repeatedSoft]
  rw [repeatedSoft, if_pos h, RepeatedReports.repeated h n hn]

theorem finite_place (hn : 0 < n) (hw : 0 <= w) :
    gap (repeatedSoft n x w) (repeatedSoft n z w) F theta = gap x z F theta := by
  rw [score x hn hw, score z hn hw]
  unfold gap
  ring

theorem wrong_width (hn : 0 < n) (hw : 0 <= w) (hf : 0 < F) :
    gap (repeatedSoft n x w) (repeatedSoft n z w) (sqrt n * F) theta -
      gap x z F theta = theta / 2 * log n := by
  have h : 0 < (n : Real) := Nat.cast_pos.mpr hn
  rw [score x hn hw, score z hn hw]
  unfold gap
  rw [log_mul (sqrt_pos.mpr h).ne' hf.ne', log_sqrt h.le]
  ring

theorem wrong_positive (hn : 1 < n) (hw : 0 <= w) (hf : 0 < F) (ht : 0 < theta) :
    gap x z F theta <
      gap (repeatedSoft n x w) (repeatedSoft n z w) (sqrt n * F) theta := by
  apply sub_pos.mp
  rw [wrong_width x z (by omega) hw hf]
  exact mul_pos (half_pos ht) (log_pos (by exact_mod_cast hn))

theorem infinite_place (hn : 0 < n) (hw : 0 <= w) (hf : 0 < F) (ht : 0 < theta) :
    gap (repeatedSoft n x w) (repeatedSoft n z (w + theta/2)) (sqrt n * F) theta =
      gap x z F theta := by
  have shift := wrong_width (theta := theta) x z hn hw hf
  rw [score z hn hw] at shift
  rw [score z hn (add_nonneg hw (half_pos ht).le)]
  unfold gap at *
  linarith

/-- A common norm ceiling suffices for unequal finite blocks. -/
theorem unequal {I : Type} (s : Finset I) (hs : s.Nonempty) (a b f : I -> Real)
    {M : Real} (hw : 0 < w) (ht : 0 < theta)
    (positive : forall i, Membership.mem s i -> 0 < f i)
    (cap : forall i, Membership.mem s i -> f i <= M)
    (localBound : forall i, Membership.mem s i -> b i <= a i + theta * log (f i)) :
    finiteSoft s b w <= finiteSoft s a w + theta * log M /\
    (finiteSoft s b w = finiteSoft s a w + theta * log M <->
      forall i, Membership.mem s i -> b i = a i + theta * log (f i) /\ f i = M) := by
  let c := theta * log M
  let top := fun i => a i + c
  have shift : finiteSoft s top w = finiteSoft s a w + theta * log M := by
    have pos : 0 < s.sum (fun i => exp (a i / w)) := sum_pos (fun _ _ => exp_pos _) hs
    unfold finiteSoft top
    simp only [add_div, exp_add, <- sum_mul]
    rw [log_mul pos.ne' (exp_pos _).ne', log_exp, mul_add]
    have cancel : w * (c / w) = c := by field_simp
    rw [cancel]
  have bound (i) (hi : Membership.mem s i) : b i <= top i :=
    (localBound i hi).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (log_le_log (positive i hi) (cap i hi)) ht.le) _)
  have mono (i) (hi : Membership.mem s i) : exp (b i / w) <= exp (top i / w) :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right (bound i hi) hw.le)
  have pos : 0 < s.sum (fun i => exp (b i / w)) := sum_pos (fun _ _ => exp_pos _) hs
  rw [<- shift]
  refine And.intro (mul_le_mul_of_nonneg_left (log_le_log pos (sum_le_sum mono)) hw.le) ?_
  constructor
  . intro equal i hi
    have tight : b i = top i := by
      by_contra ne
      have strict := exp_lt_exp.mpr (div_lt_div_of_pos_right (lt_of_le_of_ne (bound i hi) ne) hw)
      exact (mul_lt_mul_of_pos_left (log_lt_log pos
        (sum_lt_sum mono (Exists.intro i (And.intro hi strict)))) hw).ne equal
    have sat : f i = M := by
      by_contra ne
      have lt := mul_lt_mul_of_pos_left
        (log_lt_log (positive i hi) (lt_of_le_of_ne (cap i hi) ne)) ht
      unfold top c at tight
      linarith only [tight, lt, localBound i hi]
    exact And.intro (by rw [sat]; exact tight) sat
  intro all
  unfold finiteSoft
  congr 2
  apply sum_congr rfl
  intro i hi
  rw [(all i hi).1, (all i hi).2]

#print axioms unequal
end
#print axioms score
#print axioms finite_place
#print axioms wrong_width
#print axioms wrong_positive
#print axioms infinite_place
end CopyGap
