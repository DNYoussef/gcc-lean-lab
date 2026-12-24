import Gain
import Coalition

/- Retention is a binary event here. Its success- and failure-conditional
   probabilities x and y give the expected retained fraction in surplus.
   A mean fraction alone does not specify a binary observation channel.
   These comparisons hold x and y fixed as the contest probability changes. -/
namespace RetentionInformation
open Sol.Coalition Fuller.Gain

variable (V p q X L D x y : Real)

theorem event_mean : retained p x y = mix p x y := rfl

noncomputable def updated :=
  surplus V q X L (retained q x y) D - surplus V p X L (retained p x y) D

noncomputable def frozen :=
  surplus V q X L (retained p x y) D - surplus V p X L (retained p x y) D

theorem correction :
    updated V p q X L D x y - frozen V p q X L D x y = -(q-p)*V*(x-y) := by
  unfold updated frozen surplus retained
  ring

-- The estimate holds for any real q, in particular any new probability.
theorem error_bound (hp : 0 <= p) (hu : p <= 1)
    (hx : 0 <= x) (hX : x <= 1) (hy : 0 <= y) (hY : y <= 1) :
    p*(1-p)*(updated V p q X L D x y - frozen V p q X L D x y)^2 <=
      (q-p)^2*V^2*gain p x y := by
  rw [correction]
  have bound : p*(1-p)*(x-y)^2 <= gain p x y := by
    rcases hp.eq_or_lt with e | h
    . subst p; simp [gain, mix]
    rcases hu.eq_or_lt with e | k
    . subst p; simp [gain, mix]
    exact quadratic_floor h k hx hX hy hY
  apply le_trans _ (mul_le_mul_of_nonneg_left bound
    (mul_nonneg (sq_nonneg (q-p)) (sq_nonneg V)))
  exact le_of_eq (by ring)

theorem exact_iff (hp : 0 < p) (hu : p < 1)
    (hx : 0 <= x) (hX : x <= 1) (hy : 0 <= y) (hY : y <= 1)
    (jump : Ne ((q-p)*V) 0) :
    updated V p q X L D x y = frozen V p q X L D x y <-> gain p x y = 0 := by
  rw [<- sub_eq_zero, correction, neg_mul, neg_mul, neg_eq_zero,
      mul_eq_zero, or_iff_right jump, sub_eq_zero, no_gain_iff hp hu hx hX hy hY]

-- At the initial probability the reports have equal means and equal surplus.
-- At the new probability the updated surpluses have opposite signs.
theorem reversal :
    retained (1/2) (1/2) (1/2) = retained (1/2) 1 0 /\
    surplus 1 (1/2) (3/5) (1/5) (retained (1/2) (1/2) (1/2)) 0 =
      surplus 1 (1/2) (3/5) (1/5) (retained (1/2) 1 0) 0 /\
    0 < surplus 1 (3/4) (3/5) (1/5) (retained (3/4) (1/2) (1/2)) 0 /\
    surplus 1 (3/4) (3/5) (1/5) (retained (3/4) 1 0) 0 < 0 /\
    gain (1/2) (1/2) (1/2) = 0 /\ 0 < gain (1/2) 1 0 := by
  have floor := quadratic_floor (p := 1/2) (x := 1) (y := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [surplus, retained]
  constructor
  . apply (no_gain_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr
    rfl
  . linarith

#print axioms event_mean
#print axioms correction
#print axioms error_bound
#print axioms exact_iff
#print axioms reversal
end RetentionInformation
