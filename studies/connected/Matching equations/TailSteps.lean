import GrossmanKatz.Weighted

/- Nonnegative masses suffice. When they sum to one the tails are probabilities. -/
namespace TailSteps
open GK
noncomputable section

variable {I : Type} [Fintype I] (u : Weight) (p x : I -> Real)

def curve (s : Real) : Real :=
  Finset.univ.sum fun i => p i * max 0 (u.mass s (x i))

def above (s : Real) : Real :=
  Finset.univ.sum fun i => if s < x i then p i else 0

def atLeast (s : Real) : Real :=
  Finset.univ.sum fun i => if s <= x i then p i else 0

def clean (a b : Real) : Prop :=
  forall i, a < x i -> x i < b -> p i = 0

variable {a b c : Real}

theorem bounds (hp : forall i, 0 <= p i) (hab : a < b) :
    atLeast p x b <= -u.gradient (curve u p x) a b /\
    -u.gradient (curve u p x) a b <= above p x a := by
  have h := u.mass_pos hab
  have point (t : Real) :
      (if b <= t then u.mass a b else 0) <= max 0 (u.mass a t) - max 0 (u.mass b t) /\
      max 0 (u.mass a t) - max 0 (u.mass b t) <= (if a < t then u.mass a b else 0) := by
    have add := u.mass_add a b t
    by_cases hb : b <= t
    . have ht : 0 <= u.mass b t := by
        rw [Weight.mass_eq]
        exact sub_nonneg.mpr (u.strictMono_primitive.monotone hb)
      rw [if_pos hb, if_pos (hab.trans_le hb), max_eq_right ht,
        max_eq_right (u.mass_pos (hab.trans_le hb)).le]
      constructor <;> linarith
    . rw [if_neg hb, max_eq_left (show u.mass b t <= 0 by
        rw [Weight.mass_eq]
        exact sub_nonpos.mpr (u.strictMono_primitive.monotone (not_le.mp hb).le)), sub_zero]
      refine And.intro (le_max_left _ _) ?_
      split
      . exact max_le h.le (by have := u.mass_pos (not_le.mp hb)
                              have := u.mass_add b t b
                              rw [Weight.mass_self] at this
                              linarith)
      . rename_i ha
        rw [Weight.mass_eq]
        exact max_le le_rfl (sub_nonpos.mpr (u.strictMono_primitive.monotone (not_lt.mp ha)))
  have clear (l m r : Real) :
      (l <= m / u.mass a b /\ m / u.mass a b <= r) <->
      (l * u.mass a b <= m /\ m <= r * u.mass a b) := by
    field_simp
  rw [Weight.gradient, neg_div', neg_sub, clear]
  unfold atLeast above curve
  rw [Finset.sum_mul, Finset.sum_mul, <- Finset.sum_sub_distrib]
  constructor
  . apply Finset.sum_le_sum
    intro i _
    rw [<- mul_sub]
    simpa only [ite_mul, mul_ite, zero_mul, mul_zero] using
      mul_le_mul_of_nonneg_left (point (x i)).1 (hp i)
  . apply Finset.sum_le_sum
    intro i _
    rw [<- mul_sub]
    simpa only [ite_mul, mul_ite, zero_mul, mul_zero] using
      mul_le_mul_of_nonneg_left (point (x i)).2 (hp i)

theorem tails (hp : forall i, 0 <= p i) (hab : a < b) (free : clean p x a b) :
    -u.gradient (curve u p x) a b = above p x a /\ above p x a = atLeast p x b := by
  have eq : above p x a = atLeast p x b := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : b <= x i
    . rw [if_pos hi, if_pos (hab.trans_le hi)]
    rw [if_neg hi]
    split
    . exact free i (by assumption) (not_le.mp hi)
    . rfl
  have h := bounds u p x hp hab
  exact And.intro (le_antisymm h.2 (eq.le.trans h.1)) eq

theorem atom (hp : forall i, 0 <= p i) (hab : a < b) (hbc : b < c)
    (left : clean p x a b) (right : clean p x b c) :
    -u.gradient (curve u p x) a b - (-u.gradient (curve u p x) b c) =
      Finset.univ.sum fun i => if x i = b then p i else 0 := by
  have ha := (tails u p x hp hab left).1
  have he := (tails u p x hp hab left).2
  rw [ha, he, (tails u p x hp hbc right).1]
  unfold atLeast above
  rw [<- Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases lt_trichotomy (x i) b with h | h | h
  . simp [h.not_ge, h.not_gt, h.ne]
  . simp [h]
  . simp [h.le, h, h.ne']

end
end TailSteps

#print axioms TailSteps.bounds
#print axioms TailSteps.tails
#print axioms TailSteps.atom
