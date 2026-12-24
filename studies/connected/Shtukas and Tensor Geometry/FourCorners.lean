import SharpDistance

/- Only one four-point inequality is imposed. Equality means the numerical
   parallelogram identity here. No ambient realization is assumed or proved. -/
namespace Reading
open Real

variable {X A B C : Type} [Fintype X] [Nonempty X]

noncomputable def cornerSlack (D : DistanceLaws) (c : X -> C) (f : X -> A) (g : X -> B) :
    Real :=
  let j := paired f g
  D.d f c ^ 2 + D.d j f ^ 2 + D.d j g ^ 2 + D.d g c ^ 2 -
    (D.d j c ^ 2 + D.d f g ^ 2)

theorem corner_slack (D : DistanceLaws) (c : X -> C) (f : X -> A) (g : X -> B)
    (fc : forall x y, f x = f y -> c x = c y)
    (gc : forall x y, g x = g y -> c x = c y) :
    cornerSlack D c f g = H (paired f g) - H c - D.d f g ^ 2 := by
  have jf : forall x y, paired f g x = paired f g y -> f x = f y :=
    fun _ _ e => congrArg Prod.fst e
  have jg : forall x y, paired f g x = paired f g y -> g x = g y :=
    fun _ _ e => congrArg Prod.snd e
  unfold cornerSlack
  dsimp only
  rw [nested_distance D f c fc, nested_distance D g c gc,
    nested_distance D _ _ jf, nested_distance D _ _ jg,
    nested_distance D (paired f g) c (fun x y e => fc x y (jf x y e))]
  ring

theorem corner_bound (D : DistanceLaws) (c : X -> C) (f : X -> A) (g : X -> B)
    (fc : forall x y, f x = f y -> c x = c y)
    (gc : forall x y, g x = g y -> c x = c y) (test : 0 <= cornerSlack D c f g) :
    D.d f g ^ 2 <= H (paired f g) - H c := by
  rwa [corner_slack D c f g fc gc, sub_nonneg] at test

theorem corner_equality (D : DistanceLaws) (c : X -> C) (f : X -> A) (g : X -> B)
    (fc : forall x y, f x = f y -> c x = c y)
    (gc : forall x y, g x = g y -> c x = c y) :
    cornerSlack D c f g = 0 <-> D.d f g ^ 2 = H (paired f g) - H c := by
  rw [corner_slack D c f g fc gc, sub_eq_zero, eq_comm]

namespace TwoBits

abbrev row : Prod Bool Bool -> Bool := Prod.fst
abbrev col : Prod Bool Bool -> Bool := Prod.snd
abbrev base : Prod Bool Bool -> Unit := fun _ => ()

private theorem bits {Y : Type} (f : Prod Bool Bool -> Y) (k : Nat)
    (hk : forall x, (fiber f x).card = k) : H f = log (4 / (k : Real)) := by
  unfold H avg surprise
  simp only [hk, Fintype.card_prod, Fintype.card_bool, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  norm_num

theorem entropies : H base = 0 /\ H row = log 2 /\ H col = log 2 /\
    H (paired row col) = 2 * log 2 := by
  have hb : forall x, (fiber base x).card = 4 := by
    intro x
    simp [fiber, base, Fintype.card_prod]
  have hr : forall x, (fiber row x).card = 2 := by
    intro x
    have e : fiber row x = {(x.1,false), (x.1,true)} := by
      ext y
      cases y with | mk i j => cases j <;> simp [fiber, row, eq_comm]
    simp [e]
  have hc : forall x, (fiber col x).card = 2 := by
    intro x
    have e : fiber col x = {(false,x.2), (true,x.2)} := by
      ext y
      cases y with | mk i j => cases i <;> simp [fiber, col, eq_comm]
    simp [e]
  have hj : forall x, (fiber (paired row col) x).card = 1 := by
    intro x
    have e : fiber (paired row col) x = {x} := by
      ext y
      change Membership.mem (fiber id x) y <-> _
      simp [fiber, eq_comm]
    simp [e]
  rw [bits _ _ hb, bits _ _ hr, bits _ _ hc, bits _ _ hj]
  norm_num
  have h := log_mul (by norm_num : Ne (2 : Real) 0) (by norm_num : Ne (2 : Real) 0)
  norm_num at h
  linarith only [h]

theorem slack (D : DistanceLaws) :
    cornerSlack D base row col = 2 * log 2 - D.d row col ^ 2 := by
  rw [corner_slack D base row col (fun _ _ _ => rfl) (fun _ _ _ => rfl),
    entropies.1, entropies.2.2.2, sub_zero]

theorem upper_square : upperDistance.d row col ^ 2 = 4 * log 2 := by
  change (sqrt (H (paired row col) - H col) + sqrt (H (paired row col) - H row)) ^ 2 = _
  rw [entropies.2.2.2, entropies.2.2.1, entropies.2.1, two_mul, add_sub_cancel_right,
    <- two_mul, mul_pow, sq_sqrt (log_pos (by norm_num : (1 : Real) < 2)).le]
  norm_num

theorem upper_fails : cornerSlack upperDistance base row col < 0 := by
  rw [slack, upper_square]
  linarith only [log_pos (by norm_num : (1 : Real) < 2)]

theorem feasible (r : Real) :
    (Exists fun D : DistanceLaws => D.d row col = r /\ 0 <= cornerSlack D base row col) <->
    0 <= r /\ r <= sqrt (2 * log 2) := by
  have pos := log_pos (by norm_num : (1 : Real) < 2)
  constructor
  . rintro h
    refine h.elim fun D hD => ?_
    have hd := hD.1
    have test := hD.2
    subst r
    rw [slack, sub_nonneg] at test
    exact And.intro (D.nonneg _ _) (le_sqrt (D.nonneg _ _) (by positivity) |>.mpr test)
  intro h
  have lo := h.1
  have hi := h.2
  have bound := (le_sqrt lo (by positivity : 0 <= 2 * log 2)).mp hi
  have low : entropyDistance.d row col = 0 :=
    entropyDistance_zero row col (entropies.2.1.trans entropies.2.2.1.symm)
  have high : r <= upperDistance.d row col := by
    apply le_of_sq_le_sq _ (upperDistance.nonneg _ _)
    rw [upper_square]
    linarith only [pos, bound]
  refine ((attainable row col r).mpr (And.intro (low.le.trans lo) high)).elim fun D hd => ?_
  exact Exists.intro D (And.intro hd (by rw [slack, hd, sub_nonneg]; exact bound))

theorem endpoints :
    (entropyDistance.d row col = 0 /\ 0 <= cornerSlack entropyDistance base row col) /\
    (Exists fun D : DistanceLaws => D.d row col = sqrt (2 * log 2) /\
      cornerSlack D base row col = 0) := by
  constructor
  . have zero := entropyDistance_zero row col (entropies.2.1.trans entropies.2.2.1.symm)
    refine And.intro zero ?_
    rw [slack, zero, zero_pow (by decide : Ne 2 0), sub_zero]
    exact mul_nonneg (by norm_num) (log_pos (by norm_num : (1 : Real) < 2)).le
  refine ((feasible _).mpr (And.intro (sqrt_nonneg _) le_rfl)).elim fun D h => ?_
  refine Exists.intro D (And.intro h.1 ?_)
  rw [slack, h.1, sq_sqrt, sub_self]
  exact mul_nonneg (by norm_num) (log_pos (by norm_num : (1 : Real) < 2)).le

end TwoBits

#print axioms corner_slack
#print axioms corner_bound
#print axioms corner_equality
#print axioms TwoBits.entropies
#print axioms TwoBits.slack
#print axioms TwoBits.upper_square
#print axioms TwoBits.upper_fails
#print axioms TwoBits.feasible
#print axioms TwoBits.endpoints

end Reading
