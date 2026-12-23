import Gain

/-! Stability of a comparison after a positive Bayesian update.
KL is posterior relative to prior, in natural logarithm units. -/
set_option autoImplicit false
namespace Fuller.Rank
open Observations.Flux

variable {I : Type} {s : Finset I} (post pre : I -> GK.Pos)
  (ha : s.sum (fun i => (post i).val) = 1)
  (hb : s.sum (fun i => (pre i).val) = 1)
  {i j : I}

include ha hb

/-- The change in any pairwise probability margin costs relative entropy.
The factor four comes from the existing nonsharp variation bound. -/
theorem margin (hi : Membership.mem s i) (hj : Membership.mem s j) (ne : Ne i j) :
    (((post i).val - (post j).val) - ((pre i).val - (pre j).val))^2 <=
    4 * kl s post pre := by
  classical
  let d (k : I) := (post k).val - (pre k).val
  have b := Fuller.Gain.update_bound s post pre ha hb
  have sub : forall k, Membership.mem ({i,j} : Finset I) k -> Membership.mem s k := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl <;> assumption
  have step : ({i,j} : Finset I).sum (fun k => |d k|) <= s.sum (fun k => |d k|) :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => abs_nonneg _)
  rw [Finset.sum_pair ne] at step
  have l := (abs_sub _ _).trans step
  have w := mul_self_le_mul_self (abs_nonneg _) l
  rw [<- sq,<- sq,sq_abs] at w
  unfold d at w
  rw [show ((post i).val - (post j).val) - ((pre i).val - (pre j).val) =
      ((post i).val - (pre i).val) - ((post j).val - (pre j).val) by ring]
  linarith only [b,w]

/-- A sufficient certificate for retaining the prior order. The converse
would be false. A large update can reinforce the original ordering. -/
theorem stable (hi : Membership.mem s i) (hj : Membership.mem s j) (ahead : (pre j).val < (pre i).val)
    (small : kl s post pre < ((pre i).val - (pre j).val)^2 / 4) :
    (post j).val < (post i).val := by
  have ne : Ne i j := by intro h; subst j; exact lt_irrefl _ ahead
  have h := margin post pre ha hb hi hj ne
  by_contra! flipped
  nlinarith [mul_nonneg (sub_nonneg.mpr flipped) (sub_nonneg.mpr ahead.le),
    sq_nonneg ((post i).val - (post j).val)]

end Fuller.Rank

#print axioms Fuller.Rank.margin
#print axioms Fuller.Rank.stable
