import Carse.Alignment
import Carse.TigerDeterrence
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Carse.Alignment.GuardianSwarm

/- Expected payoff comparisons only. For probability interpretations take
   0 <= pivot <= P <= 1. The identities also hold outside this range.
   Group commitment, loss of a bond and absence of retaliation are inputs.
   No theorem establishes anonymity, commitment or a Nash equilibrium. -/

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def joinPayoff (P free defeat R cost : K) : K :=
  P*free + (1-P)*(defeat-R) - cost

def defectPayoff (P pivot free cage bribe : K) : K :=
  (P-pivot)*free + (1-P+pivot)*(cage+bribe)

theorem defect_minus_join (P pivot free defeat R cost cage bribe : K) :
    defectPayoff P pivot free cage bribe - joinPayoff P free defeat R cost =
      cost + (1-P)*(cage+bribe-(defeat-R)) - pivot*(free-(cage+bribe)) := by
  unfold defectPayoff joinPayoff
  linarith

theorem hedonic_bribe_collapse (P pivot free defeat R cost cage bribe : K)
    (hp : P <= 1) (hi : 0 <= pivot) (hc : 0 < cost)
    (win : free <= cage+bribe) (loss : defeat-R <= cage+bribe) :
    joinPayoff P free defeat R cost < defectPayoff P pivot free cage bribe := by
  apply sub_pos.mp
  rw [defect_minus_join]
  have a := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr loss)
  have b := mul_nonpos_of_nonneg_of_nonpos hi (sub_nonpos.mpr win)
  linarith

-- This version needs no sign choice. Equality gives indifference.
theorem large_swarm_pivot_collapse (P pivot free defeat R cost cage bribe : K) :
    joinPayoff P free defeat R cost < defectPayoff P pivot free cage bribe <->
      pivot*(free-(cage+bribe)) < cost + (1-P)*(cage+bribe-(defeat-R)) := by
  rw [<- sub_pos, defect_minus_join, sub_pos]

-- Dividing to obtain a cutoff for one person's pivot requires a positive gap.
theorem pivot_threshold (P pivot free defeat R cost cage bribe : K)
    (gap : cage+bribe < free) :
    joinPayoff P free defeat R cost < defectPayoff P pivot free cage bribe <->
      pivot < (cost+(1-P)*(cage+bribe-(defeat-R))) / (free-(cage+bribe)) := by
  rw [large_swarm_pivot_collapse]
  have pos := sub_pos.mpr gap
  field_simp

-- Compare acting together against nobody joining, with the same payoff on
-- defeat either way. The full change in P need not equal any member's pivot.
theorem precommitted_relational_swarm_stable (P P0 free defeat cost : K) :
    P0*free + (1-P0)*defeat < joinPayoff P free defeat 0 cost <->
      cost < (P-P0)*(free-defeat) := by
  unfold joinPayoff
  constructor <;> intro h <;> linarith

-- Here a nonparticipant loses the bond on success. Cage is the full
-- nonparticipant payoff on failure. R = 0 is stipulated for participants.
theorem relational_anonymized_post_attack_stable (P pivot free defeat cost cage bond : K)
    (hp : P <= 1) (hi : 0 <= pivot)
    (win : cage < free) (loss : cage < defeat)
    (bond_covers : cost < (P-pivot)*bond) :
    defectPayoff P pivot (free-bond) cage 0 < joinPayoff P free defeat 0 cost := by
  have pivot_gain := mul_nonneg hi (sub_nonneg.mpr win.le)
  have loss_gain := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr loss.le)
  unfold defectPayoff joinPayoff
  linarith


-- Pure contest arithmetic, with a positive integer power.
theorem kingmaker_flips_tullock_odds (A B S : K) (r : Nat)
    (ha : 0 < A) (power : 1 <= r) (swing : A-B < S) :
    A^r / (A^r + (B+S)^r) < 1/2 := by
  have h : A < B+S := by linarith
  have rise : A^r < (B+S)^r := by
    induction r with
    | zero => exact False.elim (Nat.not_succ_le_zero _ power)
    | succ r ih =>
      cases r with
      | zero => simpa using h
      | succ n =>
        rw [pow_succ, pow_succ (B+S)]
        exact lt_trans (mul_lt_mul_of_pos_right (ih (Nat.succ_pos n)) ha)
          (mul_lt_mul_of_pos_left h (pow_pos (ha.trans h) _))
  have pos := add_pos (pow_pos ha r) (pow_pos (ha.trans h) r)
  field_simp
  linarith

-- Certain success, equal division, no retained substitute benefit.
-- N is the positive group size expressed in the payoff field.
theorem small_footprint_deters_even_omnipotent_cartel (V N f b d : K)
    (hv : 0 < V) (hn : 0 < N) (hd : d < 1) (small : f < N*b) :
    (V/N)/(1-d) < (((1-f)/N+b)*V)/(1-d) := by
  apply div_lt_div_of_pos_right _ (sub_pos.mpr hd)
  field_simp
  linarith

end

-- Common failure payoff 1. Joint participation raises the win probability
-- from 20% to 80%, yet a single departure reduces it to 79% and saves 1.
theorem collective_lift_with_free_riding :
    let joint := joinPayoff (4/5 : Rat) 10 1 0 1
    let alone := defectPayoff (4/5 : Rat) (1/100) 10 1 0
    let absent := (1/5 : Rat)*10 + (1-1/5)*1
    absent = 14/5 /\ joint = 36/5 /\ alone = 811/100 /\
    absent < joint /\ joint < alone := by
  norm_num [joinPayoff, defectPayoff]

end Carse.Alignment.GuardianSwarm

