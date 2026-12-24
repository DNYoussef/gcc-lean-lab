import Frontier.Reserve
import Mathlib.Tactic.NormNum

/- Separate stabilization cash from an endowment. A draw joins income
   before an equal split between residents and reinvestment. The saving on
   draws per extra unit locked up is bounded under low yield sums.
   There is no interest on the cash and no terminal cash requirement. -/
set_option autoImplicit false
noncomputable section
namespace Liquid
open Frontier.Reserve

def rates : List Stage -> Real
  | [] => 0
  | s :: t => s.rate + rates t

def pay (s : Stage) (p x : Real) := half s p s.need + x/2

def gap (s : Stage) (p : Real) := max 0 (2*(s.floor - half s p s.need))

def draws : List Stage -> Real -> Real
  | [], _ => 0
  | s :: t, p => gap s p + draws t (p + pay s p (gap s p))

-- Even extra spending or a discretionary transfer before a later shortfall
-- is permitted in this pathwise lower bound. A plan may know the future.
def possible : List Stage -> Real -> Real -> Prop
  | [], _, cash => 0 <= cash
  | s :: t, p, cash => exists spend x : Real, s.need <= spend /\ 0 <= x /\
      s.floor <= half s p spend + x/2 /\
      possible t (p + (half s p spend + x/2)) (cash-x)

theorem ratesNonneg (t : List Stage) : 0 <= rates t := by
  induction t with
  | nil => exact le_rfl
  | cons s _ ih => exact add_nonneg s.positive.le ih

theorem gapCovers (s : Stage) (p : Real) : s.floor <= pay s p (gap s p) := by
  have h : 2*(s.floor - half s p s.need) <= gap s p := le_max_right _ _
  unfold pay
  linarith only [h]

theorem realize (t : List Stage) (p cash : Real) (enough : draws t p <= cash) :
    possible t p cash := by
  induction t generalizing p cash with
  | nil => exact enough
  | cons s t ih =>
    refine Exists.intro s.need (Exists.intro (gap s p) (And.intro le_rfl
      (And.intro (le_max_left _ _) (And.intro (gapCovers s p) ?_))))
    apply ih
    rw [draws] at enough
    exact le_sub_iff_add_le'.mpr enough

theorem more (t : List Stage) (p q cash : Real) (le : p <= q)
    (h : possible t p cash) : possible t q cash := by
  induction t generalizing p q cash with
  | nil => exact h
  | cons s t ih =>
    rw [possible] at h
    cases h; rename_i a h
    cases h; rename_i x h
    have inc : half s p a <= half s q a := by
      unfold half
      linarith only [mul_le_mul_of_nonneg_left le s.positive.le]
    refine Exists.intro a (Exists.intro x (And.intro h.1
      (And.intro h.2.1 (And.intro (h.2.2.1.trans (add_le_add_left inc _)) ?_))))
    exact ih _ _ _ (by linarith only [le,inc]) h.2.2.2

-- Let D be the current excess principal over the greedy path. A unit of
-- excess principal saves at most the sum of all remaining yield rates.
theorem bound (t : List Stage) (p q cash : Real) (le : p <= q)
    (small : rates t <= 2) (h : possible t q cash) :
    draws t p <= cash + rates t * (q-p) := by
  induction t generalizing p q cash with
  | nil => simpa [rates, draws] using (show 0 <= cash from h)
  | cons s t ih =>
    rw [possible] at h
    cases h; rename_i a h
    cases h; rename_i x h
    rw [rates] at small
    have hq : half s q a <= half s q s.need := by
      unfold half
      linarith only [h.1]
    have cont := more t _ (q + pay s q x) _ (by
      unfold pay
      linarith only [hq]) h.2.2.2
    have cover : gap s p <= x + s.rate*(q-p) := by
      apply max_le
      . exact add_nonneg h.2.1 (mul_nonneg s.positive.le (sub_nonneg.mpr le))
      . have hs := h.2.2.1
        unfold half at hs hq
        unfold half
        linarith only [hs,hq]
    have eq : pay s q x - pay s p (gap s p) =
        (x + s.rate*(q-p) - gap s p)/2 := by
      unfold pay half
      ring
    have inc : p + pay s p (gap s p) <= q + pay s q x := by
      linarith only [eq,cover,le]
    have st : rates t <= 2 := by linarith only [small,s.positive]
    have b := ih _ _ _ inc st cont
    rw [draws,rates]
    linarith only [b,congrArg (fun r => rates t * r) eq,
      mul_nonneg (sub_nonneg.mpr st) (sub_nonneg.mpr cover)]

-- If the sum is at most one, it never costs less to lock up more than
-- the required principal. This includes every admitted shock history.
theorem minimum (t : List Stage) (p cap : Real) (small : rates t <= 1) :
    (exists q cash : Real, p <= q /\ q + cash <= cap /\ possible t q cash) <->
    p + draws t p <= cap := by
  constructor
  . intro h
    cases h; rename_i q h
    cases h; rename_i cash h
    have b := bound t p q cash h.1 (by linarith) h.2.2
    linarith only [b,h.2.1,mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr h.1)]
  . intro h
    exact Exists.intro p (Exists.intro _ (And.intro le_rfl
      (And.intro h (realize t p _ le_rfl))))


theorem drawsNonneg (t : List Stage) (p : Real) : 0 <= draws t p := by
  induction t generalizing p with
  | nil => exact le_rfl
  | cons s t ih => exact add_nonneg (le_max_left _ _) (ih _)

-- The same opening accounts suffice on every admitted path. The witness
-- in realize spends the required amount and computes its draw from the
-- current shortfall. It uses no information about the remaining path.
theorem allPaths {I : Type} [Nonempty I] (paths : I -> List Stage)
    (p cap : Real) (small : forall i, rates (paths i) <= 1) :
    (exists q cash : Real, p <= q /\ q + cash <= cap /\ 0 <= cash /\
      forall i, possible (paths i) q cash) <->
      forall i, p + draws (paths i) p <= cap := by
  constructor
  . intro sol i
    cases sol; rename_i q h
    cases h; rename_i c h
    exact (minimum _ _ _ (small i)).mp (Exists.intro q (Exists.intro c
      (And.intro h.1 (And.intro h.2.1 (h.2.2.2 i)))))
  . intro bs
    refine Exists.intro p (Exists.intro (cap-p) (And.intro le_rfl
      (And.intro (by linarith) (And.intro ?_ ?_))))
    . have i : I := Classical.arbitrary I
      linarith only [bs i,drawsNonneg (paths i) p]
    intro i
    exact realize _ _ _ (by linarith only [bs i])

def stage (income need : Real) (h : 0 <= need) : Stage :=
  { income := income, rate := 1/10, need := need, floor := 2
    positive := by norm_num, cost := h, minimum := by norm_num }

def adverse (b : Nat) : List Stage :=
  [stage 4 2 (by norm_num), stage 7 4 (by norm_num), stage 9 2 (by norm_num),
    stage 10 (2+b) (add_nonneg (by norm_num) (Nat.cast_nonneg _))]

-- This is one path. The other fifteen histories are replayed separately.
theorem adverseCost :
    rates (adverse 10) = 2/5 /\
    20 + draws (adverse 7) 20 = 20067/1000 /\
    20 + draws (adverse 10) 20 = 23067/1000 /\
    20 + draws (adverse 11) 20 = 24067/1000 /\
    draws (adverse 10) 0 = 803/100 := by
  norm_num [rates,adverse,stage,draws,gap,pay,half,max_def]

-- Even a single high-yield date can overturn the preference for cash.
def highRate : Stage :=
  { income := 0, rate := 2, need := 0, floor := 1
    positive := by norm_num, cost := le_rfl, minimum := by norm_num }

theorem highReturn :
    draws [highRate] 0 = 2 /\ 1 + draws [highRate] 1 = 1 := by
  norm_num [draws,highRate,gap,half,max_def]

end Liquid
