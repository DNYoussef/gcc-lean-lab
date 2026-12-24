import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace Ownership

-- R is after invoice taxes. The wealth levy falls once on closing stock.
def retained (R w : Real) : Real := (1-w)*R

theorem outputCap (R G w : Real) (pos : 0 < R) :
    retained R w <= G <-> 1-G/R <= w := by
  unfold retained
  field_simp
  constructor <;> intro <;> linarith

theorem levelRate (R G w : Real) (pos : 0 < R) :
    retained R w = G <-> w = 1-G/R := by
  unfold retained
  field_simp
  constructor <;> intro <;> linarith

-- e is outside money per unit of opening private wealth.
theorem parityThreshold (R B w e : Real) (pos : 0 < R) :
    retained R w < B+w*R+e <-> (R-B-e)/(2*R) < w := by
  unfold retained
  field_simp
  constructor <;> intro <;> linarith

theorem conservation (R B w X P E : Real) :
    retained R w * X + (B*P + w*R*X + E) = R*X + B*P + E := by
  unfold retained
  ring

theorem uniformRatio (s x y : Real) (hs : 0 < s) :
    s*x/(s*y) = x/y := by
  exact mul_div_mul_left x y hs.ne'

-- The same arbitrary pre-levy returns and starting wealth on both paths.
theorem lagIdentity (R w lag now : Nat -> Real) (start : lag 0 = now 0)
    (hLag : forall n, lag (n+1) = retained (R n) (w n) * lag n)
    (hNow : forall n, now (n+1) = retained (R n) (w (n+1)) * now n)
    (n : Nat) : lag n * (1-w n) = now n * (1-w 0) := by
  induction n with
  | zero => rw [start]
  | succ n ih =>
    rw [hLag, hNow]
    unfold retained
    calc
      _ = (R n * (1-w (n+1))) * (lag n * (1-w n)) := by ring
      _ = _ := by rw [ih]; ring

-- A is the retained multiplier. h includes transfers and outside funds.
theorem normalize (A B h X P : Real) (ha : 0 < A) (hx : 0 < X) :
    (B*P+h*X)/(A*X) = (B/A)*(P/X)+h/A := by
  field_simp

theorem normalizedThreshold (A B h : Real) (ha : 0 < A) :
    1 < B/A + h/A <-> A < B+h := by
  rw [<- add_div, one_lt_div ha]

-- A uniform lower bound on the increment at both endpoints of [0,1]
-- suffices even with time-varying relative returns and transfers.
theorem robustBound (p q c : Nat -> Real) (d : Real)
    (init : 0 <= p 0) (hd : 0 < d)
    (slope : forall t, 0 <= q t)
    (low : forall t, d <= c t)
    (high : forall t, 1+d <= q t + c t)
    (step : forall t, p (t+1) = q t * p t + c t)
    (n : Nat) : min 1 (p 0 + (n:Real)*d) <= p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let z := min 1 (p 0 + (n:Real)*d)
    have hz : 0 <= z := le_min zero_le_one (add_nonneg init
      (mul_nonneg (Nat.cast_nonneg _) hd.le))
    have hz' : 0 <= 1-z := sub_nonneg.mpr (min_le_left _ _)
    have gain : z + d <= p (n+1) := by
      rw [step]
      change z <= p n at ih
      linarith only [mul_le_mul_of_nonneg_left ih (slope n),
        mul_le_mul_of_nonneg_right (low n) hz',
        mul_le_mul_of_nonneg_right (high n) hz]
    simp only [Nat.cast_succ]
    apply le_trans _ gain
    unfold z
    rcases le_total 1 (p 0 + (n:Real)*d) with h | h
    . rw [min_eq_left h]
      exact le_trans (min_le_left _ _) (by linarith)
    . rw [min_eq_right h]
      exact le_trans (min_le_right _ _) (by linarith)

theorem noCatch (p q c : Nat -> Real) (init : p 0 < 1)
    (slope : forall t, 0 < q t)
    (margin : forall t, q t + c t <= 1)
    (step : forall t, p (t+1) = q t * p t + c t)
    (n : Nat) : p n < 1 := by
  induction n with
  | zero => exact init
  | succ n ih =>
    rw [step]
    linarith only [margin n, mul_lt_mul_of_pos_left ih (slope n)]

theorem catchIff (p : Nat -> Real) (q c : Real)
    (init : 0 <= p 0) (behind : p 0 < 1)
    (hq : 0 < q) (hc : 0 < c)
    (step : forall t, p (t+1) = q * p t + c) :
    (exists n, 1 <= p n) <-> 1 < q + c := by
  constructor
  . intro seen
    by_contra reject
    have h := le_of_not_gt reject
    have never := noCatch p (fun _ => q) (fun _ => c) behind
      (fun _ => hq) (fun _ => h) step
    exact Exists.elim seen (fun n hn => (never n).not_ge hn)
  . intro h
    let d := min c (q+c-1)
    have hd : 0 < d := lt_min hc (by linarith)
    cases exists_nat_gt (1/d) with
    | intro n hn =>
      have reached : 1 < (n:Real)*d := by
        field_simp at hn
        linarith
      have bound := robustBound p (fun _ => q) (fun _ => c) d init hd
        (fun _ => hq.le) (fun _ => min_le_left _ _)
        (fun _ => by linarith only [show d <= q+c-1 from min_le_right _ _]) step n
      exact Exists.intro n (le_trans (le_min le_rfl (by linarith)) bound)

theorem fixedPointGap (p : Nat -> Real) (q c target : Real)
    (fixed : q*target+c = target)
    (step : forall t, p (t+1) = q * p t + c)
    (n : Nat) : p n - target = q^n * (p 0-target) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step,pow_succ,mul_assoc,mul_left_comm,<- ih]
    linarith

-- At or above parity an unfavourable recurring margin eventually
-- defeats every finite starting advantage, even a large one-off transfer.
theorem permanentIff (p : Nat -> Real) (q c : Real)
    (ahead : 1 <= p 0) (hq : 0 <= q) (hc : 0 <= c)
    (step : forall t, p (t+1) = q * p t + c) :
    (forall n, 1 <= p n) <-> 1 <= q + c := by
  constructor
  . intro stays
    by_contra bad
    have gap : 0 < 1-(q+c) := by linarith
    have down (n : Nat) : (n:Real)*(1-(q+c)) <= p 0 - p n := by
      induction n with
      | zero => simp
      | succ n ih =>
        have shrink := mul_nonneg (show 0 <= 1-q by linarith) (sub_nonneg.mpr (stays n))
        rw [Nat.cast_succ,step]
        linarith
    cases exists_nat_gt (p 0/(1-(q+c))) with
    | intro n hn =>
      field_simp at hn
      linarith only [down n, stays n, hn]
  . intro margin n
    induction n with
    | zero => exact ahead
    | succ n ih =>
      rw [step]
      linarith only [margin, mul_le_mul_of_nonneg_left ih hq]

-- A final transfer of fraction u of the private post-levy stock
-- increases the receiving balance by precisely what the payer loses.
theorem finalTransfer (X P u : Real) (pos : 0 < X) :
    (1-u)*X <= P+u*X <-> (X-P)/(2*X) <= u := by
  field_simp
  constructor <;> intro <;> linarith

-- Restoring the opening wealth/output ratio after overshooting it by
-- a factor z requires a larger next assessment than a steady-state cap.
theorem repair (R G w z : Real) (hr : 0 < R) (hz : 0 < z) :
    z*retained R w = G <-> w = 1-G/(z*R) := by
  unfold retained
  field_simp
  constructor <;> intro <;> linarith

end Ownership
