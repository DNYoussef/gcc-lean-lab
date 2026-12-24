import Capacity
import Ownership

set_option autoImplicit false
noncomputable section
namespace Motivation
open Statute Capacity

-- Capacity replaces receipts by equivalent shares of one year's output.
-- At high effort the owner earns five times the output growth rate, at
-- low effort three. Effort costs utility only. There is no cash subsidy.
def growth (i : Nat) := factor i - 1

theorem rates (i : Nat) :
    0 < growth i /\ growth i <= 3/10 /\ levy i <= growth i/6 /\
    gross i = 1 + 5*growth i := by
  by_cases h : 6 <= i
  . have s := upperStage i h
    norm_num [growth, s.1, s.2.1, s.2.2.1]
  . interval_cases i <;> norm_num [growth, gross, factor, levy, rate, turn]

-- The project incl. the first ordinary assessment has a fixed physical
-- size a. This lemma matches both realized cash flows to Capacity.next.
theorem receipts (a : Real) (i : Nat) :
    extra (3*a/4) i = 3*growth i*title a i /\
    extra (3*a/8) i = 3/2*growth i*title a i := by
  rw [extra, extra, (rates i).2.2.2]
  unfold title growth
  constructor <;> ring

theorem capital (g X w : Real) (hx : 0 <= X) (hg : 0 < g) (small : g <= 3/10)
    (tax : w <= g/6) :
    (1+5*g)*X = (1+g)*X + 3*g*X + g*X /\
    (1+3*g)*X = (1+g)*X + 3/2*g*X + g*X/2 /\
    w*((1+5*g)*X) <= 3*g*X /\ w*((1+3*g)*X) <= 3/2*g*X := by
  refine And.intro (by ring) (And.intro (by ring) ?_)
  have sq := mul_le_mul_of_nonneg_left small hg.le
  rw [<- mul_assoc w, <- mul_assoc w (1+3*g)]
  constructor
  . apply mul_le_mul_of_nonneg_right _ hx
    linarith only [hg, sq, mul_le_mul_of_nonneg_right tax (show 0 <= 1+5*g by linarith)]
  . apply mul_le_mul_of_nonneg_right _ hx
    linarith only [hg, sq, mul_le_mul_of_nonneg_right tax (show 0 <= 1+3*g by linarith)]

-- A is the award fraction. H is growth times the opening stock. Costs
-- and rewards are valued on the same date. Common payoffs cancel.
def high (A H : Real) := A * (4*H) - H/4
def low (A H : Real) := A * (2*H)

theorem incentiveTest (A H : Real) (h : 0 < H) :
    low A H < high A H <-> 1/8 < A := by
  have e : high A H - low A H = (A-1/8)*(2*H) := by unfold high low; ring
  rw [<- sub_pos, e, mul_pos_iff_of_pos_right (by linarith : 0 < 2*H), sub_pos]

theorem control (H : Real) (h : 0 < H) :
    high 0 H < low 0 H /\ low (1/4) H < high (1/4) H /\
    low 1 H < high 1 H /\ high 1 H - high (1/4) H = 3*H := by
  unfold low high
  repeat' apply And.intro
  all_goals linarith

-- The next date's liability is an opportunity to regain control. The
-- wrong estimate can more than pay for a one-period loss of output.
theorem surprise (K J estimate b : Real) (price : b = 11+K/800+estimate/2)
    (hb : 0 <= b) :
    offer 28 32 1 34 16 b (327/100) (K/400+J) - (32-327/100) =
    28*(J-estimate-73/100)/(44+4*b) := by
  unfold offer
  dsimp
  rw [show (28:Real)+16+4*b = 44+4*b by ring]
  have d : 0 < 44+4*b := by linarith
  field_simp
  linarith

-- If the award displaces private purchases, a side account may grow
-- even when re-investment IN the capacity franchise is capped. Here
-- s is side wealth divided by project stock and R the gross factor after tax.
theorem leak (s : Nat -> Real) (R g d h : Real) (hr : 0 < R)
    (hg : 0 < g) (hd : 0 < d) (hh : 0 < h) (zero : s 0 = 0)
    (update : forall t, s (t+1) = (R*s t + d*g)/(1+g)) :
    (exists t, h <= s t) <-> h*(1+g-R) < d*g := by
  have p : 0 < 1+g := by linarith
  have e : forall t, s (t+1)/h = R/(1+g)*(s t/h) + d*g/((1+g)*h) := by
    intro t
    rw [update]
    field_simp
  have k := Ownership.catchIff (fun t => s t/h) (R/(1+g)) (d*g/((1+g)*h))
    (by simp [zero]) (by simp [zero]) (by positivity) (by positivity) e
  simp only [one_le_div hh] at k
  rw [k]
  have pos := mul_pos p hh
  rw [<- mul_div_mul_right R (1+g) (ne_of_gt hh), <- add_div, one_lt_div pos]
  constructor <;> intro l <;> linarith

theorem overtake (s : Nat -> Real) (R g d : Real) (hg : 0 < g)
    (hd : 0 < d) (hr : 1+g <= R) (zero : s 0 = 0)
    (update : forall t, s (t+1) = (R*s t + d*g)/(1+g)) :
    forall h : Real, 0 < h -> exists t, h <= s t := by
  intro h hh
  apply (leak s R g d h (by linarith) hg hd hh zero update).mpr
  exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hh.le (by linarith))
    (mul_pos hd hg)

end Motivation
