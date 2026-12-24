import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Data.Real.Sqrt

/- These are scalar prices. A mass budget is a separate hypothesis. -/
noncomputable section
namespace SplitCosts
open Set
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {a b r t : Real}

def weight (r t : Real) := (t/r - r/t)/2
def price (r b : Real) := 2*(1/r - r/b^2)
def speed (r t : Real) := (1/r + r/t^2)/2

theorem weight_deriv (ht : 0 < t) (r : Real) :
    HasDerivAt (weight r) (speed r t) t := by
  have d := hasDerivAt_id' t
  have e := ((d.div_const r).fun_sub ((hasDerivAt_const t r).div d ht.ne')).div_const 2
  simpa [weight, speed, neg_div] using e

theorem weight_bounds (hr : 0 < r) (h : Membership.mem (Icc r b) t) :
    And (0 <= weight r t) (And (1 <= t*speed r t)
      (4*weight r t <= price r b * t)) := by
  have ht := hr.trans_le h.1
  have hb := ht.trans_le h.2
  constructor
  . unfold weight
    apply div_nonneg _ (by norm_num)
    field_simp
    nlinarith only [mul_self_le_mul_self hr.le h.1]
  constructor
  . unfold speed
    field_simp
    nlinarith only [sq_nonneg (t-r)]
  . unfold weight price
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith : -b <= t) h.2) (sq_nonneg r)]

theorem price_nonneg (hr : 0 < r) (hrb : r <= b) : 0 <= price r b := by
  have hb := hr.trans_le hrb
  unfold price
  field_simp
  nlinarith only [mul_self_le_mul_self hr.le hrb]

def cut (a b : Real) := a + 2*a*(b-a)/(5*b)
def ceiling (a b : Real) := 12*(b-a)/(5*a*b)

theorem cut_mem (ha : 0 < a) (hab : a <= b) :
    Membership.mem (Icc a b) (cut a b) := by
  have hb := ha.trans_le hab
  have h := sub_nonneg.mpr hab
  unfold cut
  constructor
  . exact le_add_of_nonneg_right (by positivity)
  . field_simp
    nlinarith only [mul_nonneg h (show 0 <= 5*b-2*a by linarith)]

theorem cut_price (ha : 0 < a) (hab : a < b) :
    price (cut a b) b < ceiling a b := by
  have hb := ha.trans hab
  have h := sub_pos.mpr hab
  have hc := ha.trans_le (cut_mem ha hab.le).1
  have identity :
      (ceiling a b - price (cut a b) b) * (cut a b * b^2) =
      2*(b-a)^2*(b^2+12*b*(b-a)+4*(b-a)^2)/(25*b^2) := by
    unfold ceiling price
    field_simp
    unfold cut
    field_simp
    ring
  have pos : 0 < (ceiling a b - price (cut a b) b) * (cut a b * b^2) := by
    rw [identity]
    positivity
  exact sub_pos.mp (pos_of_mul_pos_left pos (show 0 <= cut a b * b^2 by positivity))

def startPrice (a r : Real) := 6*(r-a)/a^2
def bothPrice (a b r : Real) := max (startPrice a r) (price r b)

theorem start_lt (ha : 0 < a) (hrt : r < t) :
    startPrice a r < startPrice a t :=
  div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos ha)

theorem price_le (hr : 0 < r) (hrt : r <= t) (b : Real) :
    price t b <= price r b :=
  mul_le_mul_of_nonneg_left (sub_le_sub (one_div_le_one_div_of_le hr hrt)
    (div_le_div_of_nonneg_right hrt (sq_nonneg b))) (by norm_num)

theorem optimal (ha : 0 < a)
    (equal : startPrice a r = price r b)
    (ht : Membership.mem (Icc a b) t) : startPrice a r <= bothPrice a b t := by
  rcases le_total r t with u|u
  . apply le_max_of_le_left
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg a)
  . rw [equal]
    exact le_max_of_le_right (price_le (ha.trans_le ht.1) u b)

theorem balanced_cut (ha : 0 < a) (hab : a < b) :
    exists r, Membership.mem (Icc a b) r /\ startPrice a r = price r b /\
      startPrice a r < ceiling a b /\
      forall t, Membership.mem (Icc a b) t -> startPrice a r <= bothPrice a b t := by
  have hb := ha.trans hab
  have hc := cut_mem ha hab.le
  have eq : startPrice a (cut a b) = ceiling a b := by
    unfold startPrice cut ceiling
    field_simp
    ring
  let F := fun t => startPrice a t - price t b
  have lhs : F a <= 0 := by
    have p := price_nonneg ha hab.le
    simpa [F,startPrice] using p
  have rhs : 0 < F (cut a b) := by
    unfold F
    rw [eq]
    exact sub_pos.mpr (cut_price ha hab)
  have h : ContinuousOn F (Icc a (cut a b)) := by
    intro t ht
    have ht' := (ha.trans_le ht.1).ne'
    unfold F startPrice price
    fun_prop (disch := first | exact ht' | positivity)
  have inter := intermediate_value_Icc hc.1 h (show Membership.mem
    (Icc (F a) (F (cut a b))) 0 from And.intro lhs rhs.le)
  let r := inter.choose
  have pair := inter.choose_spec
  have rr := pair.1
  have rr0 : F r = 0 := pair.2
  have str : r < cut a b := lt_of_le_of_ne rr.2 (by
    intro e
    rw [e] at rr0
    exact rhs.ne rr0.symm)
  have hr := And.intro rr.1 (le_trans rr.2 hc.2)
  have matchCost : startPrice a r = price r b := sub_eq_zero.mp rr0
  exact And.intro hr (And.intro matchCost (And.intro ((start_lt ha str).trans_eq eq)
    (fun _ ht => optimal ha matchCost ht))) |> Exists.intro r

def unitCut : Real := (6 + 2 * Real.sqrt 22) / 13
def unitPrice : Real := 6 * (2 * Real.sqrt 22 - 7) / 13
def unitFloor : Real := (7 + 2 * Real.sqrt 22) / 18

theorem unit_prices : Membership.mem (Icc 1 2) unitCut /\
    startPrice 1 unitCut = unitPrice /\ price unitCut 2 = unitPrice := by
  have sq := Real.sq_sqrt (by norm_num : (0:Real) <= 22)
  have pos := Real.sqrt_nonneg 22
  have lo : (4:Real) <= Real.sqrt 22 := by nlinarith
  have hi : Real.sqrt 22 <= 5 := by nlinarith
  have mem : Membership.mem (Icc 1 2) unitCut := by
    unfold unitCut
    constructor <;> linarith
  refine And.intro mem (And.intro ?_ ?_)
  . unfold startPrice unitCut unitPrice
    ring
  . have hu : Not (unitCut = 0) := by linarith only [mem.1]
    unfold price
    field_simp
    unfold unitCut unitPrice
    nlinarith only [sq]

/-- The least upper price available from the two fixed split inequalities. -/
theorem unit_min_price :
    bothPrice 1 2 unitCut = unitPrice /\
    forall t, Membership.mem (Icc 1 2) t -> unitPrice <= bothPrice 1 2 t := by
  have left := unit_prices.2.1
  have right := unit_prices.2.2
  constructor
  . simp [bothPrice, left, right]
  . intro t ht
    rw [<- left]
    exact optimal (by norm_num) (left.trans right.symm) ht

/-- Upper bounds on a signed drop at every permitted split imply a floor
    on the budget. No claim is made that any physical shell pays these prices. -/
theorem conditional_floor {drop budget : Real}
    (pay : forall r, Membership.mem (Icc (1:Real) 2) r ->
      drop <= bothPrice 1 2 r * budget) :
    unitFloor * drop <= budget := by
  have bound := pay unitCut unit_prices.1
  rw [unit_min_price.1] at bound
  have inv : unitFloor * unitPrice = 1 := by
    unfold unitFloor unitPrice
    nlinarith only [Real.sq_sqrt (by norm_num : (0:Real) <= 22)]
  have pos : 0 <= unitFloor := by unfold unitFloor; positivity
  calc
    _ <= unitFloor * (unitPrice * budget) := mul_le_mul_of_nonneg_left bound pos
    _ = budget := by rw [<- mul_assoc,inv,one_mul]

end SplitCosts
#print axioms SplitCosts.weight_deriv
#print axioms SplitCosts.weight_bounds
#print axioms SplitCosts.price_nonneg
#print axioms SplitCosts.cut_mem
#print axioms SplitCosts.cut_price
#print axioms SplitCosts.start_lt
#print axioms SplitCosts.price_le
#print axioms SplitCosts.optimal
#print axioms SplitCosts.balanced_cut
#print axioms SplitCosts.unit_prices
#print axioms SplitCosts.unit_min_price
#print axioms SplitCosts.conditional_floor
