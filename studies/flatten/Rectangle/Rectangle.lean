import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace Rectangle
noncomputable section

structure Four where
  a : Real
  b : Real
  c : Real
  d : Real

structure Positive (m : Four) : Prop where
  a : 0 < m.a
  b : 0 < m.b
  c : 0 < m.c
  d : 0 < m.d

def scale (m : Four) (r s t u : Real) : Four :=
  Four.mk (r*t*m.a) (r*u*m.b) (s*t*m.c) (s*u*m.d)

def ratio (m : Four) : Real := (m.a*m.d)/(m.b*m.c)

def near (x k e : Real) : Prop := |x-k| <= e*k

structure Fits (m : Four) (k e : Real) : Prop where
  a : near m.a k e
  b : near m.b k e
  c : near m.c k e
  d : near m.d k e

theorem products (m : Four) (r s t u : Real) :
    (scale m r s t u).a*(scale m r s t u).d = (r*s*t*u)*(m.a*m.d) /\
    (scale m r s t u).b*(scale m r s t u).c = (r*s*t*u)*(m.b*m.c) := by
  simp only [scale]
  constructor <;> ring

theorem invariant (m : Four) {r s t u : Real}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) :
    ratio (scale m r s t u) = ratio m := by
  unfold ratio
  rw [(products m r s t u).1, (products m r s t u).2]
  exact mul_div_mul_left _ _ (ne_of_gt (by positivity : 0 < r*s*t*u))

private theorem band {x k e : Real} (h : near x k e) :
    k*(1-e) <= x /\ x <= k*(1+e) := by
  obtain bounds := abs_le.mp h
  constructor <;> linarith only [bounds.1, bounds.2]

private theorem oneBound {a b c d k e : Real} (hk : 0 < k) (he : 0 <= e) (hlt : e < 1)
    (ha : near a k e) (hb : near b k e) (hc : near c k e) (hd : near d k e) :
    a*d*(1-e)^2 <= b*c*(1+e)^2 := by
  have low : 0 <= k*(1-e) := mul_nonneg hk.le (by linarith)
  have high : 0 <= k*(1+e) := mul_nonneg hk.le (by linarith)
  have ad := mul_le_mul (band ha).2 (band hd).2 (low.trans (band hd).1) high
  have bc := mul_le_mul (band hb).1 (band hc).1 low (low.trans (band hb).1)
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hk)).mp
  calc
    k^2*(a*d*(1-e)^2) = (a*d)*((k*(1-e))*(k*(1-e))) := by ring
    _ <= ((k*(1+e))*(k*(1+e)))*(b*c) :=
      mul_le_mul ad bc (mul_nonneg low low) (mul_nonneg high high)
    _ = k^2*(b*c*(1+e)^2) := by ring

theorem product_bounds (m : Four) {r s t u k e : Real}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (hk : 0 < k) (he : 0 <= e) (hlt : e < 1) (h : Fits (scale m r s t u) k e) :
    m.a*m.d*(1-e)^2 <= m.b*m.c*(1+e)^2 /\
    m.b*m.c*(1-e)^2 <= m.a*m.d*(1+e)^2 := by
  have x := oneBound hk he hlt h.a h.b h.c h.d
  have y := oneBound hk he hlt h.b h.a h.d h.c
  rw [(products m r s t u).1, (products m r s t u).2] at x y
  simp only [mul_assoc] at x y
  have pos : 0 < r*s*t*u := by positivity
  constructor
  next =>
    apply (mul_le_mul_iff_of_pos_left pos).mp
    simpa only [mul_assoc] using x
  next =>
    apply (mul_le_mul_iff_of_pos_left pos).mp
    simpa only [mul_assoc] using y

theorem zero_impossible (m : Four) {r s t u k : Real}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hk : 0 < k)
    (unequal : Ne (m.a*m.d) (m.b*m.c)) : Not (Fits (scale m r s t u) k 0) := by
  intro h
  have both := product_bounds m hr hs ht hu hk (by norm_num) (by norm_num) h
  norm_num at both
  exact unequal (le_antisymm both.1 both.2)

def root (m : Four) : Real := Real.sqrt (ratio m)
def leastError (m : Four) : Real := |root m-1|/(root m+1)

private theorem root_pos (m : Four) (h : Positive m) : 0 < root m :=
  Real.sqrt_pos.mpr (div_pos (mul_pos h.a h.d) (mul_pos h.b h.c))

private theorem root_eq (m : Four) (h : Positive m) : (root m)^2*(m.b*m.c) = m.a*m.d :=
  (eq_div_iff (ne_of_gt (mul_pos h.b h.c))).mp
    (Real.sq_sqrt (div_nonneg (mul_pos h.a h.d).le (mul_pos h.b h.c).le))

private theorem orderSquare {a b : Real} (hb : 0 <= b) (h : a^2 <= b^2) : a <= b := by
  by_contra! hbad
  have gap := mul_pos (sub_pos.mpr hbad) (show 0 < a+b by linarith)
  nlinarith only [h,gap]

theorem lower_bound (m : Four) (hm : Positive m) {r s t u k e : Real}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (hk : 0 < k) (he : 0 <= e) (hlt : e < 1) (h : Fits (scale m r s t u) k e) :
    leastError m <= e := by
  have pos := root_pos m hm
  have bp := mul_pos hm.b hm.c
  have pair := product_bounds m hr hs ht hu hk he hlt h
  have x : root m*(1-e) <= 1+e := by
    apply orderSquare (by linarith)
    apply (mul_le_mul_iff_of_pos_left bp).mp
    calc
      (m.b*m.c)*(root m*(1-e))^2 = ((root m)^2*(m.b*m.c))*(1-e)^2 := by ring
      _ = m.a*m.d*(1-e)^2 := by rw [root_eq m hm]
      _ <= _ := pair.1
  have y : 1-e <= root m*(1+e) := by
    apply orderSquare (mul_nonneg pos.le (by linarith))
    apply (mul_le_mul_iff_of_pos_left bp).mp
    calc
      (m.b*m.c)*(1-e)^2 <= m.a*m.d*(1+e)^2 := pair.2
      _ = (m.b*m.c)*(root m*(1+e))^2 := by rw [<- root_eq m hm]; ring
  unfold leastError
  have den : 0 < root m+1 := by linarith
  apply (mul_le_mul_iff_of_pos_right den).mp
  rw [show |root m-1|/(root m+1)*(root m+1) = |root m-1| by field_simp [den.ne']]
  apply abs_le.mpr
  constructor <;> nlinarith only [x,y]

theorem balanced (m : Four) (hm : Positive m) :
    scale m 1 (m.b*root m/m.d) (root m/m.a) (1/m.b) =
      Four.mk (root m) 1 1 (root m) := by
  have ha := hm.a.ne'
  have hb := hm.b.ne'
  have hd := hm.d.ne'
  have val := root_eq m hm
  unfold scale
  congr 1 <;> field_simp [ha,hb,hd]
  nlinarith only [val]

theorem sharp (m : Four) (hm : Positive m) :
    Exists fun r : Real => Exists fun s : Real => Exists fun t : Real => Exists fun u : Real =>
    Exists fun k : Real => 0 < r /\ 0 < s /\ 0 < t /\ 0 < u /\ 0 < k /\
      0 <= leastError m /\ leastError m < 1 /\ Fits (scale m r s t u) k (leastError m) := by
  let x := root m
  have hx : 0 < x := root_pos m hm
  have den : 0 < x+1 := by linarith
  have cost : leastError m = |x-1|/(x+1) := rfl
  have fee : leastError m*((x+1)/2) = |x-1|/2 := by
    rw [cost]
    field_simp [den.ne']
  have left : near x ((x+1)/2) (leastError m) := by
    unfold near
    rw [fee, show x-(x+1)/2 = (x-1)/2 by ring, abs_div]
    norm_num
  have right : near 1 ((x+1)/2) (leastError m) := by
    unfold near
    rw [fee, show 1-(x+1)/2 = -((x-1)/2) by ring, abs_neg, abs_div]
    norm_num
  refine Exists.intro 1 (Exists.intro (m.b*root m/m.d) (Exists.intro (root m/m.a)
    (Exists.intro (1/m.b) (Exists.intro ((x+1)/2) ?_))))
  refine And.intro (by norm_num) (And.intro (div_pos (mul_pos hm.b hx) hm.d) ?_)
  refine And.intro (div_pos hx hm.a) (And.intro (div_pos (by norm_num) hm.b) ?_)
  refine And.intro (by linarith : 0 < (x+1)/2) ?_
  refine And.intro (by rw [cost]; exact div_nonneg (abs_nonneg _) den.le) ?_
  constructor
  next =>
    rw [cost,div_lt_one den]
    exact abs_lt.mpr (And.intro (by linarith) (by linarith))
  next =>
    rw [balanced m hm]
    exact Fits.mk left right right left

-- M4 field samples: time 1 and 3/2; state 1/2 and 1.
def m4Rate (x y : Real) := 2*x-y^2
def m4 : Four := Four.mk (m4Rate 1 (1/2)) (m4Rate 1 1)
                         (m4Rate (3/2) (1/2)) (m4Rate (3/2) 1)

theorem m4_ratio : ratio m4 = 14/11 := by norm_num [ratio,m4,m4Rate]

theorem m4_no_five_percent {r s t u k : Real}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hk : 0 < k) :
    Not (Fits (scale m4 r s t u) k (1/20)) := by
  intro h
  have obstruction := (product_bounds m4 hr hs ht hu hk (by norm_num) (by norm_num) h).1
  norm_num [m4,m4Rate] at obstruction

end
end Rectangle

#print axioms Rectangle.invariant
#print axioms Rectangle.product_bounds
#print axioms Rectangle.zero_impossible
#print axioms Rectangle.lower_bound
#print axioms Rectangle.balanced
#print axioms Rectangle.sharp

#print axioms Rectangle.m4_ratio
#print axioms Rectangle.m4_no_five_percent
