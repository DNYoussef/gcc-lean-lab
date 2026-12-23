import Translation

/-! Two-radius geometry from interval-valued population losses.
The Dirac mode and decision problem are those of Observer.Horizon. -/
set_option autoImplicit false
noncomputable section
namespace Observer.HorizonError
open Horizon Pulse

variable {m n r s a k : Real}

private theorem factor (hm : 0 < m) (hr : 2*m < r) : 0 < rate m r := by
  have h : 0 < r := by linarith
  simp only [rate, Radiation.metric]
  field_simp
  linarith

/-- The population quantity bounded below is the optimal decision loss. -/
theorem loss_iff (hm : 0 < m) (hr : 2*m < r) (hk : 0 < k) (e : Real) :
    let M := mode (k * Real.sqrt (rate m r))
      (mul_pos hk (Real.sqrt_pos.mpr (factor hm hr))).le
    Translation.Simulates (Translation.bit M) (Translation.full M) e <->
      record m r k <= e := by
  exact exact_error _ _ e

private theorem above (ha : 0 < a) (ha' : a < 1/3) : 0 < recover a := by
  apply Real.log_pos
  field_simp
  linarith

private theorem back (ha : 0 < a) (ha' : a < 1/3) : errorAt (recover a) = a := by
  have h : 0 < 1/a-2 := by field_simp; linarith
  rw [errorAt, recover, Real.exp_log h]
  field_simp
  ring

private theorem order (x y : Real) : errorAt x <= errorAt y <-> y <= x := by
  unfold errorAt
  rw [one_div_le_one_div (by positivity) (by positivity), add_le_add_iff_left,
    Real.exp_le_exp]

private theorem corner {x y u v : Real} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) :
    x / Real.sqrt u <= y / Real.sqrt v <-> x^2/y^2 <= u/v := by
  rw [<- div_pow, show u/v = (Real.sqrt u / Real.sqrt v)^2 by
    rw [div_pow, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le],
    sq_le_sq, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  field_simp

/-- A certified interval for a loss, strictly within its physical range. -/
structure Band where
  lo : Real
  hi : Real
  pos : 0 < lo
  valid : lo <= hi
  cap : hi < 1/3

variable (I J : Band)

private theorem upper : I.lo < 1/3 := I.valid.trans_lt I.cap

private theorem lower : 0 < I.hi := I.pos.trans_le I.valid

private theorem within (hr : 0 < rate m r) :
    (I.lo <= record m r k /\ record m r k <= I.hi) <->
    (recover I.hi / Real.sqrt (rate m r) <= k /\
      k <= recover I.lo / Real.sqrt (rate m r)) := by
  have h := Real.sqrt_pos.mpr hr
  rw [record, <- back I.pos (upper I), <- back (lower I) I.cap, order, order,
    invert, invert, and_comm]
  field_simp

def Fits (m r s : Real) := Exists fun k : Real => 0 < k /\
  (I.lo <= record m r k /\ record m r k <= I.hi) /\
  (J.lo <= record m s k /\ record m s k <= J.hi)

/-- Exact feasible set, including attainability by one common scale. -/
theorem fits_iff (hm : 0 < m) (hr : 2*m < r) (hs : r < s) :
    Fits I J m r s <->
      (recover I.hi)^2 / (recover J.lo)^2 <= ratio m r s /\
      ratio m r s <= (recover I.lo)^2 / (recover J.hi)^2 := by
  have u := factor hm hr
  have v := factor hm (hr.trans hs)
  have i := above (lower I) I.cap
  have j := above J.pos (upper J)
  have t := above I.pos (upper I)
  have w := above (lower J) J.cap
  unfold Fits ratio
  simp only [within I u, within J v]
  rw [<- corner i j u v]
  have other : rate m r / rate m s <= (recover I.lo)^2 / (recover J.hi)^2 <->
      recover J.hi / Real.sqrt (rate m s) <= recover I.lo / Real.sqrt (rate m r) := by
    rw [corner w t v u]
    field_simp
  rw [other]
  constructor
  . intro ex
    cases ex
    rename_i k h
    exact And.intro (h.2.1.1.trans h.2.2.2) (h.2.2.1.trans h.2.1.2)
  intro h
  have mono (B : Band) : recover B.hi <= recover B.lo := by
    rw [<- order, back B.pos (upper B), back (lower B) B.cap]
    exact B.valid
  refine Exists.intro (max (recover I.hi / Real.sqrt (rate m r))
    (recover J.hi / Real.sqrt (rate m s))) ?_
  exact And.intro (lt_max_of_lt_left (by positivity))
    (And.intro (And.intro (le_max_left _ _)
      (max_le (div_le_div_of_nonneg_right (mono I) (Real.sqrt_nonneg _)) h.2))
      (And.intro (le_max_right _ _)
        (max_le h.1 (div_le_div_of_nonneg_right (mono J) (Real.sqrt_nonneg _)))))

/-- A width bound in mass units. The two fits can use different scales. -/
theorem diameter (hm : 0 < m) (hn : 0 < n) (hr : 2*m < r) (hnr : 2*n < r)
    (hs : r < s) (fm : Fits I J m r s) (fn : Fits I J n r s) :
    2 * |n-m| * (s-r) <=
      ((recover I.lo)^2 / (recover J.hi)^2 -
        (recover I.hi)^2 / (recover J.lo)^2) * (r*s*rate m s*rate n s) := by
  have p := (fits_iff I J hm hr hs).mp fm
  have q := (fits_iff I J hn hnr hs).mp fn
  have u : 0 < r := by linarith
  have pos := mul_pos (mul_pos (mul_pos u (u.trans hs)) (factor hm (hr.trans hs)))
    (factor hn (hnr.trans hs))
  have eq := congrArg abs (ratio_difference u hs hr hnr)
  rw [abs_mul, abs_of_pos pos, abs_mul, abs_of_pos (sub_pos.mpr hs), abs_mul,
    abs_of_pos (by norm_num : (0 : Real) < 2)] at eq
  rw [<- eq]
  apply mul_le_mul_of_nonneg_right _ pos.le
  exact abs_le.mpr (And.intro (by linarith [p.1,q.2]) (by linarith [p.2,q.1]))

private theorem saturation {e : Real} (he : 0 < e) (m r : Real) :
    Exists fun z : Real => 0 < z /\
      forall k : Real, 0 < k -> k < z -> |record m r k - 1/3| < e := by
  have h : ContinuousAt (record m r) 0 := by
    unfold record errorAt
    fun_prop (disch := positivity)
  cases Metric.continuousAt_iff.mp h e he
  rename_i z hz
  refine Exists.intro z (And.intro hz.1 ?_)
  intro k hk hzk
  have w := hz.2 (x := k) (by rw [Real.dist_eq, sub_zero, abs_of_pos hk]; exact hzk)
  rw [Real.dist_eq, show record m r 0 = 1/3 by norm_num [record,errorAt]] at w
  exact w

/-- Any positive absolute tolerance allows the same reported loss pair
for both masses, even with the same strictly positive scale. -/
theorem low_frequency {e : Real} (he : 0 < e) (m n r s : Real) :
    Exists fun k : Real => 0 < k /\
      (|record m r k - 1/3| < e /\ |record m s k - 1/3| < e) /\
      (|record n r k - 1/3| < e /\ |record n s k - 1/3| < e) := by
  cases saturation he m r
  rename_i a ha
  cases saturation he m s
  rename_i b hb
  cases saturation he n r
  rename_i c hc
  cases saturation he n s
  rename_i d hd
  cases exists_between (lt_min (lt_min ha.1 hb.1) (lt_min hc.1 hd.1))
  rename_i k hk
  have h := lt_min_iff.mp hk.2
  have p := lt_min_iff.mp h.1
  have q := lt_min_iff.mp h.2
  exact Exists.intro k (And.intro hk.1 (And.intro
    (And.intro (ha.2 k hk.1 p.1) (hb.2 k hk.1 p.2))
    (And.intro (hc.2 k hk.1 q.1) (hd.2 k hk.1 q.2))))

/-- With independent scales any admissible mass can match the exact pair. -/
theorem independent_scales (hm : 0 < m) (hr : 2*m < r) (hs : r < s)
    (x y : Real) (hx : 0 < x) (hy : 0 < y) :
    Exists fun k : Real => Exists fun l : Real =>
      0 < k /\ 0 < l /\ record m r k = errorAt x /\ record m s l = errorAt y := by
  cases compensate hm hr hx
  rename_i k h
  cases compensate hm (hr.trans hs) hy
  rename_i l g
  exact Exists.intro k (Exists.intro l (And.intro h.1
    (And.intro g.1 (And.intro h.2 g.2))))

end Observer.HorizonError
