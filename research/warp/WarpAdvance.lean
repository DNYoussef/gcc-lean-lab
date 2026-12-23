import Matching
import warp.Frames
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Warp.Peak
open Set MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {a b t M : Real}

def rate (M t r : Real) := -(M*t^2 / (max t r)^2)
def shape (a M t r : Real) := 1 + intervalIntegral (rate M t) a r volume
def price (a b M t : Real) := M^2*((t^3-a^3)/3 + t^3 - t^4/b)

private theorem inner (ht : 0 < t) {r : Real} (hr : r <= t) :
    rate M t r = -M := by
  unfold rate
  rw [max_eq_left hr]
  field_simp

private theorem regular (ht : 0 < t) : Continuous (rate M t) :=
  (continuous_const.div ((continuous_const.max continuous_id).pow 2)
    (fun r => pow_ne_zero _ (ht.trans_le (le_max_left t r)).ne')).neg

theorem capped (ht : 0 < t) (hp : 0 < M) (r : Real) : |rate M t r| <= M := by
  have hm := ht.trans_le (le_max_left t r)
  unfold rate
  rw [abs_neg, abs_of_nonneg (by positivity)]
  field_simp
  exact sq_le_sq' (by linarith) (le_max_left _ _)

private theorem tail (ht : 0 < t) (htb : t <= b) (u : Real -> Real)
    (hu : Continuous u) (C : Real)
    (h : forall r, t <= r -> u r = -(C / r^2)) :
    intervalIntegral u t b volume = C/b - C/t := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => C/r) ?_ (hu.intervalIntegrable _ _)
  intro r hr
  rw [uIcc_of_le htb] at hr
  have rp := ht.trans_le hr.1
  refine ((hasDerivAt_const r C).div (hasDerivAt_id' r) rp.ne').congr_deriv ?_
  simp [h r hr.1, neg_div]

theorem admissible (ha : 0 < a) (hat : a <= t) (htb : t <= b)
    (hn : M*(2*t-a-t^2/b) = 1) : Wall a b (shape a M t) (rate M t) := by
  have ht := ha.trans_le hat
  have hb := ht.trans_le htb
  have c := regular (M := M) ht
  refine And.intro (by simp [shape]) (And.intro ?_ (And.intro c.continuousOn ?_))
  . unfold shape
    rw [<- intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable a t) (c.intervalIntegrable t b)]
    have i : intervalIntegral (rate M t) a t volume =
        intervalIntegral (fun _ => -M) a t volume := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hat] at hr
      exact inner ht hr.2
    rw [i, intervalIntegral.integral_const, smul_eq_mul,
        tail ht htb _ c (M*t^2) (fun r hr => by simp only [rate, max_eq_right hr])]
    rw [<- hn]
    field_simp
    ring
  . intro r _
    exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable a r)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt).const_add 1

theorem cost (ha : 0 < a) (hat : a <= t) (htb : t <= b) :
    action a b (rate M t) = price a b M t := by
  have ht := ha.trans_le hat
  have hb := ht.trans_le htb
  let u := fun r => r^2 * (rate M t r)^2
  have c : Continuous u := (continuous_id.pow 2).mul ((regular ht).pow 2)
  change intervalIntegral u a b volume = _
  rw [<- intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable a t) (c.intervalIntegrable t b)]
  have i : intervalIntegral u a t volume =
      intervalIntegral (fun r => r^2 * M^2) a t volume := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hat] at hr
    change u r = r^2 * M^2
    simp only [u, inner ht hr.2, neg_sq]
  have j (r : Real) (hr : t <= r) : u r = -(-(M^2*t^4)/r^2) := by
    have hrp := ht.trans_le hr
    simp only [u, rate, max_eq_right hr]
    field_simp
  rw [i, intervalIntegral.integral_mul_const, integral_pow,
    tail ht htb u c _ j]
  unfold price
  norm_num
  field_simp
  ring

variable {f d : Real -> Real}

private theorem drop_eq (hab : a <= b) (w : Wall a b f d) :
    intervalIntegral d a b volume = -1 := by
  have i : IntervalIntegrable d volume a b := w.2.2.1.intervalIntegrable_of_Icc hab
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f)
    (fun r hr => w.2.2.2 r (by rwa [uIcc_of_le hab] at hr)) i
  simpa [w.1, w.2.1] using h

/-- The endpoint drop rules out lower peak budgets even for nonmonotone walls. -/
theorem necessary (hab : a <= b) (w : Wall a b f d)
    (cap : forall r, Membership.mem (Icc a b) r -> -M <= d r) :
    1 <= M*(b-a) := by
  have h := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (show IntervalIntegrable d volume a b from w.2.2.1.intervalIntegrable_of_Icc hab) cap
  rw [drop_eq hab w, intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

/-- Every peak between the straight ramp and the free optimizer is covered. -/
theorem switch_exists (ha : 0 < a) (hab : a < b)
    (lo : 1 <= M*(b-a)) (hi : M*(a-a^2/b) <= 1) :
    Exists fun t => And (Membership.mem (Icc a b) t) (M*(2*t-a-t^2/b) = 1) := by
  have hb := ha.trans hab
  let g := fun x => M*(2*x-a-x^2/b)
  have c : Continuous g := by unfold g; fun_prop
  have ga : g a = M*(a-a^2/b) := by unfold g; ring
  have gb : g b = M*(b-a) := by unfold g; field_simp; ring
  exact intermediate_value_Icc hab.le c.continuousOn
    (show Membership.mem (Icc (g a) (g b)) 1 by rw [ga, gb]; exact And.intro hi lo)


/-- Even a one-sided cap forces the full squared-distance penalty. -/
theorem projection (ha : 0 < a) (hat : a <= t) (htb : t <= b)
    (hp : 0 < M) (hn : M*(2*t-a-t^2/b) = 1)
    (w : Wall a b f d)
    (cap : forall r, Membership.mem (Icc a b) r -> -M <= d r) :
    price a b M t + action a b (fun r => d r - rate M t r) <= action a b d := by
  have ht := ha.trans_le hat
  have hab := hat.trans htb
  have opt := admissible ha hat htb hn
  let u := rate M t
  let v := fun r => d r - u r
  let e := fun (g : Real -> Real) r => r^2 * (g r)^2
  have cu : ContinuousOn u (Icc a b) := opt.2.2.1
  have cd := w.2.2.1
  have cv : ContinuousOn v (Icc a b) := cd.sub cu
  have ei (g : Real -> Real) (cg : ContinuousOn g (Icc a b)) :
      IntervalIntegrable (e g) volume a b :=
    ((continuousOn_id.pow 2).mul (cg.pow 2)).intervalIntegrable_of_Icc hab
  have dv : intervalIntegral v a b volume = 0 := by
    unfold v u
    rw [intervalIntegral.integral_sub (cd.intervalIntegrable_of_Icc hab)
      (cu.intervalIntegrable_of_Icc hab), drop_eq hab w, drop_eq hab opt, sub_self]
  let z := fun r => 2*M*t^2 * v r
  have zi : IntervalIntegrable z volume a b :=
    (continuousOn_const.mul cv).intervalIntegrable_of_Icc hab
  have dz : intervalIntegral z a b volume = 0 := by
    unfold z
    rw [intervalIntegral.integral_const_mul, dv, mul_zero]
  have pt (r : Real) (hr : Membership.mem (Icc a b) r) :
      e u r + e v r <= e d r + z r := by
    have rp := ha.trans_le hr.1
    have aux : 0 <= (r^2 * u r + M*t^2) * (d r - u r) := by
      rcases le_total r t with h|h
      . unfold u
        rw [inner ht h]
        have hsq := sq_le_sq' (show -t <= r by linarith) h
        exact mul_nonneg (by linarith only [mul_le_mul_of_nonneg_left hsq hp.le])
          (sub_nonneg.mpr (cap r hr))
      . have hu : r^2 * u r + M*t^2 = 0 := by
          unfold u rate
          rw [max_eq_right h]
          field_simp
          ring
        rw [hu, zero_mul]
    unfold e z v
    linarith only [aux]
  have h := intervalIntegral.integral_mono_on hab ((ei u cu).add (ei v cv))
    ((ei d cd).add zi) pt
  rw [intervalIntegral.integral_add (ei u cu) (ei v cv),
      intervalIntegral.integral_add (ei d cd) zi, dz, add_zero] at h
  rw [<- cost ha hat htb]
  exact h


/-- Tightening the free optimizer's cap incurs a strictly positive cost. -/
theorem strict (ha : 0 < a) (hab : a < b) (hat : a < t) (htb : t <= b)
    (hp : 0 < M) (hn : M*(2*t-a-t^2/b) = 1) :
    capacity a b < price a b M t := by
  have opt := admissible ha hat.le htb hn
  rw [<- cost ha hat.le htb]
  refine lt_of_le_of_ne ((sharp ha hab).2.2 _ _ opt) ?_
  intro eq
  have ht := ha.trans hat
  have h := rigid ha hab opt eq.symm
  have l := (h a (And.intro le_rfl hab.le)).1
  have r := (h t (And.intro hat.le htb)).1
  rw [inner ht hat.le, slope] at l
  rw [inner ht le_rfl, slope] at r
  field_simp at l r
  have hsq : a^2 < t^2 := by nlinarith
  linarith only [l, r, mul_lt_mul_of_pos_left hsq hp]

/-- The physical cap becomes radius-dependent in geometric coordinates. -/
def logCap (a b M : Real) (f : Real -> Real) : Prop :=
  forall x : GK.Pos, Membership.mem (Icc a b) x.val ->
    |GK.D GK.geometric GK.classical (GK.onPos f) x| <= x.val*M

def logCost (a b : Real) (f : Real -> Real) :=
  GK.integral GK.geometric GK.classical
    (fun x => x.val * (GK.D GK.geometric GK.classical (GK.onPos f) x)^2)
    (GK.geometric (Real.log a)) (GK.geometric (Real.log b))

theorem cap_iff (ha : 0 < a) (w : Wall a b f d) :
    Iff (logCap a b M f) (forall r, Membership.mem (Icc a b) r -> |d r| <= M) := by
  have scale (x : GK.Pos) (hx : Membership.mem (Icc a b) x.val) :
      |GK.D GK.geometric GK.classical (GK.onPos f) x| = x.val * |d x.val| := by
    rw [(GK.hasD_anageometric (a := x) (w.2.2.2 _ hx)).D_eq,
      abs_mul, abs_of_pos x.property]
  constructor
  . intro h r hr
    let x : GK.Pos := Subtype.mk r (ha.trans_le hr.1)
    have hh := h x hr
    rw [scale x hr] at hh
    exact le_of_mul_le_mul_left hh x.property
  . intro h x hx
    rw [scale x hx]
    exact mul_le_mul_of_nonneg_left (h _ hx) x.property.le

theorem logCost_eq (ha : 0 < a) (hab : a < b) (w : Wall a b f d) :
    logCost a b f = action a b d := by
  rw [decompose ha hab w]
  exact geometric_action ha hab w

/-- Stability and the attained value in log radius. The separate theorem
    admissible gives membership of this profile in the wall class. -/
theorem sharp_log (ha : 0 < a) (hab : a < b) (hat : a <= t) (htb : t <= b)
    (hp : 0 < M) (hn : M*(2*t-a-t^2/b) = 1) :
    And (logCap a b M (shape a M t))
    (And (logCost a b (shape a M t) = price a b M t)
      (forall g e, Wall a b g e -> logCap a b M g ->
        price a b M t + action a b (fun r => e r - rate M t r) <= logCost a b g)) := by
  have opt := admissible ha hat htb hn
  refine And.intro ((cap_iff ha opt).mpr (fun r _ => capped (ha.trans_le hat) hp r))
    (And.intro ((logCost_eq ha hab opt).trans (cost ha hat htb)) ?_)
  intro g e w c
  rw [logCost_eq ha hab w]
  exact projection ha hat htb hp hn w (fun r hr => (abs_le.mp ((cap_iff ha w).mp c r hr)).1)

theorem benchmark :
    And (Wall 1 2 (shape 1 (8/7) (3/2)) (rate (8/7) (3/2)))
    (And (logCap 1 2 (8/7) (shape 1 (8/7) (3/2)))
      (logCost 1 2 (shape 1 (8/7) (3/2)) = 314/147)) := by
  have h := sharp_log (a := 1) (b := 2) (t := 3/2) (M := 8/7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact And.intro (admissible (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (And.intro h.1 (h.2.1.trans (by norm_num [price])))

variable {v : Real}

/-- Warp.source is 16 pi times the normal density under the supplied
    flat-slice reduction. Test every direction of the radial gradient. -/
def floorAt (v M u : Real) : Prop :=
  forall x y z : Real, x^2 + y^2 + z^2 = 1 ->
    -(v^2*M^2/2) <= source 0 v (u*x) (u*y) (u*z)

theorem floor_iff (hv : Not (v = 0)) (hp : 0 < M) (u : Real) :
    Iff (floorAt v M u) (|u| <= M) := by
  have h (x y z : Real) (unit : x^2 + y^2 + z^2 = 1) :
      source 0 v (u*x) (u*y) (u*z) = -(v^2*u^2/2) + (v*u*x)^2/2 := by
    unfold source constraint
    linarith only [congrArg (fun q => v^2*u^2*q) unit]
  constructor
  . intro bound
    have test := bound 0 1 0 (by norm_num)
    rw [h 0 1 0 (by norm_num)] at test
    have hsq : u^2 <= M^2 := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hv)
      linarith only [test]
    exact abs_le.mpr (And.intro (by nlinarith) (by nlinarith))
  . intro cap x y z unit
    rw [h x y z unit]
    have hsq := sq_le_sq' (abs_le.mp cap).1 (abs_le.mp cap).2
    linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg v), sq_nonneg (v*u*x)]

/-- The minimizer saturates the worst normal source at the inner face.
    Every wall meeting the same source floor pays at least this cost.
    Use admissible for class membership and cost for the attained value. -/
theorem source_tradeoff (ha : 0 < a) (hat : a <= t) (htb : t <= b)
    (hv : Not (v = 0)) (hp : 0 < M) (hn : M*(2*t-a-t^2/b) = 1) :
    And (forall r, Membership.mem (Icc a b) r -> floorAt v M (rate M t r))
    (And (source 0 v 0 (rate M t a) 0 = -(v^2*M^2/2))
    (forall g e, Wall a b g e ->
      (forall r, Membership.mem (Icc a b) r -> floorAt v M (e r)) ->
      price a b M t <= action a b e)) := by
  have ht := ha.trans_le hat
  refine And.intro (fun r _ => (floor_iff hv hp _).mpr (capped ht hp r))
    (And.intro ?_ ?_)
  . rw [inner ht hat]
    unfold source constraint
    ring
  . intro g e w cap
    have h := projection ha hat htb hp hn w
      (fun r hr => (abs_le.mp ((floor_iff hv hp _).mp (cap r hr))).1)
    exact le_trans (le_add_of_nonneg_right (intervalIntegral.integral_nonneg (hat.trans htb)
      (fun r _ => mul_nonneg (sq_nonneg r) (sq_nonneg _)))) h

/-- A loose cap leaves the free optimizer feasible. -/
theorem loose (ha : 0 < a) (hab : a < b) (hp : 0 < M)
    (hi : 1 <= M*(a-a^2/b)) :
    And (logCap a b M (profile a b)) (logCost a b (profile a b) = capacity a b) := by
  have hb := ha.trans hab
  have hw := sub_pos.mpr hab
  have opt := sharp ha hab
  refine And.intro ((cap_iff ha opt.1).mpr ?_) ((logCost_eq ha hab opt.1).trans opt.2.1)
  intro r hr
  have rp := ha.trans_le hr.1
  have h : capacity a b <= M*a^2 := by
    unfold capacity
    field_simp at hi
    field_simp
    linarith
  have hk : 0 < capacity a b := by unfold capacity; positivity
  unfold slope
  rw [abs_neg, abs_of_nonneg (by positivity)]
  have hs := sq_le_sq' (show -r <= a by linarith) hr.1
  have e := h.trans (mul_le_mul_of_nonneg_left hs hp.le)
  field_simp
  linarith only [e]

end Warp.Peak

#print axioms Warp.Peak.switch_exists
#print axioms Warp.Peak.strict
#print axioms Warp.Peak.sharp_log
#print axioms Warp.Peak.benchmark
#print axioms Warp.Peak.source_tradeoff
#print axioms Warp.Peak.loose
