import Belief
import Bridge.Dual
import Discovery.Binary

/-! Learning a binary forecast from a binary test. All log units are
natural unless divided by log 2. A zero-mass report contributes zero
regardless of the dummy value of the conditional probability there. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Gain
open Real Bridge.Entropy Fuller.Belief

def H (p : Real) := eta p + eta (1-p)
def mix (p x y : Real) := p*x + (1-p)*y
def gain (p x y : Real) := H (mix p x y) - p*H x - (1-p)*H y
def remaining (u v : Real) := (u+v) * H (share u v)

private theorem chain (x y : Real) : eta (x*y) = x * eta y + y * eta x := by
  by_cases hx : x = 0
  . simp [hx,eta]
  by_cases hy : y = 0
  . simp [hy,eta]
  unfold eta
  rw [log_mul hx hy]
  ring

private theorem partition {u v : Real} (hu : 0 <= u) (hv : 0 <= v) :
    remaining u v = eta u + eta v - eta (u+v) := by
  by_cases hz : u+v = 0
  . have x : u = 0 := by linarith
    have y : v = 0 := by linarith
    simp [x,y,remaining,eta]
  have a : (u+v)*share u v = u := by unfold share; field_simp
  have b : (u+v)*(1-share u v) = v := by linarith
  have f := chain (u+v) (share u v)
  have g := chain (u+v) (1-share u v)
  rw [a] at f
  rw [b] at g
  unfold remaining H
  linarith only [f,g]

/-- p is the probability of B. x and y are the probabilities of the
same report given B and A. Gain equals expected posterior entropy drop. -/
theorem posterior_identity {p x y : Real} (hp : 0 <= p) (hq : p <= 1)
    (hx : 0 <= x) (hu : x <= 1) (hy : 0 <= y) (hv : y <= 1) :
    gain p x y = H p - remaining (p*x) ((1-p)*y) -
      remaining (p*(1-x)) ((1-p)*(1-y)) := by
  rw [partition (mul_nonneg hp hx) (mul_nonneg (sub_nonneg.mpr hq) hy),
      partition (mul_nonneg hp (sub_nonneg.mpr hu))
        (mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hv)),
      chain p x,chain (1-p) y,chain p (1-x),chain (1-p) (1-y),
      show p*(1-x)+(1-p)*(1-y) = 1-mix p x y by unfold mix; ring]
  unfold gain H mix
  ring

/-- An application of the earlier reconstruction inequality to the
likelihoods themselves. The residual remains valid at zero likelihood. -/
private theorem lower {p x y : Real} (hp : 0 < p) (hq : p < 1)
    (hx : 0 <= x) (hy : 0 <= y) :
    p*residual x (mix p x y) + (1-p)*residual y (mix p x y) <=
    eta (mix p x y) - p*eta x - (1-p)*eta y := by
  have a := sub_pos.mpr hq
  have b := mul_nonneg hp.le hx
  have c := mul_nonneg a.le hy
  have h : 0 <= mix p x y := add_nonneg b c
  have mx : mix p x y = 0 -> x = 0 := by
    intro hz
    exact (mul_eq_zero.mp (show p*x = 0 by unfold mix at hz; linarith)).resolve_left hp.ne'
  have my : mix p x y = 0 -> y = 0 := by
    intro hz
    exact (mul_eq_zero.mp (show (1-p)*y = 0 by unfold mix at hz; linarith)).resolve_left a.ne'
  have u := entry 0 h hx (show (0:Real) < 1 by norm_num) mx
  have v := entry 0 h hy (show (0:Real) < 1 by norm_num) my
  simp only [reward,model,exp_zero,log_one,mul_one,div_one,mul_zero,add_zero,zero_add] at u v
  have r := mul_le_mul_of_nonneg_left u hp.le
  have s := mul_le_mul_of_nonneg_left v a.le
  unfold eta mix at r s
  unfold eta mix
  linarith only [r,s]

private theorem spread {p x y : Real} (hp : 0 < p) (hq : p < 1)
    (hx : 0 <= x) (hy : 0 <= y) :
    p*(1-p)*residual x y <= eta (mix p x y) - p*eta x - (1-p)*eta y := by
  refine le_trans ?_ (lower hp hq hx hy)
  unfold Bridge.Entropy.residual
  linarith only [sq_nonneg (p*sqrt x + (1-p)*sqrt y - sqrt (mix p x y))]

/-- Eliminate the common mixture from the two residual bounds. This
lower bound also allows a report that is impossible under one target. -/
theorem channel_floor {p x y : Real} (hp : 0 < p) (hq : p < 1)
    (hx : 0 <= x) (hu : x <= 1) (hy : 0 <= y) (hv : y <= 1) :
    p*(1-p)*(residual x y + residual (1-y) (1-x)) <= gain p x y := by
  have l := spread hp hq hx hy
  have r := spread hp hq (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
  rw [show mix p (1-x) (1-y) = 1-mix p x y by unfold mix; ring] at r
  unfold gain H
  unfold Bridge.Entropy.residual at l r
  unfold Bridge.Entropy.residual
  rw [sub_sq_comm (sqrt (1-y)) (sqrt (1-x))]
  linarith only [l,r]

/-- Bound the squared difference in binary report probabilities by
the squared distance between their square-root vectors. -/
theorem report_distance {x y : Real} (hx : 0 <= x) (hu : x <= 1)
    (hy : 0 <= y) (hv : y <= 1) :
    (x-y)^2 <= residual x y + residual (1-y) (1-x) := by
  let a := sqrt x - sqrt y
  let b := sqrt (1-y) - sqrt (1-x)
  let c := sqrt x + sqrt y
  let d := sqrt (1-y) + sqrt (1-x)
  have eq : a*c + b*d = 2*(x-y) := by
    unfold a b c d
    rw [mul_comm (sqrt x - sqrt y), mul_comm (sqrt (1-y) - sqrt (1-x)),
      <- sq_sub_sq, <- sq_sub_sq, sq_sqrt hx, sq_sqrt hy,
      sq_sqrt (sub_nonneg.mpr hv), sq_sqrt (sub_nonneg.mpr hu)]
    ring
  have norm : c^2+d^2 <= 4 := by
    unfold c d
    nlinarith only [sq_sqrt hx, sq_sqrt hy, sq_sqrt (sub_nonneg.mpr hv),
      sq_sqrt (sub_nonneg.mpr hu), sq_nonneg (sqrt x - sqrt y),
      sq_nonneg (sqrt (1-y) - sqrt (1-x))]
  have bound := mul_le_mul_of_nonneg_left norm (add_nonneg (sq_nonneg a) (sq_nonneg b))
  have cs : (a*c+b*d)^2 <= (a^2+b^2)*(c^2+d^2) := by
    linarith only [sq_nonneg (a*d-b*c)]
  rw [eq] at cs
  change (x-y)^2 <= a^2+b^2
  linarith only [cs,bound]

theorem quadratic_floor {p x y : Real} (hp : 0 < p) (hq : p < 1)
    (hx : 0 <= x) (hu : x <= 1) (hy : 0 <= y) (hv : y <= 1) :
    p*(1-p)*(x-y)^2 <= gain p x y :=
  le_trans (mul_le_mul_of_nonneg_left (report_distance hx hu hy hv)
    (mul_nonneg hp.le (sub_nonneg.mpr hq.le))) (channel_floor hp hq hx hu hy hv)

theorem gain_positive {p x y : Real} (hp : 0 < p) (hq : p < 1)
    (hx : 0 <= x) (hu : x <= 1) (hy : 0 <= y) (hv : y <= 1)
    (ne : Ne x y) : 0 < gain p x y := by
  exact lt_of_lt_of_le
    (mul_pos (mul_pos hp (sub_pos.mpr hq)) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)))
    (quadratic_floor hp hq hx hu hy hv)

private theorem upper {p x y : Real} (hp : 0 <= p) (hq : p <= 1)
    (hx : 0 < x) (lt : x < y) :
    2*(eta (mix p x y) - p*eta x - (1-p)*eta y) < residual x y := by
  have b := Discovery.Entropy.binary_strict (sub_nonneg.mpr hq) hp (by ring)
    (Real.sqrt_pos.mpr hx) (Real.sqrt_lt_sqrt hx.le lt)
  rw [Real.sq_sqrt hx.le, Real.sq_sqrt (hx.trans lt).le,sub_sq_comm] at b
  unfold Discovery.Entropy.phi at b
  unfold eta mix Bridge.Entropy.residual
  rw [add_comm (p*x) ((1-p)*y)]
  linarith only [b]

/-- The two-point discovery theorem bounds information in natural log
units by half the squared distance between square-root channel rows.
For comparison, apply the two-point inequality in Chafai and Malrieu
(2010), Lemma 4.1, to each output and sum. The unequal interior prior
coefficient is strictly below one half. For the fair prior see the
strictness argument after Theorem 4 in Jayram and Arikan (2018), p. 5768.
https://www.numdam.org/article/AIHPB_2010__46_1_72_0.pdf#page=12
https://yoksis.bilkent.edu.tr/pdf/files/13408.pdf#page=2 -/
theorem channel_bound {p x y : Real} (hp : 0 <= p) (hq : p <= 1)
    (hx : 0 < x) (lt : x < y) (hy : y < 1) :
    2*gain p x y < residual x y + residual (1-y) (1-x) := by
  have u := upper hp hq hx lt
  have v := upper (sub_nonneg.mpr hq) (by linarith : 1-p <= 1)
    (sub_pos.mpr hy) (by linarith : 1-y < 1-x)
  rw [show mix (1-p) (1-y) (1-x) = 1-mix p x y by unfold mix; ring,
      show 1-(1-p) = p by ring] at v
  unfold gain H
  linarith only [u,v]

/-- Reuse the finite network mixing proof for arbitrary positive
posterior and prior distributions, independently of any dynamics. -/
theorem update_bound {I : Type} (s : Finset I) (post pre : I -> GK.Pos)
    (ha : s.sum (fun i => (post i).val) = 1)
    (hb : s.sum (fun i => (pre i).val) = 1) :
    (s.sum (fun i => |(post i).val - (pre i).val|) / 2)^2 <=
      Observations.Flux.kl s post pre := by
  rw [Bridge.Dual.kl_entropy]
  have bound := GK.EntropyMixing.variation_sq_le (Bridge.Dual.normalized s post pre ha hb)
  have identity : GK.EntropyMixing.variation s (fun i => (pre i).val)
      (Bridge.Dual.ratio post pre) = s.sum (fun i => |(post i).val - (pre i).val|) / 2 := by
    unfold GK.EntropyMixing.variation
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hp := (pre i).property
    simp only [Bridge.Dual.ratio]
    rw [show (pre i).val * |(post i).val / (pre i).val - 1| =
        |(pre i).val * ((post i).val / (pre i).val - 1)| by rw [abs_mul, abs_of_pos hp]]
    congr 1
    field_simp
  rw [identity] at bound
  exact bound

theorem no_gain_iff {p x y : Real} (hp : 0 < p) (hq : p < 1)
    (hx : 0 <= x) (hu : x <= 1) (hy : 0 <= y) (hv : y <= 1) :
    gain p x y = 0 <-> x = y := by
  constructor
  . intro h
    by_contra ne
    exact (gain_positive hp hq hx hu hy hv ne).ne' h
  . intro h
    subst y
    unfold gain
    rw [show mix p x x = x by unfold mix; ring]
    ring

private theorem fraction {x y n : Real} (hx : 0 < x) (hy : 0 < y) (hs : x+y = n) :
    H (x/n) = log n - (x*log x + y*log y)/n := by
  have hn : 0 < n := by linarith
  have eq : 1-x/n = y/n := by field_simp; linarith
  unfold H eta
  rw [eq, log_div hx.ne' hn.ne', log_div hy.ne' hn.ne']
  field_simp
  rw [<- hs]
  ring

/-- One-sided alarm versus an 80 percent symmetric sensor at a
10 percent prior. The log comparison reduces to integer arithmetic. -/
theorem sensor_order :
    gain (1/10) (1/5) 0 < gain (1/10) (4/5) (1/5) := by
  have power : (13:Real)^13 * 37^37 * 5^45 < 49^49 * 4^36 := by
    exact_mod_cast (by decide +kernel : (13:Nat)^13 * 37^37 * 5^45 < 49^49 * 4^36)
  have l := Real.log_lt_log (by positivity) power
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)] at l
  simp only [log_pow] at l
  norm_num at l
  have small := fraction (by norm_num : (0:Real) < 1) (by norm_num : (0:Real) < 49)
    (by norm_num : (1:Real)+49 = 50)
  have large := fraction (by norm_num : (0:Real) < 13) (by norm_num : (0:Real) < 37)
    (by norm_num : (13:Real)+37 = 50)
  have base := fraction (by norm_num : (0:Real) < 1) (by norm_num : (0:Real) < 4)
    (by norm_num : (1:Real)+4 = 5)
  have symm : H (4/5) = H (1/5) := by unfold H; norm_num; ring
  have zero : H 0 = 0 := by simp [H,eta]
  unfold gain
  rw [show mix (1/10) (1/5) 0 = 1/50 by unfold mix; norm_num,
      show mix (1/10) (4/5) (1/5) = 13/50 by unfold mix; norm_num,
      zero,symm,small,large,base,log_one]
  linarith only [l]

/-- Predict B exactly when the alarm fires. Its error (only missed
B cases) beats every deterministic rule for the symmetric sensor. -/
theorem ranking_reversal :
    gain (1/10) (1/5) 0 < gain (1/10) (4/5) (1/5) /\
    forall rule, (1/10)*(1-1/5) < risk (9/10) (4/5) rule := by
  refine And.intro sensor_order ?_
  intro rule
  have lo := (decision_error (9/10) (4/5) (by norm_num)).2
    (Set.mem_range_self rule)
  norm_num at lo
  linarith


def bits (p x y : Real) := gain p x y / log 2

private theorem nonnegative {u v : Real} (hu : 0 <= u) (hv : 0 <= v) :
    0 <= remaining u v := by
  by_cases zero : u+v = 0
  . simp [remaining,zero]
  have h := add_nonneg hu hv
  have lo : 0 <= share u v := div_nonneg hu h
  have hi : share u v <= 1 := by
    have z : 1-share u v = v/(u+v) := by unfold share; field_simp; ring
    apply sub_nonneg.mp
    rw [z]
    exact div_nonneg hv h
  have good (t : Real) (a : 0 <= t) (b : t <= 1) : 0 <= eta t :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr a) (log_nonpos a b)
  exact mul_nonneg h (add_nonneg (good _ lo hi)
    (good _ (sub_nonneg.mpr hi) (by linarith)))

/-- A perfect observation attains the upper bound for any binary channel. -/
theorem perfect_max {p x y : Real} (hp : 0 <= p) (hq : p <= 1)
    (hx : 0 <= x) (hu : x <= 1) (hy : 0 <= y) (hv : y <= 1) :
    bits p x y <= H p / log 2 /\ bits p 1 0 = H p / log 2 := by
  unfold bits
  constructor
  . apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1:Real) < 2)).le
    rw [posterior_identity hp hq hx hu hy hv]
    have u := nonnegative (mul_nonneg hp hx) (mul_nonneg (sub_nonneg.mpr hq) hy)
    have v := nonnegative (mul_nonneg hp (sub_nonneg.mpr hu))
      (mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hv))
    linarith
  . simp [gain,mix,H,eta]

/-- Fair forecasts carry one bit. Any other prior with both possibilities
still allowed needs one exact binary answer but has less entropy. -/
theorem fair_peak {p : Real} (hp : 0 <= p) (hq : p <= 1) :
    H (1/2) / log 2 = 1 /\ (Ne p (1/2) -> H p / log 2 < 1) := by
  have pos := log_pos (by norm_num : (1:Real) < 2)
  have mid : H (1/2) = log 2 := by
    unfold H eta
    rw [show (1:Real)-1/2 = 1/2 by norm_num, log_div one_ne_zero (by norm_num),log_one]
    ring
  rw [mid]
  refine And.intro (div_self pos.ne') ?_
  intro different
  have h := gain_positive (by norm_num : (0:Real) < 1/2) (by norm_num)
    hp hq (sub_nonneg.mpr hq) (by linarith) (by intro e; apply different; linarith)
  have symm : H (1-p) = H p := by
    unfold H
    rw [show 1-(1-p) = p by ring,add_comm]
  unfold gain at h
  rw [show mix (1/2) p (1-p) = 1/2 by unfold mix; ring,mid,symm] at h
  exact (div_lt_one pos).mpr (by linarith)

end Fuller.Gain

#print axioms Fuller.Gain.posterior_identity
#print axioms Fuller.Gain.channel_floor
#print axioms Fuller.Gain.gain_positive
#print axioms Fuller.Gain.channel_bound
#print axioms Fuller.Gain.update_bound
#print axioms Fuller.Gain.no_gain_iff
#print axioms Fuller.Gain.sensor_order
#print axioms Fuller.Gain.ranking_reversal
#print axioms Fuller.Gain.perfect_max
#print axioms Fuller.Gain.fair_peak
