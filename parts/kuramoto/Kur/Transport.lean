import Kur.Exact

/-!
Kur.Transport: pair-level inequalities for states near a quarter-turn configuration, used to bound
the mass of an oscillator's own cluster (Kur.Flow).

What is proved. Fix a reference oscillator `k` and write `x i = a i - a k`, where all
`cos (x i)` are 1, 0 or -1 (`kind`). Then `P x`, `O x`, `T x` are the indicators that `i` is in the
same, the opposite, or an adjacent cluster as `k`, and `P + O + T = 1` (`vals`). `ident` gives a
trigonometric identity and a counting inequality for a pair of such angles. `pairFlux`: for a
quarter-turn `d`, `|t| <= 0.01`, `|r| <= 2` and `r = 0` whenever `cos d = 1`,
`B d t + O d + (sin d - sin (d + t)) r <= 0.0004`. `transportPair`: for a weight `a` in
`[0,1]`, quarter-turn angles `x`, `y` with `x - y` also a quarter turn, and a small offset
`|t| <= 0.01` (think `t = u i - u j`), the two counting terms `transTerm a x y + transTerm a y x`
are at most `a*(sin(x-y+t) (sin x - sin y)) - a*B (x-y) t + 0.0004`.

Idea. Summed over `j`, `transTerm (A i j) (x i) (x j)` is `P (x i) * (row sum of i - sameMass)
- O (x i) * (number of oscillators in adjacent clusters)`, so a density hypothesis bounds it from
below. Fix a reference cluster of size `p` and an opposite cluster of size `o`. When every row sum
is at least `mu*n`, the two indicator terms give the lower bound `p*(mu*n - p) - o*(n - p - o)`
for the ordered total, the left side of `flux` (Kur.Flow). For symmetric `A`, summing
`transportPair` over all ordered pairs bounds this total from above: swapping the indices in the
second term and using `A i j = A j i` gives twice the ordered total. At a local minimum
stationarity (`stationary`, Kur.Shear) in the directions `v i = sin (x i)` and `v i = u i` cancels
the two sine sums, and the remaining `- traceB` is nonpositive (`trace`, Kur.Stability). Dividing
the allowance `0.0004 n^2` by two gives `0.0002 n^2`.
Kur.Flow does the summation (`flux`); Kur.FineFlow repeats it with
smaller constants. `ident` considers the nine combinations of the two cosines; `pairFlux` the three
values of `cos d`, bounding each expression with `smallSin` (Kur.Shear); `transportPair` combines
these with a bound for each order of the pair, using `0 <= a <= 1`.

Comparison with the published route. Kur.Flow uses these pair inequalities in its summation
argument. No literature search was recorded for the inequalities.
-/
noncomputable section
namespace Kur
open Real Finset
set_option maxHeartbeats 1200000
variable {n : ℕ}
/-- `P x = (cos^2 x + cos x)/2`: equals 1 if `cos x = 1`, and 0 if `cos x = 0` or `-1`. -/
def P (x : ℝ) := (cos x ^ 2 + cos x)/2
/-- `O x = (cos^2 x - cos x)/2`: equals 1 if `cos x = -1`, and 0 if `cos x = 0` or `1`. -/
def O (x : ℝ) := (cos x ^ 2 - cos x)/2
/-- `T x = 1 - cos^2 x`: equals 1 if `cos x = 0`, and 0 if `cos x = 1` or `-1`. -/
def T (x : ℝ) := 1-cos x ^ 2
/-- `x` is a quarter-turn angle: `cos x` is 1, 0 or -1. -/
def kind (x : ℝ) := cos x = 1 ∨ cos x = 0 ∨ cos x = -1
/-- For a quarter-turn angle the three indicators are nonnegative, `P x <= 1`, and
`P x + O x + T x = 1` (exactly one of them is 1). Check the three values of `cos x`. -/
theorem vals {x : ℝ} (h : kind x) :
    0 ≤ P x ∧ P x ≤ 1 ∧ 0 ≤ O x ∧ 0 ≤ T x ∧ P x + O x + T x=1 := by
  rcases h with e|e|e <;> norm_num [P,O,T,e]
/-- A quarter-turn angle has `sin x = 0` unless `cos x = 0`: it is `(cos, sin) = (1, 0)`, or
`cos = 0`, or `(-1, 0)`. From `sin^2 x + cos^2 x = 1`. -/
theorem trig {x : ℝ} (h : kind x) :
    (cos x=1 ∧ sin x=0) ∨ cos x=0 ∨ (cos x= -1 ∧ sin x=0) := by
  rcases h with e|e|e
  · exact Or.inl ⟨e,by nlinarith [sin_sq_add_cos_sq x]⟩
  · exact Or.inr (Or.inl e)
  exact Or.inr (Or.inr ⟨e,by nlinarith [sin_sq_add_cos_sq x]⟩)
/-- An identity and a counting inequality for quarter-turn angles `x`, `y`:
`sin(x - y) (sin x - sin y) = P x T y + P y T x - O x T y - O y T x`, and
`P x O y + P y O x <= O (x - y)` (one angle in the reference cluster and the other opposite to
it differ by a half turn; the right side also counts pairs whose two angles are both adjacent to
the reference but opposite to each other).
Proved by cases on the three values of `cos x` and of `cos y`, expanding
`sin (x - y)` and `cos (x - y)` by the subtraction formulas. -/
theorem ident {x y : ℝ} (a : kind x) (b : kind y) :
    sin (x-y)*(sin x-sin y) = P x*T y+P y*T x-O x*T y-O y*T x ∧
    P x*O y+P y*O x ≤ O (x-y) := by
  have xx := sin_sq_add_cos_sq x
  have yy := sin_sq_add_cos_sq y
  -- auxiliary fact for the case analysis: sin^2 x + cos^2 x = 1 multiplied by sin^2 y; each of the
  -- nine cases is then evaluated by `simp_all` and closed by `nlinarith`
  have prod := congrArg (fun z => z*sin y^2) xx
  unfold P O T
  rw [sin_sub,cos_sub]
  rcases trig a with ⟨u,v⟩|u|⟨u,v⟩ <;> rcases trig b with ⟨w,z⟩|w|⟨w,z⟩ <;>
    simp_all only [zero_mul,mul_zero,add_zero,zero_add,one_mul,mul_one] <;>
    constructor <;> nlinarith [sq_nonneg (sin x-sin y)]

/-- `B d t = b(cos (d + t)) + sin (d + t) * t`, the pair contribution of the trace test and of
the first-order condition for the perturbed difference `d + t`. -/
def B (d t : ℝ) := b (cos (d+t)) + sin (d+t)*t
/-- Small-angle bound. For quarter-turn `d`, `|t| <= 0.01`, `|r| <= 2` and `r = 0` whenever
`cos d = 1`: `B d t + O d + (sin d - sin (d + t)) * r <= 0.0004`. By cases on `cos d`:
`cos d = 1`: `r = 0`, `O d = 0` and `B` is `cos t (1 - cos t) + t sin t <= 1.5 t^2`;
`cos d = 0`: `O d = 0`, `B <= 0.007 t^2` by `smallSin`, and the `r` term is at most
`2 (1 - cos t) <= t^2`; `cos d = -1`: `O d = 1`, `B + O d = -c - c^2 + 1 - t sin t` with `c = cos t`,
and `1 - c - c^2 = -1 + 3 (1 - c) - (1 - c)^2`, so with `t sin t >= 0.999 t^2` and the `r` term at
most `0.02` the sum is at most `-1 + 0.501 t^2 + 0.02`. All three are below `0.0004`. -/
theorem pairFlux {d t r : ℝ} (hd : kind d) (ht : |t| ≤ 0.01) (hr : |r| ≤ 2) (zero : cos d = 1 → r=0) :
    B d t + O d + (sin d - sin (d+t))*r ≤ 0.0004 := by
  -- t^2 <= 0.0001 and the small-angle bounds of `smallSin`
  have k : t^2 ≤ 0.0001 := by nlinarith [abs_nonneg t,sq_abs t]
  have f := smallSin ht
  -- |sin t * r| <= 0.01 * 2 = 0.02 (used when cos d = -1)
  have w : |sin t*r| ≤ 0.02 := by
    rw [abs_mul]
    linarith [mul_le_mul ((abs_sin_le_abs (x:=t)).trans ht) hr (abs_nonneg _) (by norm_num)]
  have v := one_sub_sq_div_two_le_cos (x:=t)
  have ct := cos_le_one t
  -- |sin d (1 - cos t) r| <= 2 (1 - cos t) <= t^2 <= 0.0001 (used when cos d = 0)
  have l : |sin d*(1-cos t)*r| ≤ 0.0001 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ct)]
    have z := mul_le_of_le_one_left (sub_nonneg.mpr ct) (abs_sin_le_one d)
    nlinarith [mul_le_mul z hr (abs_nonneg _) (sub_nonneg.mpr ct)]
  -- expand cos (d + t), sin (d + t), then split on the three quarter-turn values of d
  unfold B b O
  rw [cos_add,sin_add]
  rcases trig hd with ⟨e,g⟩|e|⟨e,g⟩
  · rw [e,g,zero e];linarith [abs_le.mp w,f.2.2.2,sq_nonneg (cos t-1)]
  · rw [e]
    have a : |sin d*(t*cos t-sin t)| ≤ 0.007*t^2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one d)).trans f.2.1
    linarith [abs_le.mp a,abs_le.mp l,sq_nonneg (sin d*sin t)]
  · rw [e,g];linarith [abs_le.mp w,f.2.2.1,sq_nonneg (cos t-1),sq_nonneg t]

/-- `transTerm a x y = P x * (a - P y) - O x * T y`: for a weight `a`, the contribution of an
ordered pair, where `x`, `y` are the phases of the pair relative to the reference oscillator.
Summed over `y` with `a` the weights of a row, the first part is `P x` times the row sum minus
`P x` times the size of the reference cluster, and the second part subtracts `O x` times the number
of oscillators adjacent to the reference cluster. -/
def transTerm (a x y : ℝ) := P x*(a-P y) - O x*T y
/-- Pair estimate. For `0 <= a <= 1`, quarter-turn `x`, `y`, `x - y`, and `|t| <= 0.01`:
`transTerm a x y + transTerm a y x <= a * (sin (x - y + t) * (sin x - sin y)) - a * B (x - y) t
 + 0.0004`. Reason: each `transTerm` is at most `a * (P p T q - O p T q + P p O q)` (use `a <= 1`
and `P + O + T = 1`); adding the two orders and using `ident` the sum is at most
`a * (sin (x - y) (sin x - sin y) + O (x - y))`; finally `pairFlux` with `r = sin x - sin y`,
multiplied by `a >= 0`, replaces `a * sin d * r + a * O d` by
`a * sin (d + t) * r - a * B d t + 0.0004 * a`, and `a <= 1` gives the stated constant. -/
theorem transportPair {a x y t : ℝ} (ha : 0 ≤ a ∧ a ≤ 1)
    (hx : kind x) (hy : kind y) (hd : kind (x-y)) (ht : |t| ≤ 0.01) :
    transTerm a x y + transTerm a y x ≤
      a*(sin (x-y+t)*(sin x-sin y))-a*B (x-y) t + 0.0004 := by
  -- the sine-product identity and the opposite-cluster inequality of `ident` for the pair (x, y)
  have i := ident hx hy
  -- per order: transTerm a p q <= a (P p T q - O p T q + P p O q), from (1 - a) P p P q >= 0,
  -- (1 - a) O p T q >= 0 and P q + O q + T q = 1
  have v (p q : ℝ) (hp : kind p) (hq : kind q) :
      transTerm a p q ≤ a*(P p*T q-O p*T q+P p*O q) := by
    obtain ⟨a1,_,a2,_,_⟩ := vals hp
    obtain ⟨b1,_,_,b2,b3⟩ := vals hq
    unfold transTerm
    linarith [mul_nonneg (sub_nonneg.mpr ha.2) (mul_nonneg a1 b1),
      mul_nonneg (sub_nonneg.mpr ha.2) (mul_nonneg a2 b2),congrArg (fun s => a*P p*s) b3]
  -- if the two angles are in the same cluster (cos (x - y) = 1) then sin x = sin y, as required
  -- by `pairFlux` (r = 0)
  have h0 : cos (x-y) = 1 → sin x-sin y=0 := by
    intro h
    obtain ⟨k,hk⟩ := (cos_eq_one_iff _).mp h
    rw [show x = y+k*(2*π) by linarith,sin_add_int_mul_two_pi,sub_self]
  -- |sin x - sin y| <= 2, so `pairFlux` applies with r = sin x - sin y
  have e := pairFlux hd ht (show |sin x-sin y| ≤ 2 by
    linarith [abs_sub (sin x) (sin y),abs_sin_le_one x,abs_sin_le_one y]) h0
  have z := mul_le_mul_of_nonneg_left e ha.1
  -- add the bounds for both orders, `ident`, and `pairFlux` multiplied by a >= 0
  linarith [v x y hx hy,v y x hy hx,mul_le_mul_of_nonneg_left i.2 ha.1,
    congrArg (fun s => a*s) i.1]
