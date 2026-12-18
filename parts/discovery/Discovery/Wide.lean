import Discovery.Optimal

/-! Beyond the original quarter-turn range, the middle state's curvature
can be nonpositive. Pure multiplicative errors preserve this information.
A separate theorem checks what an absolute error floor destroys.

What is proved, in plain words. This file extends `Discovery.Optimal`, where one oscillator of
the four-oscillator ring (`Discovery.Ring`) is advanced by a pulse angle u and the jet of Q
(its value, first and second time derivative, `Discovery.Calibration`) is read up to an unknown
gain, an unknown time scale and a relative error eps. Writing x = cos u, the jets of the three
hidden states A, B, C are the closed forms `model K x`. For the principal angle u = arccos x,
the range 0 <= x < 1 treated in `Optimal` means 0 < u <= pi/2. The range -1 < x <= -3/13
studied here gives principal angles strictly between pi/2 and pi, where the second
derivative of state B is nonpositive while those of A and C stay positive.
* `sign_obstruction`: a jet with second derivative <= 0 cannot be read as one with second
  derivative > 0, for any relative error eps < 1, so the sign of the curvature survives
  multiplicative error.
* `wide_iff`: for K > 0, -1 < x <= -3/13 and 0 <= eps < 1 the three states are separated if and
  only if stretch(eps)^4 < (1 - x)/(1 + x), where stretch(eps) = (1 + eps)/(1 - eps).
  Only the pair A, C can be confused; B is separated from both by the sign.
* `wideCos`, `wide_spec`, `wide_works`: for K > 0 and 0 <= eps < 1, the pulse arccos (wideCos eps)
  separates the states. Here wideCos eps = -(s + 1)/(s + 2), where s = stretch(eps)^4; this
  cosine lies strictly between -1 and -3/13. So with purely relative error there is always a
  separating pulse, whatever eps < 1 is, at the price of a pulse angle that depends on eps.
* `halfturn_tie`: at the half-turn u = pi the value, slope and curvature of B and C agree, so
  even exact jet measurements cannot distinguish them.
* `FloorFits`, `floor_collision`: with an additive error floor eta on the two derivatives (value
  exact), one common record of zero derivatives fits both B and C as soon as
  (K + 5 K^2)(1 + x) <= eta. For each fixed K > 0 and eta > 0 this holds once
  1 + x <= eta/(K + 5 K^2), that is for x close to -1 in the stated range. Thus for any fixed
  K > 0 and eta > 0, B and C become indistinguishable sufficiently close to the half-turn in
  the model that measures the value exactly and allows additive errors of size eta on each
  derivative.

Idea of the argument. For a jet with positive value, slope and curvature, the quantity that
positive gain and time scaling leave unchanged is the index val * second / first^2: match the
values by the gain, then the slopes by the time scale, and equal indices force the curvatures
to match too (`orbit`). Write S = stretch(eps). The two relative-error factors in the numerator
and the squared factor in the denominator can move an index I anywhere from I/S^2 to I S^2.
For indices I <= J the intervals meet exactly when J/S^2 <= I S^2, that is J <= S^4 I
(`ambiguous_iff`). In this range the
indices of A and C are (x+3)/(2(1-x)) and (x+3)/(2(1+x)), with ratio (1-x)/(1+x), which grows
without bound as x tends to -1. B has no positive index to compare, and the sign of its
curvature separates it. For the floor, the common record sits at the value (1 - x)/8 with zero
slope and zero curvature. The slopes and curvatures of B and C all contain a factor 1 + x, and
the remaining factors are bounded for fixed K, so the absolute errors of this record tend to
zero as x tends to -1.

Comparison with the literature. This is a design question for a specific finite-dimensional
model with relative error and two nuisance parameters. We did not find the statements
here in the sources consulted, and no published proof was read. The file uses no outside source.
-/
noncomputable section
open Real
namespace Discovery.Ring
open Jet State
variable {x K ε u : ℝ}

/-- A jet with second derivative <= 0 and one with second derivative > 0 can never be read
as the same record, whenever eps < 1. If both were explanations of one record y, y's second
derivative would be a positive gain times a positive time scale squared times the model's
second derivative times an error factor at least 1 - eps > 0; so it would be <= 0 for p and > 0
for q. -/
private theorem sign_obstruction {p q : Jet} (le : ε < 1)
    (a : p.second ≤ 0) (b : 0 < q.second) : ¬ Ambiguous ε p q := by
  -- y is read from p with error f, gain r, time scale s, and from q with g, c, d.
  rintro ⟨y,⟨f,hf,r,s,hr,hs,rfl⟩,⟨g,hg,c,d,hc,hd,h⟩⟩
  -- The error factors on the second derivative are at least 1 - eps > 0.
  have fp := (sub_pos.mpr le).trans_le hf.2.2.1
  have gp := (sub_pos.mpr le).trans_le hg.2.2.1
  have k := congrArg Jet.second h
  simp only [scale,Jet.mul] at k
  -- From p: second(y) = r s^2 (p.second f.second) <= 0, since r s^2 >= 0, p.second <= 0, f.second >= 0.
  have neg := mul_nonpos_of_nonneg_of_nonpos (mul_pos hr (sq_pos_of_pos hs)).le
    (mul_nonpos_of_nonpos_of_nonneg a fp.le)
  rw [k] at neg
  -- From q: second(y) = c d^2 (q.second g.second) > 0, a contradiction.
  exact not_le.mpr (mul_pos (mul_pos hc (sq_pos_of_pos hd)) (mul_pos b gp)) neg

/-- The B curvature is nonpositive. A and C have positive jets in reverse order.
In this range index(A) < index(C), the reverse of their order for 0 < x < 1.
Statement: for K > 0, -1 < x <= -3/13 and 0 <= eps < 1, the three states separate exactly when
stretch(eps)^4 < (1 - x)/(1 + x). Proof: by `three_tests` only the pairs (B, C), (C, A), (B, A)
matter; B against C or A is excluded by `sign_obstruction`, and for the positive jets A, C
`ambiguous_iff` turns the pair into an index inequality, with ratio (1 - x)/(1 + x). -/
theorem wide_iff (hk : 0 < K) (lo : -1 < x) (hi : x ≤ -3/13)
    (he : 0 ≤ ε) (le : ε < 1) :
    Separates (model K x) ε ↔ stretch ε ^ 4 < (1-x)/(1+x) := by
  -- Signs of the factors: 1 - x, 1 + x and x + 3 are positive on the range -1 < x <= -3/13.
  have p : 0 < 1-x := by linarith
  have q : 0 < 1+x := by linarith
  have r : 0 < x+3 := by linarith
  -- A and C have positive jets: every component is a product of positive factors.
  have a : Positive (model K x A) := by
    simp only [model,Positive]
    exact ⟨by positivity,by positivity,by positivity⟩
  have c : Positive (model K x C) := by
    simp only [model,Positive]
    exact ⟨by positivity,by positivity,by positivity⟩
  -- B has second derivative K^2 (1-x)(1+x)(13x+3)/4 <= 0, because 13x + 3 <= 0 when x <= -3/13.
  have b : (model K x B).second ≤ 0 := by
    simp only [model]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by norm_num)
  -- The indices of A and C, from `model` (powers of K and common factors cancel).
  have ia : index (model K x A) = (x+3)/(2*(1-x)) := by
    simp only [model,index]; field_simp; ring
  have ic : index (model K x C) = (x+3)/(2*(1+x)) := by
    simp only [model,index]; field_simp; ring
  -- index A <= index C: cross-multiplying, (x+3)(1+x) <= (x+3)(1-x) since x <= 0 and x + 3 > 0.
  have ac : index (model K x A) ≤ index (model K x C) := by
    rw [ia,ic,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show x ≤ 0 by linarith) r.le]
  have rel : index (model K x C)/index (model K x A) = (1-x)/(1+x) := by
    rw [ia,ic]; field_simp
  -- Ambiguity is symmetric (swap the two explanations of the common record).
  have sym : Ambiguous ε (model K x C) (model K x A) ↔
      Ambiguous ε (model K x A) (model K x C) :=
    exists_congr fun _ => and_comm
  -- Rewrite the three pair tests; the pair (A, C) becomes the index inequality of `ambiguous_iff`
  -- (with index A <= index C), and its negation is stretch^4 * index A < index C.
  rw [three_tests, sym,ambiguous_iff he le a c ac,not_le,← rel,lt_div_iff₀ (index_pos a)]
  exact ⟨fun h => h.2.1,fun h =>
    ⟨sign_obstruction le b c.2.2,h,sign_obstruction le b a.2.2⟩⟩

/-- A finite signed-jet experiment for every fixed relative error below one.
Here the cosine is -(s + 1)/(s + 2) with s = stretch(eps)^4; then 1 + x = 1/(s + 2) and
1 - x = (2 s + 3)/(s + 2), whose ratio 2 s + 3 exceeds s. The chosen principal angle arccos (wideCos
eps) depends on
eps and lies strictly below pi. -/
def wideCos (ε : ℝ) : ℝ := -(stretch ε ^ 4 + 1)/(stretch ε ^ 4 + 2)

/-- The chosen cosine lies in the range of `wide_iff`: -1 < wideCos eps < -3/13. After clearing
the positive denominator s + 2 the two inequalities read -(s + 2) < -(s + 1) and
-13 (s + 1) < -3 (s + 2), both linear in s >= 0. -/
theorem wide_spec (ε : ℝ) : -1 < wideCos ε ∧ wideCos ε < -3/13 := by
  have p : 0 ≤ stretch ε ^ 4 := by positivity
  unfold wideCos
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith

/-- For K > 0 and 0 <= eps < 1 the pulse angle arccos (wideCos eps) separates the three states
with relative error eps. Since wideCos eps is in (-1, -3/13), the angle has that cosine and
`wide_iff` reduces the claim to stretch^4 < (1 - x)/(1 + x), i.e. s < 2 s + 3. -/
theorem wide_works (hk : 0 < K) (he : 0 ≤ ε) (le : ε < 1) :
    Separates (pulse K (arccos (wideCos ε))) ε := by
  obtain ⟨lo,hi⟩ := wide_spec ε
  -- cos (arccos c) = c for c in [-1, 1], so the pulse jets are `model K (wideCos eps)`.
  rw [show pulse K (arccos (wideCos ε)) = model K (wideCos ε) from by
    funext i; rw [pulse_eq,cos_arccos lo.le (by linarith)]]
  -- By `wide_iff` the goal is stretch^4 * (1 + x) < 1 - x, with x = wideCos eps.
  rw [wide_iff hk lo hi.le he le,lt_div_iff₀ (show 0 < 1 + wideCos ε by linarith)]
  have p : 0 ≤ stretch ε ^ 4 := by positivity
  unfold wideCos
  -- Substituting x = -(s+1)/(s+2) and clearing the denominator gives a polynomial inequality
  -- in s >= 0 (equivalent to s < 2 s + 3), which nlinarith checks from p.
  field_simp [show stretch ε ^ 4 + 2 ≠ 0 by positivity]
  nlinarith

/-- At the half-turn u = pi (cos u = -1) the jets of B and C are equal: value 1/4 and zero
slope and curvature, because the factor 1 + x vanishes in both. So even exact jet measurements
(eps = 0) cannot distinguish B from C at the half-turn. -/
theorem halfturn_tie (K : ℝ) : pulse K π B = pulse K π C := by
  rw [pulse_eq,pulse_eq,cos_pi]
  norm_num [model]

/-- One additive error bound on each derivative. The value is exact here. In symbols: the
record y fits the model jet p with floor eta when y.val = p.val and the first and second
derivatives differ from those of p by at most eta each in absolute value. -/
def FloorFits (η : ℝ) (p y : Jet) : Prop :=
  y.val = p.val ∧ |y.first-p.first| ≤ η ∧ |y.second-p.second| ≤ η

/-- A common zero-derivative record becomes admissible near π, even at
known coupling and without any gain or clock uncertainty. Statement: for K > 0, -1 < x <= -3/13
and a floor eta >= (K + 5 K^2)(1 + x), the record ((1 - x)/8, 0, 0) fits both B and C within
the floor. Proof: B and C have value (1 - x)/8; their first derivatives K (1 - x)(1 + x)/2 and
K (1 - x)(1 + x)/4 are at most K (1 + x) since 1 - x <= 2, and their second derivatives are at
most 5 K^2 (1 + x) in absolute value because 1 - x <= 2 and the remaining factor (13x + 3
for B, x + 3 for C) has absolute value at most 10. -/
theorem floor_collision (hk : 0 < K) (lo : -1 < x) (hi : x ≤ -3/13)
    {η : ℝ} (small : (K+5*K^2)*(1+x) ≤ η) :
    ∃ y, FloorFits η (model K x B) y ∧ FloorFits η (model K x C) y := by
  -- On this range 1 + x > 0, 0 < 1 - x <= 2, and both 13x + 3 and x + 3 lie in [-10, 10].
  -- Each hypothesis below multiplies one such bound by a nonnegative factor built from K, 1 - x
  -- and 1 + x.
  have pos : 0 < 1+x := by linarith
  have neg : 0 < 1-x := by linarith
  have t : 0 ≤ K*(1+x) := by positivity
  have v : 0 ≤ K^2*(1+x) := by positivity
  have a := mul_le_mul_of_nonneg_left (show 1-x ≤ 2 by linarith) t
  have b := mul_le_mul_of_nonneg_left (show 1-x ≤ 2 by linarith) v
  have c := mul_le_mul_of_nonneg_left (show -10 ≤ 13*x+3 by linarith)
    (show 0 ≤ K^2*(1-x)*(1+x) by positivity)
  have d := mul_le_mul_of_nonneg_left (show 13*x+3 ≤ 10 by linarith)
    (show 0 ≤ K^2*(1-x)*(1+x) by positivity)
  have g := mul_le_mul_of_nonneg_left (show x+3 ≤ 10 by linarith)
    (show 0 ≤ K^2*(1-x)*(1+x) by positivity)
  have h := mul_le_mul_of_nonneg_left (show -10 ≤ x+3 by linarith)
    (show 0 ≤ K^2*(1-x)*(1+x) by positivity)
  have l : 0 < K*(1-x)*(1+x) := by positivity
  refine ⟨⟨(1-x)/8,0,0⟩,?_⟩
  -- Unfold the eight bounds (two derivatives, two states, absolute value as two inequalities);
  -- each follows linearly from the products above.
  simp only [FloorFits,model,abs_le,true_and]
  refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩ <;> linarith
end Discovery.Ring
