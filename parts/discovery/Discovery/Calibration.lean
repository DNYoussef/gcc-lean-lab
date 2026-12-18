import Discovery.Curvature
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Exact calibration theory of positive second-order jets.
A gain a and time scaling b act by the weights (a, ab, ab^2).

What is proved, in plain words. A `Jet` (from `Discovery.Curvature`) is a triple of reals
representing a signal's value, slope and second derivative at one instant; the calibration
theorems apply to triples directly. Replacing a signal Q(t) by a Q(b t), with an unknown gain
a > 0 and an unknown time scale b > 0, sends (val, first, second) to (a val, a b first,
a b^2 second) by the chain rule (`scale`).
The index val * second / first^2 does not change under either, for positive a and b
(`scale_index`).
* `orbit`: for positive jets, equal index holds exactly when one jet is a rescaling of the
  other. So the index is a complete invariant for the two nuisances.
* `fits_iff`: let eps lie in [0, 1) and put s = (1 + eps)/(1 - eps) (`stretch`). A jet y is
  explained by a model jet x when some multiplicative error f with every component in
  [1 - eps, 1 + eps] (`Box`) and some gain and time scale carry x f to y (`Fits`). For
  positive x this holds if and only if y is positive and the indices of x and y are within
  a factor s^2 of each other.
* `ambiguous_iff`: two positive model jets x, z with index x <= index z can be explained by a
  common observed jet (`Ambiguous`) if and only if index z <= s^4 index x. Equal tolerance on
  every component therefore separates models exactly when their indices differ by more than s^4.

Idea of the argument. Reduce three numbers to one: the index is invariant under the two
nuisances (`scale_index`), multiplicative under the componentwise error (`mul_index`), and a
box error can move it by at most the factor s^2 either way (`bounds`) and by any factor in
between (`realize`). Completeness of the index (`orbit`) then turns "explained by some
rescaling" into an interval condition on the index. For `ambiguous_iff` the two intervals
[index/s^2, index s^2] of x and z overlap exactly when the stated inequality holds.

Comparison with the literature. That one dimensionless combination survives rescaling is the
usual dimensional-analysis picture: the Buckingham pi theorem counts n - k dimensionless
groups for n quantities, with k the rank of the dimensional matrix; here n = 3 and k = 2,
giving one group ([WikiBuckingham2026], section Statement; scaling invariance is discussed
under Proof). The exponent matrix of `scale` has rank 2; an invariant monomial with
exponents (r, s, t) on (val, first, second) needs r + s + t = 0 and s + 2 t = 0, so the
exponents are multiples of (1, -2, 1), giving one independent dimensionless ratio,
val * second / first^2. The sources consulted did not provide the exact tolerance thresholds
(`fits_iff`, `ambiguous_iff`) with the factors s^2 and s^4. No published proof of these two
statements was read.

References
[WikiBuckingham2026] Wikipedia contributors, "Buckingham pi theorem", Wikipedia, 2026
  (secondary source, consulted for the statement and the subsection on rescaling units). -/
noncomputable section
open Real
namespace Discovery.Ring.Jet

/-- A jet is positive when its value, first derivative and second derivative are all
positive. -/
def Positive (x : Jet) := 0 < x.val ∧ 0 < x.first ∧ 0 < x.second
/-- The index val * second / first^2 of a jet; it is meaningful for nonzero slope (Lean assigns
0 when first = 0). A positive gain and a positive time scaling leave it unchanged
(`scale_index`), because the common nonzero factor a^2 b^2 cancels. -/
def index (x : Jet) : ℝ := x.val*x.second/x.first^2
/-- The action of a gain a and a time scale b: the value gains a, the first derivative a b,
the second derivative a b^2. -/
def scale (a b : ℝ) (x : Jet) : Jet := ⟨a*x.val,a*b*x.first,a*b^2*x.second⟩
/-- Componentwise product of two jets, used for a multiplicative measurement error f. -/
def mul (x f : Jet) : Jet := ⟨x.val*f.val,x.first*f.first,x.second*f.second⟩
/-- The error box: every component of f lies within eps of 1, that is in [1 - eps, 1 + eps]. -/
def Box (ε : ℝ) (f : Jet) : Prop :=
  (1-ε ≤ f.val ∧ f.val ≤ 1+ε) ∧ (1-ε ≤ f.first ∧ f.first ≤ 1+ε) ∧
    (1-ε ≤ f.second ∧ f.second ≤ 1+ε)

/-- The model jet x can be read as y: some error f in the box and some positive gain a and
time scale b give y = scale a b (x f). -/
def Fits (ε : ℝ) (x y : Jet) : Prop :=
  ∃ f : Jet, Box ε f ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ y = scale a b (mul x f)

/-- Two model jets are ambiguous at tolerance eps when one observed jet y can be explained
by both. -/
def Ambiguous (ε : ℝ) (x z : Jet) : Prop := ∃ y, Fits ε x y ∧ Fits ε z y

/-- For 0 <= eps < 1, the factor (1 + eps)/(1 - eps) is the largest ratio of two components of
a box error, attained by components 1 + eps and 1 - eps. -/
def stretch (ε : ℝ) := (1+ε)/(1-ε)

variable {x y z f : Jet} {ε : ℝ}

/-- The index of a positive jet is positive: positive numerator and a nonzero square below. -/
theorem index_pos (h : Positive x) : 0 < index x :=
  div_pos (mul_pos h.1 h.2.2) (pow_pos h.2.1 _)

/-- The index is invariant under rescaling by a positive gain and a positive time scale:
(a val)(a b^2 second) / (a b first)^2 = (a^2 b^2 val second)/(a^2 b^2 first^2). -/
theorem scale_index (x : Jet) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    index (scale a b x) = index x := by
  -- Collect the numerator as a^2 b^2 (val * second); the denominator is a^2 b^2 first^2.
  simp only [index,scale,mul_pow]
  rw [show a*x.val*(a*b^2*x.second) = a^2*b^2*(x.val*x.second) by ring]
  -- Cancel the common nonzero factor a^2 b^2.
  exact mul_div_mul_left _ _ (by positivity)

/-- The index is multiplicative: index (x f) = index x * index f, since each component is a
product and the index is a ratio of products of components. -/
theorem mul_index (x f : Jet) : index (mul x f) = index x * index f := by
  simp only [index,mul,mul_pow,div_mul_div_comm]
  congr 1
  ring

/-- Equality of the dimensionless invariant is complete for both nuisances. For positive jets
x and y: index x = index y if and only if y = scale a b x for some a, b > 0. Forward, take the
gain a = y.val / x.val and the time scale b = y.first x.val / (y.val x.first), so that the first
two components match by construction; the third matches exactly because the indices agree.
Backward is `scale_index`. -/
theorem orbit (hx : Positive x) (hy : Positive y) :
    index x = index y ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ y = scale a b x := by
  constructor
  · intro h
    obtain ⟨u,v,w⟩ := hx
    obtain ⟨p,q,r⟩ := hy
    -- Clearing the two positive squared denominators gives
    -- x.val * x.second * y.first^2 = y.val * y.second * x.first^2 (the equation e).
    have e := (div_eq_div_iff (pow_pos v 2).ne' (pow_pos q 2).ne').mp h
    -- The gain and time scale named above are positive because all components are.
    refine ⟨y.val/x.val,y.first*x.val/(y.val*x.first),by positivity,by positivity,?_⟩
    -- Check the three components after clearing denominators: each is closed by `ring1`, or
    -- by `linear_combination` using the cross-multiplied index equation e.
    ext <;> simp only [scale] <;> field_simp <;> first | ring1 | linear_combination -e
  · rintro ⟨a,b,ha,hb,rfl⟩
    exact (scale_index x ha hb).symm

/-- The stretch factor is at least 1 for 0 <= eps < 1, since 1 + eps >= 1 - eps > 0. -/
theorem stretch_ge (he : 0 ≤ ε) (lt : ε < 1) : 1 ≤ stretch ε := by
  rw [stretch,le_div_iff₀ (sub_pos.mpr lt)]
  linarith

/-- Every jet in an error box with eps < 1 is positive: each component is at least
1 - eps > 0. -/
private theorem box_pos (lt : ε < 1) (h : Box ε f) : Positive f :=
  ⟨(sub_pos.mpr lt).trans_le h.1.1,(sub_pos.mpr lt).trans_le h.2.1.1,
    (sub_pos.mpr lt).trans_le h.2.2.1⟩

/-- A box error moves the index by at most the factor s^2 = stretch^2 in either direction:
index f <= s^2 and 1 <= s^2 index f. The index is val * second / first^2; its numerator is at
most (1 + eps)^2 and its denominator at least (1 - eps)^2 for the upper bound, and the reverse
for the lower bound. -/
private theorem bounds (he : 0 ≤ ε) (lt : ε < 1) (h : Box ε f) :
    index f ≤ stretch ε ^ 2 ∧ 1 ≤ stretch ε ^ 2 * index f := by
  obtain ⟨a,b,c⟩ := box_pos lt h
  have l := sub_pos.mpr lt
  have u : 0 < 1+ε := by linarith
  have upper := mul_le_mul h.1.2 h.2.2.2 c.le u.le
  have lower := mul_le_mul h.1.1 h.2.2.1 l.le a.le
  -- Rewrite s^2 as (1 + eps)^2 / (1 - eps)^2 and clear the positive denominators.
  unfold stretch index
  rw [div_pow]
  constructor
  -- Upper bound: numerator <= (1+eps)^2, and first^2 >= (1-eps)^2 since first >= 1 - eps > 0.
  · rw [div_le_div_iff₀ (pow_pos b _) (pow_pos l _)]
    rw [← sq] at upper
    exact mul_le_mul upper (pow_le_pow_left₀ l.le h.2.1.1 2) (sq_nonneg _) (sq_nonneg _)
  -- Lower bound: numerator >= (1-eps)^2, and first^2 <= (1+eps)^2 since first <= 1 + eps.
  · rw [div_mul_div_comm,le_div_iff₀ (by positivity),one_mul,mul_comm ((1+ε)^2)]
    rw [← sq] at lower
    exact mul_le_mul lower (pow_le_pow_left₀ b.le h.2.1.2 2) (sq_nonneg _) (mul_pos a c).le

/-- Every ratio in the allowed range is realized by a box error. If 1/s <= v <= s then some f
in the box has index f = v^2. For v >= 1 take f = (v(1 - eps), 1 - eps, v(1 - eps)); for
v < 1 take f = (v(1 + eps), 1 + eps, v(1 + eps)). The index is v^2 in both cases, and the
components stay in [1 - eps, 1 + eps] exactly because 1/s <= v <= s. -/
private theorem realize {v : ℝ} (he : 0 ≤ ε) (lt : ε < 1)
    (lo : 1 ≤ stretch ε * v) (hi : v ≤ stretch ε) :
    ∃ f : Jet, Box ε f ∧ index f = v^2 := by
  have l := sub_pos.mpr lt
  have u : 0 < 1+ε := by linarith
  -- Clear the denominator 1 - eps > 0 in the two range hypotheses v <= s and 1 <= s v.
  unfold stretch at *
  rw [le_div_iff₀ l] at hi
  rw [div_mul_eq_mul_div,le_div_iff₀ l] at lo
  -- Case v >= 1: shrink toward 1 - eps. Then v(1-eps) >= 1 - eps and v(1-eps) <= 1 + eps.
  by_cases h : 1 ≤ v
  · have a := mul_le_mul_of_nonneg_right h l.le
    refine ⟨⟨v*(1-ε),1-ε,v*(1-ε)⟩,?_,?_⟩
    · simp only [Box]; constructor
      · exact ⟨by linarith,hi⟩
      · exact ⟨⟨le_rfl,by linarith⟩,⟨by linarith,hi⟩⟩
    · simp only [index]; field_simp
  -- Case v < 1: stretch toward 1 + eps. Then v(1+eps) <= 1 + eps and v(1+eps) >= 1 - eps.
  · have a := mul_le_mul_of_nonneg_right (le_of_not_ge h) u.le
    refine ⟨⟨v*(1+ε),1+ε,v*(1+ε)⟩,?_,?_⟩
    · simp only [Box]; constructor
      · exact ⟨by linarith,by linarith⟩
      · exact ⟨⟨by linarith,le_rfl⟩,⟨by linarith,by linarith⟩⟩
    · simp only [index]; field_simp

/-- Explanation up to gain, time scale and a box error is an index condition. For
0 <= eps < 1 and a positive jet x: Fits eps x y holds if and only if y is positive,
index y <= s^2 index x and index x <= s^2 index y, where s = (1 + eps)/(1 - eps). -/
theorem fits_iff (he : 0 ≤ ε) (lt : ε < 1) (hx : Positive x) :
    Fits ε x y ↔ Positive y ∧ index y ≤ stretch ε ^ 2 * index x ∧
      index x ≤ stretch ε ^ 2 * index y := by
  have xp := index_pos hx
  constructor
  -- Forward. y = scale a b (x f): positive as a product of positives; its index is
  -- index x * index f (`scale_index`, `mul_index`); and index f lies in [1/s^2, s^2] (`bounds`).
  · rintro ⟨f,hf,a,b,ha,hb,rfl⟩
    obtain ⟨u,v,w⟩ := box_pos lt hf
    obtain ⟨i,j,k⟩ := hx
    obtain ⟨p,q⟩ := bounds he lt hf
    -- Both index inequalities now follow by multiplying the bounds on index f by index x > 0.
    rw [scale_index _ ha hb,mul_index]
    refine ⟨by simp only [Positive,scale,mul]; exact ⟨by positivity,by positivity,by positivity⟩,
      ?_,?_⟩
    · rw [mul_comm (index x)]
      exact mul_le_mul_of_nonneg_right p xp.le
    · convert mul_le_mul_of_nonneg_right q xp.le using 1 <;> ring
  -- Backward. Let v = sqrt (index y / index x). The two index inequalities say 1/s <= v <= s.
  -- `realize` gives an error f with index f = v^2 = index y / index x, so index (x f) = index y,
  -- and `orbit` supplies the gain and time scale.
  · rintro ⟨hy,hi,lo⟩
    have yp := index_pos hy
    have rp := one_pos.trans_le (stretch_ge he lt)
    let v := √(index y/index x)
    have vp : 0 < v := sqrt_pos.2 (div_pos yp xp)
    have vv : v^2 = index y/index x := sq_sqrt (div_pos yp xp).le
    -- v <= s: from v^2 = index y / index x <= s^2 and positivity.
    have top : v ≤ stretch ε := by
      have b : v^2 ≤ stretch ε ^ 2 := vv.le.trans ((div_le_iff₀ xp).mpr hi)
      nlinarith
    -- 1 <= s v: from (s v)^2 = s^2 index y / index x >= 1, by the other index inequality.
    have bot : 1 ≤ stretch ε * v := by
      have b : 1 ≤ (stretch ε * v)^2 := by
        rw [mul_pow,vv,← mul_div_assoc,le_div_iff₀ xp,one_mul]
        exact lo
      nlinarith [mul_pos rp vp]
    obtain ⟨f,hf,eq⟩ := realize he lt bot top
    obtain ⟨u,w,k⟩ := box_pos lt hf
    have pos : Positive (mul x f) := ⟨mul_pos hx.1 u,mul_pos hx.2.1 w,mul_pos hx.2.2 k⟩
    refine ⟨f,hf,(orbit pos hy).mp ?_⟩
    rw [mul_index,eq,vv,mul_div_cancel₀ _ xp.ne']

/-- With the smaller index first, overlap includes the exact boundary. For 0 <= eps < 1,
positive x, z with index x <= index z: Ambiguous eps x z holds if and only if
index z <= s^4 index x. A common explanation y must have index within s^2 of both, and
the two intervals meet exactly when the larger index is at most s^4 times the smaller. -/
theorem ambiguous_iff (he : 0 ≤ ε) (lt : ε < 1) (hx : Positive x) (hz : Positive z)
    (order : index x ≤ index z) :
    Ambiguous ε x z ↔ index z ≤ stretch ε ^ 4 * index x := by
  have s := stretch_ge he lt
  have q := pow_le_pow_left₀ (zero_le_one : (0:ℝ) ≤ 1) s 2
  rw [one_pow] at q
  have a := index_pos hx
  have r := sq_nonneg (stretch ε)
  -- s^4 = s^2 * s^2, to chain two applications of `fits_iff`.
  have eq : stretch ε ^ 4 * index x = stretch ε ^ 2 * (stretch ε ^ 2 * index x) := by ring
  constructor
  -- Forward: index z <= s^2 index y <= s^2 (s^2 index x), using the two fits.
  · rintro ⟨y,h,k⟩
    have p := (fits_iff he lt hx).mp h
    have m := (fits_iff he lt hz).mp k
    rw [eq]
    exact m.2.2.trans (mul_le_mul_of_nonneg_left p.2.1 r)
  -- Backward: take the observed jet y = (s^2 index x, 1, 1), whose index is s^2 index x.
  -- It fits x (the index is exactly s^2 index x, and index x <= s^2 index y as s >= 1) and
  -- fits z (index z <= s^2 index y is the hypothesis; index y <= s^2 index z as index x <= index z).
  · intro h
    let y : Jet := ⟨stretch ε ^ 2 * index x,1,1⟩
    have yp : Positive y := ⟨mul_pos (one_pos.trans_le q) a,one_pos,one_pos⟩
    have iy : index y = stretch ε ^ 2 * index x := by simp [index,y]
    rw [eq,← iy] at h
    refine ⟨y,(fits_iff he lt hx).mpr ⟨yp,iy.le,order.trans h⟩,
      (fits_iff he lt hz).mpr ⟨yp,iy.le.trans (mul_le_mul_of_nonneg_left order r),h⟩⟩
end Discovery.Ring.Jet
