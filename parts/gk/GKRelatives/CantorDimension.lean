import GrossmanKatz
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Critical Hausdorff measure of the middle-thirds Cantor set

The upper estimate uses finite covers indexed by words in two symbols.
For the lower estimate a surjection onto the unit interval with the usual
staircase modulus suffices. The map and these two properties are explicit
arguments, so this proof can be used with any construction of the staircase.

Given a monotone map taking C onto [0,1], the splitting property of C
and the two exact scaling equations, the final section
sharpens the Hölder constant to one. In mathlib's diameter convention the
critical Hausdorff measure of the Cantor set is then exactly one.

What is proved, in plain words. Let `s = log 2 / log 3` (`triadicExponent`) and let
mu_s be Mathlib's `s`-dimensional Hausdorff measure, which sums `diam(U)^s` over
covers with no normalising constant. Then `mu_s(C) <= 1` for the Cantor set `C`
(unconditionally), `1 <= 2 mu_s(C)` and hence `dimH C = log 2 / log 3` (given any
surjection onto [0,1] with the modulus estimate, as hypotheses), and finally
`mu_s(C) = 1` under the sharp estimate hypotheses. Each point of C must be t/3 or (2+t)/3
for some t in C. The monotone map takes C onto [0,1] and satisfies the left scaling equation
for x <= 1 and the right one for x >= 0.

Idea of the argument. Upper bound: at stage `n` the Cantor set sits inside `2^n`
closed intervals of length `3^(-n)`, and `2^n * (3^(-n))^s = 1` because `3^s = 2`;
the mesh tends to zero, so the measure is at most 1. Lower bound: a map that sends
`C` onto [0,1] and moves points at distance below `3^(-n)` by at most `2^(-n)` is
Holder of exponent `s` with constant 2. The one-dimensional Hausdorff measure of
the image is at most twice `mu_s(C)`. Since [0,1] has length one, this gives
`mu_s(C) >= 1/2 > 0`. Together
with finiteness this gives the dimension (the measure is positive and finite at
exactly one exponent). Sharp constant: the scaling equations `f(x/3) = f(x)/2` and
`f((2+x)/3) = (1+f(x))/2` plus the elementary inequality `1 + u^s <= (2+u)^s` on
[0,1] give an induction on depth. For x <= y in C, `f(y) - f(x) <= (y-x)^s + 2^(-n)`
for every n. Letting n tend to infinity gives constant one, hence `mu_s(C) >= 1`.

Comparison. Proposition 3.10 of [Rossini2023] states both the dimension and
the exact critical measure of the middle-thirds set. The upper estimate there
uses the same level covers. For the lower estimate Rossini considers finite
interval covers. Here the lower estimate follows from the image of the set
under a staircase map whose properties are explicit hypotheses.

For the intermediate bound of one half, [Falconer2003] uses the mass
distribution principle (4.2). A small set meets at most one basic interval
at the chosen scale, which bounds its mass by twice its diameter to the
critical power. Here the factor two comes from the modulus of a surjective
staircase, supplied as a hypothesis in `triadicMeasure_lower`.

References
* [Falconer2003] K. Falconer, "Fractal Geometry: Mathematical Foundations and Applications",
  second edition, Wiley, 2003, isbn:0470848618. See the Cantor estimate after Principle 4.2.
* [Rossini2023] T. Rossini, "An Introduction to Hausdorff and Box Counting Dimension",
  University of Chicago REU (2023), Proposition 3.10, pp. 9-10.
-/

noncomputable section
open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory MeasureTheory.Measure Set Filter
namespace GK.Fractal

/-- The exponent at which the cost of a two-branch triadic cover stays constant. -/
def triadicExponent : ℝ≥0 :=
  ⟨Real.log 2 / Real.log 3, (div_pos (Real.log_pos (by norm_num : (1:ℝ) < 2))
    (Real.log_pos (by norm_num : (1:ℝ) < 3))).le⟩

/-- The critical exponent is positive: it is a quotient of two positive logarithms. -/
theorem triadicExponent_pos : 0 < triadicExponent :=
  div_pos (Real.log_pos (by norm_num : (1:ℝ) < 2)) (Real.log_pos (by norm_num : (1:ℝ) < 3))

/-- Unfolding the exponent as a real number: it is `log 2 / log 3`, by definition. -/
@[simp] theorem triadicExponent_coe :
    (triadicExponent : ℝ) = Real.log 2 / Real.log 3 := rfl

/-- The exponent is below one because `0 < log 2 < log 3`. -/
theorem triadicExponent_lt_one : triadicExponent < 1 := by
  -- unfold the exponent, then clear the positive denominator `log 3`; what remains is `log 2 < log 3`
  change Real.log 2 / Real.log 3 < 1
  rw [div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 3)), one_mul]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- `3^s = 2` for the critical exponent `s`: `3^s = exp (s log 3) = exp (log 2) = 2`. -/
theorem triadicExp3 : (3 : ℝ)^(triadicExponent : ℝ) = 2 := by
  -- write `3^s` as `exp (log 3 * s)`, cancel `log 3` against the denominator of `s`,
  -- and use `exp (log 2) = 2`
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3), triadicExponent_coe,
    mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 3)).ne',
    Real.exp_log (by norm_num : (0:ℝ) < 2)]

/-- Raising the cylinder diameter to the critical exponent gives its dyadic weight.
This is `(3^(-n))^s = (3^s)^(-n) = 2^(-n)`, using `3^s = 2`. -/
theorem triadicCost (n : ℕ) :
    ((1/3 : ℝ)^n)^(triadicExponent : ℝ) = (1/2 : ℝ)^n := by
  -- exchange the two exponents: `(3^(-n))^s = (3^(-1))^(n s) = ((1/3)^s)^n`, then `(1/3)^s = 1/3^s = 1/2`
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/3), mul_comm,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/3), one_div, Real.inv_rpow (by norm_num), triadicExp3,
    one_div]

/-- The left endpoint specified by a word of length `n`.
A word is a string of bits, read from the first to the last; bit `true` means the ternary digit 2
and `false` means the digit 0. The first digit is the most significant, so the endpoint is
`(first digit + endpoint of the rest) / 3`. -/
def triadicLeft : (n : ℕ) → (Fin n → Bool) → ℝ
  | 0, _ => 0
  | n + 1, w => ((if w 0 then 2 else 0) + triadicLeft n (Fin.tail w)) / 3

/-- The closed interval of length `3^(-n)` starting at the left endpoint of the word.
These `2^n` intervals are the stage-`n` pieces of the Cantor construction. -/
def triadicCover (n : ℕ) (w : Fin n → Bool) : Set ℝ :=
  Icc (triadicLeft n w) (triadicLeft n w + (1/3 : ℝ)^n)

/-- The stage-`n` pre-Cantor set is covered by the `2^n` word intervals. Induction on `n`: the
stage `n+1` set is the union of the images of stage `n` under `t -> t/3` and `t -> (2+t)/3`,
and these maps prepend the digit 0 or 2 to a word. -/
theorem triadicCover_pre (n : ℕ) : preCantorSet n ⊆ ⋃ w, triadicCover n w := by
  -- induction on the stage; the base is the unit interval, the step uses the two contractions
  induction n with
  | zero =>
    -- stage 0: the empty word's interval is [0,1] itself
    intro x hx
    exact mem_iUnion.mpr ⟨fun _ => false, by simpa [triadicCover,triadicLeft] using hx⟩
  | succ n ih =>
    intro x hx
    -- stage `n+1`: a point is `y/3` or `(2+y)/3` with `y` in stage `n`
    rw [preCantorSet_succ] at hx
    rcases hx with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
    -- by induction `y` lies in the interval of some word `w`; the point `y/3` lies in the interval of
    -- the word `false :: w`. Its left endpoint is divided by 3, and the new digit adds no offset.
    -- The linear inequalities `left <= y/3 <= left + 3^(-(n+1))` follow from those for `y`.
    · obtain ⟨w,hw⟩ := mem_iUnion.mp (ih hy)
      refine mem_iUnion.mpr ⟨Fin.cons false w, ?_⟩
      simp only [triadicCover, mem_Icc, triadicLeft, Fin.cons_zero, Fin.tail_cons,
        Bool.false_eq_true, if_false, pow_succ] at hw ⊢
      constructor <;> linarith [hw.1, hw.2]
    -- same for `(2+y)/3` and the word `true :: w`: the digit 2 adds `2/3` to the left end
    · obtain ⟨w,hw⟩ := mem_iUnion.mp (ih hy)
      refine mem_iUnion.mpr ⟨Fin.cons true w, ?_⟩
      simp only [triadicCover, mem_Icc, triadicLeft, Fin.cons_zero, Fin.tail_cons,
        if_true, pow_succ] at hw ⊢
      constructor <;> linarith [hw.1, hw.2]

/-- The Cantor set lies in the stage-`n` pre-Cantor set (an intersection), hence in the cover. -/
theorem triadicCover_all (n : ℕ) : cantorSet ⊆ ⋃ w, triadicCover n w :=
  (iInter_subset preCantorSet n).trans (triadicCover_pre n)

/-- Each word interval is a closed interval, so its diameter is its length `3^(-n)`. -/
theorem triadicCover_diam (n : ℕ) (w : Fin n → Bool) :
    EMetric.diam (triadicCover n w) = ENNReal.ofReal ((1/3 : ℝ)^n) := by
  change Metric.ediam (triadicCover n w) = _
  simp [triadicCover, Real.ediam_Icc]

/-- The covering sum at stage `n` is exactly one: there are `2^n` words, each contributing
`(3^(-n))^s = 2^(-n)`. This is why `s` is the critical exponent. -/
theorem triadicCover_cost (n : ℕ) :
    (∑ w, EMetric.diam (triadicCover n w) ^ (triadicExponent : ℝ)) = 1 := by
  -- every word has the same diameter, so the sum is (number of words `2^n`) times `(3^(-n))^s = 2^(-n)`
  simp only [triadicCover_diam, ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ (1/3 : ℝ)^n)
    triadicExponent.coe_nonneg, triadicCost, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  -- `2^n * (1/2)^n = 1`, then move this identity from reals to extended nonnegative reals
  have he : (2:ℝ)^n * (1/2:ℝ)^n = 1 := by rw [← mul_pow]; norm_num
  simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^n),
    ENNReal.ofReal_pow (by norm_num : 0 ≤ (2:ℝ)), ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
    using congrArg ENNReal.ofReal he

/-- Each stage costs one at the critical exponent and the mesh tends to zero.
So the `s`-dimensional Hausdorff measure of the Cantor set is at most 1: the measure is bounded by the
liminf of the covering sums, which are all equal to 1. -/
theorem triadicMeasure_le : μH[triadicExponent] cantorSet ≤ 1 := by
  -- the mesh `3^(-n)` tends to 0 (a geometric sequence with ratio below 1)
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal ((1/3 : ℝ)^n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/3 : ℝ)) (by norm_num))
  -- Mathlib's `hausdorffMeasure_le_liminf_sum`: covers of vanishing mesh bound the measure by the liminf
  -- of their cost sums; here the covers are the word intervals, and they cover by `triadicCover_all`
  have h := hausdorffMeasure_le_liminf_sum (ι := fun n => Fin n → Bool)
    triadicExponent cantorSet _ ht triadicCover
    (Eventually.of_forall fun n w => (triadicCover_diam n w).le)
    (Eventually.of_forall triadicCover_all)
  -- every cost sum equals 1, so the liminf is 1
  have hc : ∀ n, (∑ w, Metric.ediam (triadicCover n w) ^ (triadicExponent : ℝ)) = 1 :=
    triadicCover_cost
  simpa only [hc, liminf_const] using h

/-- The critical measure of the Cantor set is finite, since it is at most one. -/
theorem triadicMeasure_lt_top : μH[triadicExponent] cantorSet < ∞ :=
  triadicMeasure_le.trans_lt ENNReal.one_lt_top

section DiscreteEstimate

variable (s : ℝ → ℝ)
  (hsur : s '' cantorSet = Icc (0 : ℝ) 1)
  (hmod : ∀ (n : ℕ) (x : ℝ), x ∈ cantorSet → ∀ (y : ℝ), y ∈ cantorSet →
    |x - y| < (1/3 : ℝ)^n → |s x - s y| ≤ (1/2 : ℝ)^n)
include hsur hmod

/-- Pass from the discrete scale estimate to a Hölder inequality at every distance. -/
theorem triadicDist (x : ℝ) (hx : x ∈ cantorSet) (y : ℝ) (hy : y ∈ cantorSet) :
    |s x - s y| ≤ 2 * |x - y|^(triadicExponent : ℝ) := by
  -- if `x = y` both sides vanish
  -- Write d = log 2 / log 3. We prove `|s x - s y| <= 2 |x-y|^d`. Take the least n with
  -- `3^(-n) <= |x-y|`. If `n = 0` the right side is at least 2, while `s x` and `s y` lie in [0,1].
  -- Otherwise `|x-y| < 3^(-(n-1))`, so the hypothesis gives variation at most `2^(-(n-1))`, which equals
  -- `2 * (3^(-n))^d` and so is at most `2 |x-y|^d`.
  rcases eq_or_ne x y with rfl | hne
  · simp only [sub_self, abs_zero]
    positivity
  -- if `x <> y`, some power `3^(-n)` is at most `|x-y|` (powers of 1/3 tend to 0); take the least such `n`
  have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hex : ∃ n : ℕ, (1/3 : ℝ)^n ≤ |x - y| := by
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1/3:ℝ) < 1)
    exact ⟨n, hn.le⟩
  have hn := Nat.find_spec hex
  cases he : Nat.find hex with
  -- `n = 0`: then `|x-y| >= 1`, so `|x-y|^d >= 1` and the bound `2 |x-y|^d >= 2` beats the
  -- trivial estimate `|s x - s y| <= 1` (both values lie in [0,1])
  | zero =>
    rw [he, pow_zero] at hn
    have hs : ∀ z ∈ cantorSet, s z ∈ Icc (0 : ℝ) 1 := by
      rw [← hsur]
      exact fun z hz => mem_image_of_mem s hz
    have hxy : |s x - s y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(hs x hx).1, (hs x hx).2, (hs y hy).1, (hs y hy).2]
    linarith [Real.one_le_rpow hn triadicExponent.coe_nonneg]
  -- `n+1`: by minimality `|x-y| < 3^(-n)`, so the hypothesis gives `|s x - s y| <= 2^(-n)`; and
  -- `3^(-(n+1)) <= |x-y|` raised to the power `d` gives `2^(-(n+1)) <= |x-y|^d`, so `2^(-n) <= 2 |x-y|^d`
  | succ n =>
    have hl := lt_of_not_ge (Nat.find_min hex (show n < Nat.find hex by rw [he]; exact n.lt_succ_self))
    rw [he] at hn
    have h := Real.rpow_le_rpow (by positivity) hn triadicExponent.coe_nonneg
    rw [triadicCost, pow_succ] at h
    linarith [hmod n x hx y hy hl]

/-- Under the two hypotheses, the map `s` is Holder of exponent `triadicExponent` with constant 2 on
the Cantor set. This is `triadicDist` restated in Mathlib's extended-distance form. -/
theorem triadicHolder : HolderOnWith 2 triadicExponent s cantorSet := by
  -- translate the real inequality `|s x - s y| <= 2 |x-y|^d` into extended distances
  intro x hx y hy
  have h := ENNReal.ofReal_le_ofReal (triadicDist s hsur hmod x hx y hy)
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ENNReal.coe_ofNat,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) triadicExponent.coe_nonneg]
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] using h

/-- Under `hsur` and `hmod`, s maps C onto the unit interval with Holder constant 2
and exponent d = log 2 / log 3. Thus `1 = mu_1 (s '' C) <= 2 * mu_d C`. -/
theorem triadicMeasure_lower : 1 ≤ 2 * μH[triadicExponent] cantorSet := by
  -- Apply the Holder image bound in dimension one with exponent d and constant 2.
  have h := (triadicHolder s hsur hmod).hausdorffMeasure_image_le triadicExponent_pos
    (by norm_num : (0:ℝ) ≤ 1)
  -- the image is [0,1], whose 1-dimensional Hausdorff measure is its length, 1
  rw [hsur, hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    ENNReal.rpow_one, mul_one, ENNReal.coe_ofNat] at h
  exact h

/-- Under `hsur` and `hmod`, the lower estimate forces positive critical measure. -/
theorem triadicMeasure_pos : 0 < μH[triadicExponent] cantorSet := by
  refine pos_iff_ne_zero.mpr fun he => ?_
  -- if the measure were 0 the lower estimate would read `1 <= 0`
  have h := triadicMeasure_lower s hsur hmod
  rw [he, mul_zero] at h
  exact (not_le_of_gt zero_lt_one) h

/-- Assume s maps C onto [0,1] and that at every level n the images of points of C less than
3^(-n) apart are at most 2^(-n) apart. The critical measure is then positive and finite,
so the dimension equals the critical exponent. -/
theorem triadicDim : dimH cantorSet = (triadicExponent : ℝ≥0∞) :=
  dimH_of_hausdorffMeasure_ne_zero_ne_top (triadicMeasure_pos s hsur hmod).ne'
    triadicMeasure_lt_top.ne

/-- The dimension formula under `hsur` and `hmod`, with the logarithms displayed. -/
theorem triadicDim_log : dimH cantorSet = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  rw [triadicDim s hsur hmod, ← triadicExponent_coe, ENNReal.ofReal_coe_nnreal]

end DiscreteEstimate

section Sharp

/-- Across the middle-third gap, the gain in the power of distance covers
the jump in the binary address. -/
private theorem triadicGap {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    1 + u^(triadicExponent : ℝ) ≤ (2+u)^(triadicExponent : ℝ) := by
  -- put `p = s` with `0 <= p <= 1`; the claim says `(2+u)^p - u^p >= 1 = 3^p - 1^p`, i.e. the function
  -- `t -> (2+t)^p - t^p` is decreasing on [0,1], so its value at `u` is at least its value at 1
  let p := (triadicExponent : ℝ)
  have hp : 0 ≤ p := triadicExponent.coe_nonneg
  have hp' : p ≤ 1 := triadicExponent_lt_one.le
  let f := fun t : ℝ => (2+t)^p - t^p
  have han : AntitoneOn f (Icc (0 : ℝ) 1) := by
    -- a function with nonpositive derivative inside an interval is decreasing (mean value theorem)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (f' := fun t => 1*p*(2+t)^(p-1) - 1*p*t^(p-1)) ?_ ?_ ?_
    -- continuity of `(2+t)^p - t^p` (powers with exponent `p >= 0` are continuous)
    · exact (((continuous_const.add continuous_id').rpow_const (fun _ => Or.inr hp)).sub
        (continuous_id'.rpow_const (fun _ => Or.inr hp))).continuousOn
    -- derivative of `(2+t)^p - t^p` is `p (2+t)^(p-1) - p t^(p-1)` on the open interval (0,1)
    · intro x hx
      rw [interior_Icc] at hx
      exact ((((hasDerivAt_id' x).const_add 2).rpow_const
        (Or.inl (by dsimp; linarith [hx.1]))).sub
        ((hasDerivAt_id' x).rpow_const (Or.inl hx.1.ne'))).hasDerivWithinAt
    -- the derivative is `<= 0`: the exponent `p-1` is nonpositive and `t < 2+t`, so `(2+t)^(p-1) <= t^(p-1)`
    · intro x hx
      rw [interior_Icc] at hx
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hx.1 (by linarith) (sub_nonpos.mpr hp')) (by positivity))
  -- compare the values at `u` and at 1: `f 1 <= f u`; at 1 we have `3^p - 1 = 2 - 1 = 1`
  have hh := han hu (right_mem_Icc.mpr zero_le_one) hu.2
  dsimp only [f,p] at hh
  rw [show (2 : ℝ) + 1 = 3 by norm_num, triadicExp3, Real.one_rpow] at hh
  -- `3^p - 1 <= (2+u)^p - u^p` rearranged is the claim
  linarith

/-- Dividing the argument by 3 divides the critical power by `3^s = 2`. -/
private theorem triadicRescale {u : ℝ} (hu : 0 ≤ u) :
    (u/3)^(triadicExponent : ℝ) = u^(triadicExponent : ℝ) / 2 := by
  -- `(u/3)^s = u^s / 3^s`, and `3^s = 2`
  rw [Real.div_rpow hu (by norm_num), triadicExp3]

variable (f : ℝ → ℝ) (hs : f '' cantorSet = Icc (0 : ℝ) 1)
  (hm : Monotone f)
  (split : ∀ {x : ℝ}, x ∈ cantorSet →
    (∃ t ∈ cantorSet, x = t/3) ∨ (∃ t ∈ cantorSet, x = (2+t)/3))
  (left : ∀ {x : ℝ}, x ≤ 1 → f (x/3) = f x / 2)
  (right : ∀ {x : ℝ}, 0 ≤ x → f ((2+x)/3) = (1+f x)/2)
include hs hm split left right

/-- The scaling identities halve the error in the Hölder bound at each step. -/
private theorem triadicError (n : ℕ) (x : ℝ) (hx : x ∈ cantorSet) (y : ℝ)
    (hy : y ∈ cantorSet) (hxy : x ≤ y) :
    f y - f x ≤ (y-x)^(triadicExponent : ℝ) + (1/2 : ℝ)^n := by
  -- induction on the depth `n`, for all pairs `x <= y` of Cantor points. Each step peels off the first
  -- ternary digit of both points (`split`) and applies the scaling equations, which halve the error.
  -- Statement: for Cantor points `x <= y` and every `n`, `f y - f x <= (y-x)^s + 2^(-n)`.
  induction n generalizing x y with
  | zero =>
    -- depth 0: `f` maps the Cantor set into [0,1], so `f y - f x <= 1 = 2^0` and the power is `>= 0`
    have hf : ∀ z ∈ cantorSet, f z ∈ Icc (0:ℝ) 1 := by
      rw [← hs]
      exact fun z hz => mem_image_of_mem f hz
    rw [pow_zero]
    linarith [(hf x hx).1, (hf y hy).2, Real.rpow_nonneg (sub_nonneg.mpr hxy) (triadicExponent : ℝ)]
  | succ n ih =>
    -- depth `n+1`: error budget `2^(-(n+1)) = 2^(-n) / 2`; cases by the first digit of `x` and of `y`
    rw [pow_succ]
    rcases split hx with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩ <;>
      rcases split hy with ⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩ <;>
      obtain ⟨ha0,ha1⟩ := cantorSet_subset_unitInterval ha <;>
      obtain ⟨hb0,hb1⟩ := cantorSet_subset_unitInterval hb
    -- both points in the left third, `x = a/3`, `y = b/3`: then `f y - f x = (f b - f a)/2` and
    -- `(y-x)^s = (b-a)^s / 2`, so the bound for `a, b` (depth `n`) halves
    · have hab : a ≤ b := by linarith
      rw [left hb1, left ha1, show b/3 - a/3 = (b-a)/3 by ring, triadicRescale (sub_nonneg.mpr hab)]
      linarith [ih a ha b hb hab]
    -- `x = a/3` on the left, `y = (2+b)/3` on the right: `f y - f x = (1 + f b - f a)/2` and
    -- `y - x = (2 + (b-a))/3`, so `(y-x)^s = (2+(b-a))^s / 2`
    · have ht : 1 ≤ 2 + (b-a) := by linarith
      rw [right hb0, left ha1, show (2+b)/3 - a/3 = (2 + (b-a))/3 by ring,
        triadicRescale (by linarith : 0 ≤ 2 + (b-a))]
      -- if `a <= b`: the depth-`n` bound `f b - f a <= (b-a)^s + 2^(-n)` plus the gap inequality
      -- `1 + (b-a)^s <= (2+(b-a))^s` gives the claim; if `b < a`: monotonicity gives
      -- `f b <= f a`, so the left side is at most 1/2, while `(2+(b-a))^s >= 1`
      -- because `2+(b-a) >= 1`
      rcases le_total a b with hab | hba
      · linarith [ih a ha b hb hab, triadicGap (show b-a ∈ Icc (0:ℝ) 1 from
          ⟨sub_nonneg.mpr hab, by linarith⟩)]
      · linarith [hm hba, Real.one_le_rpow ht triadicExponent.coe_nonneg,
          (by positivity : 0 ≤ (1/2 : ℝ)^n)]
    -- `x` on the right and `y` on the left contradicts `x <= y`: the right third starts at 2/3
    -- and the left third ends at 1/3
    · linarith
    -- both in the right third: the common offset cancels exactly as in the left-left case
    · have hab : a ≤ b := by linarith
      rw [right hb0, right ha0, show (2+b)/3 - (2+a)/3 = (b-a)/3 by ring,
        triadicRescale (sub_nonneg.mpr hab)]
      linarith [ih a ha b hb hab]

/-- Assume C splits into its two scaled copies, f is monotone with image [0,1] on C and
the left and right scaling identities hold for x <= 1 and x >= 0 respectively. Then f has
Holder constant one on C. -/
theorem triadicSharpHolder : HolderOnWith 1 triadicExponent f cantorSet := by
  -- for `x <= y` the error bound holds for every `n`; as `n` grows the extra term `2^(-n)` tends to 0, so
  -- `f y - f x <= (y-x)^s` (a limit of non-strict inequalities stays non-strict)
  -- Apply the error estimate using the given splitting, range, monotonicity and scaling hypotheses.
  -- The constant cannot be smaller than one, since `f 1 - f 0 = 1 = (1-0)^s`.
  have hd : ∀ x ∈ cantorSet, ∀ y ∈ cantorSet, x ≤ y →
      |f x - f y| ≤ |x - y|^(triadicExponent : ℝ) := by
    intro x hx y hy hxy
    -- `f` is monotone, so the absolute values are just the differences `f y - f x` and `y - x`
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hm hxy)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    let z := (y-x)^(triadicExponent : ℝ)
    have ht : Tendsto (fun n : ℕ => z + (1/2 : ℝ)^n) atTop (𝓝 z) := by
      simpa using (tendsto_const_nhds (x := z) (f := (atTop : Filter ℕ))).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num))
    exact ge_of_tendsto' ht (fun n => triadicError f hs hm split left right n x hx y hy hxy)
  -- constant one means `|f x - f y| <= |x-y|^s`; the case `x <= y` is `hd`, the case `y <= x` is symmetric
  intro x hx y hy
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ENNReal.coe_one, one_mul,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) triadicExponent.coe_nonneg]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total x y with h | h
  · exact hd x hx y hy h
  · rw [abs_sub_comm, abs_sub_comm x]
    exact hd y hy x hx h

/-- For a monotone map taking C onto [0,1], assume the splitting of C and the left and right
scaling identities for x <= 1 and x >= 0 respectively. The sharp Holder bound together with
the unconditional covering upper bound gives critical measure one in the diameter convention. -/
theorem triadicMeasure_one : μH[triadicExponent] cantorSet = 1 := by
  -- Holder constant one in dimension 1: `1 = length [0,1] = mu_1 (f '' C) <= 1 * mu_s C`; with the
  -- covering bound `mu_s C <= 1` this pins the measure at exactly 1
  -- The measure sums `diam^s` with no normalising constant, so the value is exactly 1 in this convention.
  have h := (triadicSharpHolder f hs hm split left right).hausdorffMeasure_image_le
    triadicExponent_pos (by norm_num : (0:ℝ) ≤ 1)
  rw [hs, hausdorffMeasure_real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    ENNReal.rpow_one, mul_one, ENNReal.coe_one, one_mul] at h
  exact le_antisymm triadicMeasure_le h
end Sharp

end GK.Fractal
