import GrossmanKatz
import Mathlib.Topology.Instances.CantorSet

/-!
# Cantor's singular staircase, constructed by uniform approximation

The approximating functions are saturated outside [0,1]. The refinement rule
halves their difference uniformly, as one of its two arguments is saturated.
The limiting function is constant in every gap of the Cantor set and still
maps the set onto [0,1]. It cannot be a bijective GK generator on that set.

What the file proves, in plain words. Write C for the ternary Cantor set (Mathlib's `cantorSet`).
The function `stair` is the Cantor function, also called the devil's staircase. It is continuous
and nondecreasing, equals 0 left of 0 and 1 right of 1, equals 1/2 on [1/3, 2/3], and obeys the
self-similarity rules `stair_L` and `stair_R`. On C it has the modulus of continuity
`stair_modulus`: points of C closer than 3^(-n) have values at most 2^(-n) apart, which is a
Hoelder estimate with exponent log 2 / log 3 on C. It maps C onto [0,1] (`stair_surjective`) but
is not injective on C (`stair_not_injective`: 1/3 and 2/3 both map to 1/2). It is locally constant
off C (`plateau`). Finally `eventually_vary` says that near any real x, the points of C other than
x all have a staircase value different from stair x. CantorMeasure and CantorCalculus use these
facts. CantorMeasure applies the abstract results of CantorDimension to this staircase.

Idea of the argument. Let g be the clamp of x to [0,1]. Repeatedly replace g by the average of
g(3x) and g(3x-2). Since g is 0 left of 0 and 1 right of 1, the new function is g(3x)/2 on
[0,1/3], is 1/2 on [1/3,2/3], and is (1 + g(3x-2))/2 on [2/3,1]: two half-height copies of the
previous graph in the outer thirds and a flat middle. Consecutive stages are at distance at most
(1/2)^n (`approx_step`), so the stages form a geometrically Cauchy sequence and converge uniformly.
Continuity, monotonicity and the boundary values pass to the limit, and so does the recursion
(`refinement`). Induction on scale gives the modulus and constructs plateaus.
The proof of `eventually_vary` uses order, `plateau_interior` and closedness of C.
Surjectivity onto [0,1] comes from the intermediate value theorem on [0,1] together with the fact
that every value taken off C is also taken at some point of C (`plateau`).

Comparison with the literature. The statements are standard facts about the Cantor function:
continuity, monotonicity, constancy on the removed middle thirds, and Hoelder exponent log 2 /
log 3. The construction is the iterative one on the Wikipedia page [WikiCantorFunction2026],
section "Iterative construction": start from the identity on [0,1], put half of the previous
graph on the left third, the value 1/2 on the middle third, and 1/2 plus half of the previous
graph on the right third. The page obtains uniform convergence from a factor 1/2 contraction of the
supremum distance of consecutive stages. Our route is a variant: the same recursion in one formula,
obtained by starting from the clamp (so no case split on the thirds is needed), with the bound
(1/2)^n on consecutive stages proved pointwise by induction. Dovgoshey et al., The Cantor function,
Expo. Math. 24 (2006), Prop. 10.1, p. 32, doi:10.1016/j.exmath.2005.05.002, prove the sharp
Hoelder estimate on the full interval. Here `stair_modulus` proves its scale bound on C only,
by induction using `split_cantor`. Surjectivity uses the intermediate value theorem and
`plateau`. The lemmas `plateau_interior` and `eventually_vary` support the calculus in
CantorCalculus.

References
[WikiCantorFunction2026] Wikipedia contributors, "Cantor function", Wikipedia, 2026 (page read in
  full, sections "Iterative construction" and "Properties"; no identifier).
-/
noncomputable section
open Filter Set Topology
namespace GK.Fractal

/-- Stage n of the construction. Stage 0 is x clamped to [0,1] (0 left of 0, x on [0,1], 1 right of 1).
Stage n+1 averages stage n at 3x and at 3x-2: two copies of the previous graph, squeezed into the
left and the right third and halved in height. Because stage n is saturated outside [0,1], only one
copy is non-constant in each outer third and the middle third is flat at 1/2. -/
def approx : ℕ → ℝ → ℝ
  | 0 => fun x => min 1 (max 0 x)
  | n+1 => fun x => (approx n (3*x) + approx n (3*x-2))/2

/-- Every stage is continuous. Base: the clamp is continuous. Step: half the sum of two continuous
functions composed with affine maps. -/
theorem approx_cont (n : ℕ) : Continuous (approx n) := by
  -- Induction on n. The clamp is a min of a max of continuous functions, and the step is a halved
  -- sum of continuous functions of 3x and 3x-2, so `fun_prop` closes both goals.
  induction n with
  | zero => rw [approx]; fun_prop
  | succ n ih => rw [approx]; fun_prop

/-- Every stage is nondecreasing: the clamp is, and if x <= y then 3x <= 3y and 3x-2 <= 3y-2, so both
summands of the recursion do not decrease. -/
theorem approx_mono (n : ℕ) : Monotone (approx n) := by
  -- Induction on n. Base: clamping preserves order. Step: from x <= y get 3x <= 3y and 3x-2 <=
  -- 3y-2, apply the hypothesis to each summand and add the two inequalities; halving preserves the
  -- order.
  induction n with
  | zero => intro x y h; simp only [approx]; gcongr
  | succ n ih =>
    intro x y h
    rw [approx]
    exact div_le_div_of_nonneg_right (add_le_add (ih (by linarith)) (ih (by linarith))) (by norm_num)

variable {x y : ℝ}

/-- Every stage is 0 on x <= 0. Base: max 0 x = 0, and min 1 0 = 0. Step: x <= 0 gives 3x <= 0 and 3x-2
<= 0, so both summands are 0. -/
theorem approx_left (n : ℕ) (hx : x ≤ 0) : approx n x = 0 := by
  -- Induction on n, for every x <= 0. Base: the clamp of a nonpositive number is 0. Step: both 3x
  -- and 3x-2 are nonpositive, so the hypothesis makes both summands 0, and (0+0)/2 = 0 is checked
  -- by `norm_num`.
  induction n generalizing x with
  | zero => simp [approx, max_eq_left hx]
  | succ n ih =>
    simp only [approx, ih (by linarith : 3*x ≤ 0), ih (by linarith : 3*x-2 ≤ 0)]
    norm_num

/-- Every stage is 1 on x >= 1. Step: x >= 1 gives 3x >= 1 and 3x-2 >= 1, so both summands are 1. -/
theorem approx_right (n : ℕ) (hx : 1 ≤ x) : approx n x = 1 := by
  -- Induction on n, for every x >= 1. Base: the clamp of a number >= 1 is 1. Step: both 3x >= 1 and
  -- 3x-2 >= 1, so both summands are 1 by the hypothesis, and (1+1)/2 = 1 is checked by `norm_num`.
  induction n generalizing x with
  | zero => simp only [approx, min_eq_left (hx.trans (le_max_right (0:ℝ) x))]
  | succ n ih =>
    simp only [approx, ih (by linarith : 1 ≤ 3*x), ih (by linarith : 1 ≤ 3*x-2)]
    norm_num

/-- Every stage takes values in [0,1]: use the boundary values outside [0,1] and monotonicity inside. -/
theorem approx_range (n : ℕ) (x : ℝ) : approx n x ∈ Icc (0:ℝ) 1 := by
  -- Three cases. If x <= 0 or x >= 1 the value is 0 or 1 by `approx_left` and `approx_right`.
  -- Otherwise 0 <= x <= 1, and monotonicity (`approx_mono`) squeezes the value between the value at
  -- 0, which is 0, and the value at 1, which is 1.
  rcases le_total x 0 with h|h
  · simp [approx_left n h]
  rcases le_total 1 x with h'|h'
  · simp [approx_right n h']
  exact ⟨(approx_left n (x := 0) le_rfl).symm.le.trans (approx_mono n h),
    (approx_mono n h').trans (approx_right n le_rfl).le⟩

/-- Consecutive stages differ by at most (1/2)^n at every x. Base: both lie in [0,1]. Step: the
difference is half a difference of the previous stages at 3x and at 3x-2, and one of those two
differences vanishes. -/
theorem approx_step (x : ℝ) (n : ℕ) :
    dist (approx n x) (approx (n+1) x) ≤ 1 * (1/2:ℝ)^n := by
  -- Turn the distance into the absolute value of the difference, then induct on n for every x at
  -- once, since the step uses the hypothesis at 3x and at 3x-2.
  simp only [Real.dist_eq, one_mul]
  induction n generalizing x with
  | zero =>
    -- Base n = 0: both stages lie in [0,1], so they differ by at most 1, which is (1/2)^0. The goal
    -- |a - b| <= 1 follows from 0 <= a, b <= 1 by linear arithmetic.
    have hu := approx_range 0 x
    have hv := approx_range 1 x
    rw [pow_zero, abs_le]
    constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  | succ n ih =>
    -- Step: unfold stages n+1 and n+2 one level. Both average the preceding stage at 3x and at
    -- 3x-2, so their difference is half the sum of a difference at 3x and a difference at 3x-2.
    change |(approx n (3*x) + approx n (3*x-2))/2 -
      (approx (n+1) (3*x) + approx (n+1) (3*x-2))/2| ≤ _
    rw [pow_succ]
    -- Split at x = 2/3. If x <= 2/3 then 3x-2 <= 0, where every stage is 0 (`approx_left`), so only
    -- the terms at 3x differ and the difference is half of a difference bounded by (1/2)^n. If x >=
    -- 2/3 then 3x >= 1, where every stage is 1 (`approx_right`), so only the terms at 3x-2 differ.
    -- In both cases the bound is (1/2)^n / 2 = (1/2)^(n+1).
    rcases le_total x (2/3) with h|h
    · have h0 : 3*x-2 ≤ 0 := by linarith
      rw [approx_left n h0, approx_left (n+1) h0, add_zero, add_zero,
        ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [ih (3*x)]
    · have h1 : 1 ≤ 3*x := by linarith
      rw [approx_right n h1, approx_right (n+1) h1, ← sub_div,
        add_sub_add_left_eq_sub, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [ih (3*x-2)]

/-- The stages converge at every point: consecutive distances are bounded by a geometric series
(`approx_step`), so the sequence is Cauchy, and the real numbers are complete. -/
theorem approx_exists (x : ℝ) : ∃ z, Tendsto (fun n => approx n x) atTop (𝓝 z) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2:ℝ) 1 (by norm_num) (approx_step x))

/-- The Cantor function: the pointwise limit of the stages `approx n`, chosen from the existence
statement. -/
def stair (x : ℝ) := Classical.choose (approx_exists x)

/-- The defining property of `stair`: the stages converge to it at every point. -/
theorem tendsto_stair (x : ℝ) : Tendsto (fun n => approx n x) atTop (𝓝 (stair x)) :=
  Classical.choose_spec (approx_exists x)

/-- The convergence is uniform. The distance from stage n to the limit is at most the tail of the
geometric series, (1/2)^n / (1 - 1/2), which does not depend on x and tends to 0. -/
theorem stair_uniform : TendstoUniformly approx stair atTop := by
  -- The geometric tail bound (1/2)^n / (1 - 1/2) = 2 (1/2)^n tends to 0 because powers of 1/2 tend
  -- to 0.
  have ht : Tendsto (fun n : ℕ => 1 * (1/2:ℝ)^n / (1-1/2)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul (1:ℝ)).div_const (1-1/2)
  -- Uniform convergence: for each eps > 0, for all large n and every x at once, the distance is
  -- below eps. Choose n large enough that the tail bound is below eps.
  refine Metric.tendstoUniformly_iff.mpr (fun ε hε => ?_)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn x
  rw [dist_comm]
  -- The distance from stage n to the limit is at most the geometric tail sum, by summing the bounds
  -- of `approx_step` from n onwards.
  exact (dist_le_of_le_geometric_of_tendsto (1/2:ℝ) 1 (by norm_num)
    (approx_step x) (tendsto_stair x) n).trans_lt hn

/-- The Cantor function is continuous: a uniform limit of continuous functions is continuous. -/
theorem stair_cont : Continuous stair :=
  stair_uniform.continuous (Eventually.of_forall approx_cont).frequently

/-- The Cantor function is nondecreasing: the inequality stage n at x <= stage n at y passes to the
limit n -> infinity. -/
theorem stair_mono : Monotone stair := fun x y h =>
  le_of_tendsto_of_tendsto (tendsto_stair x) (tendsto_stair y)
    (Eventually.of_forall fun n => approx_mono n h)

/-- The Cantor function is 0 on x <= 0: every stage is 0 there, so the limit is 0. -/
theorem stair_le_zero (hx : x ≤ 0) : stair x = 0 :=
  tendsto_nhds_unique (tendsto_stair x) (tendsto_const_nhds.congr (fun n => (approx_left n hx).symm))

/-- The Cantor function is 1 on x >= 1: every stage is 1 there, so the limit is 1. -/
theorem stair_ge_one (hx : 1 ≤ x) : stair x = 1 :=
  tendsto_nhds_unique (tendsto_stair x) (tendsto_const_nhds.congr (fun n => (approx_right n hx).symm))

/-- The Cantor function is 0 at 0. -/
@[simp] theorem stair_zero : stair 0 = 0 := stair_le_zero le_rfl
/-- The Cantor function is 1 at 1. -/
@[simp] theorem stair_one : stair 1 = 1 := stair_ge_one le_rfl

/-- The Cantor function takes values in [0,1]: every stage does, and [0,1] is closed. -/
theorem stair_range (x : ℝ) : stair x ∈ Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (tendsto_stair x) (Eventually.of_forall fun n => approx_range n x)

/-- The self-similarity identity stair x = (stair(3x) + stair(3x-2))/2, valid for every real x. It is
the recursion defining the stages, passed to the limit. -/
theorem refinement (x : ℝ) : stair x = (stair (3*x) + stair (3*x-2))/2 := by
  -- Limits respect sums and division by 2, so the right-hand sides of the recursion converge to
  -- (stair(3x) + stair(3x-2))/2.
  have ht := ((tendsto_stair (3*x)).add (tendsto_stair (3*x-2))).div_const 2
  -- The left-hand sides, stage n+1 at x, are a shift of the sequence converging to stair x, so they
  -- converge to it too; limits are unique, so the two limits agree.
  exact tendsto_nhds_unique ((tendsto_stair x).comp (tendsto_add_atTop_nat 1)) ht

/-- The left copy: for x <= 1, stair(x/3) = stair(x)/2. The graph on [0,1/3] is the whole graph squeezed
and halved. Proof: apply `refinement` at x/3; the term at 3(x/3)-2 = x-2 <= -1 is 0. -/
theorem stair_L (hx : x ≤ 1) : stair (x/3) = stair x / 2 := by
  rw [refinement, show 3*(x/3) = x by ring, stair_le_zero (show x-2 ≤ 0 by linarith), add_zero]

/-- The right copy: for x >= 0, stair((2+x)/3) = (1 + stair x)/2. Proof: apply `refinement` at (2+x)/3;
the term at 3 * (2+x)/3 = 2+x >= 2 is 1, and the term at 3(2+x)/3-2 is stair x. -/
theorem stair_R (hx : 0 ≤ x) : stair ((2+x)/3) = (1+stair x)/2 := by
  rw [refinement, show 3*((2+x)/3) = 2+x by ring, add_sub_cancel_left,
    stair_ge_one (show 1 ≤ 2+x by linarith)]

/-- On the middle third [1/3, 2/3] the Cantor function is constant, equal to 1/2: there 3x >= 1 and 3x-2
<= 0, so `refinement` gives (1+0)/2. -/
theorem stair_gap (hx : x ∈ Icc (1/3:ℝ) (2/3)) : stair x = 1/2 := by
  rw [refinement, stair_ge_one (show 1 ≤ 3*x by linarith [hx.1]),
    stair_le_zero (show 3*x-2 ≤ 0 by linarith [hx.2]), add_zero]

/-- For x in the Cantor set, x/3 belongs to every stage. At stage zero use the unit interval
bounds. At stage n+1 use the left image of x, which belongs to stage n by hypothesis. -/
theorem left_mem (hx : x ∈ cantorSet) : x/3 ∈ cantorSet := by
  refine mem_iInter.mpr (fun n => ?_)
  cases n with
  | zero =>
    obtain ⟨h,k⟩ := cantorSet_subset_unitInterval hx
    exact ⟨by linarith, by linarith⟩
  | succ n => exact Or.inl ⟨x,mem_iInter.mp hx n,rfl⟩

/-- The right copy (2+x)/3 of a point of the Cantor set lies in the Cantor set, in the same way, using
the second image in the definition of the stages. -/
theorem right_mem (hx : x ∈ cantorSet) : (2+x)/3 ∈ cantorSet := by
  refine mem_iInter.mpr (fun n => ?_)
  cases n with
  | zero =>
    obtain ⟨h,k⟩ := cantorSet_subset_unitInterval hx
    exact ⟨by linarith, by linarith⟩
  | succ n => exact Or.inr ⟨x,mem_iInter.mp hx n,rfl⟩

/-- The point 1 lies in the Cantor set: it lies in stage 0, and 1 = (2+1)/3 is the right copy of 1. -/
theorem one_mem : (1:ℝ) ∈ cantorSet := by
  apply mem_iInter.mpr
  intro n
  induction n with
  | zero => exact ⟨zero_le_one,le_rfl⟩
  | succ n ih => exact Or.inr ⟨1,ih,by norm_num⟩

/-- Every stage of the Cantor set construction lies inside [0,1], by induction: the two images x/3 and
(2+x)/3 of a point of [0,1] are again in [0,1]. -/
private theorem pre_bounds (n : ℕ) (hx : x ∈ preCantorSet n) : x ∈ Icc (0:ℝ) 1 := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    rcases hx with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩ <;> obtain ⟨h,k⟩ := ih hu <;>
      constructor <;> dsimp <;> linarith

/-- Self-similarity of the Cantor set: every point x of C is either t/3 or (2+t)/3 for some point t of
C, that is, a left or a right copy of a point of C. -/
theorem split_cantor (hx : x ∈ cantorSet) :
    (∃ t ∈ cantorSet, x = t/3) ∨ (∃ t ∈ cantorSet, x = (2+t)/3) := by
  -- Split at x = 1/2. If x <= 1/2, take t = 3x and show t lies in every stage n: x lies in stage
  -- n+1, which is the union of left copies u/3 and right copies (2+u)/3 of points u of stage n. The
  -- right-copy case would give x >= 2/3, impossible, so x = u/3 and t = u. The case x >= 1/2 is
  -- symmetric, with t = 3x-2.
  rcases le_total x (1/2) with h|h
  · refine Or.inl ⟨3*x, mem_iInter.mpr fun n => ?_, by ring⟩
    -- Left copy: x = u/3, so 3x = u is in stage n. Right copy: u is in [0,1] (`pre_bounds`), so x =
    -- (2+u)/3 >= 2/3 > 1/2, contradicting x <= 1/2, which linarith finds.
    rcases mem_iInter.mp hx (n+1) with ⟨u,hu,he⟩|⟨u,hu,he⟩ <;> dsimp at he
    · rwa [show 3*x = u by linarith]
    · linarith [(pre_bounds n hu).1]
  · refine Or.inr ⟨3*x-2, mem_iInter.mpr fun n => ?_, by ring⟩
    -- Mirror image: a left copy would give x <= 1/3 < 1/2 <= x, while a right copy x = (2+u)/3
    -- gives u = 3x-2 in stage n.
    rcases mem_iInter.mp hx (n+1) with ⟨u,hu,he⟩|⟨u,hu,he⟩ <;> dsimp at he
    · linarith [(pre_bounds n hu).2]
    · rwa [show 3*x-2 = u by linarith]

/-- The Cantor function is not injective on C: the points 1/3 = 1/3 (left copy of 1) and 2/3 = (2+0)/3
(right copy of 0) both lie in C and both have value 1/2, since (1)/2 = (1+0)/2 by `stair_L` and
`stair_R`. -/
theorem stair_not_injective : ¬ Set.InjOn stair cantorSet := by
  intro he
  -- Both points are in C, and the two copy rules give the same value 1/2.
  have h := he (left_mem one_mem) (right_mem zero_mem_cantorSet)
    (by rw [stair_L le_rfl,stair_R le_rfl,stair_one,stair_zero,add_zero])
  norm_num at h


/-- Modulus of continuity of the Cantor function on C. If x and y are points of C with |x-y| < 3^(-n),
then |stair x - stair y| <= 2^(-n). This gives a Hoelder estimate on C with exponent log 2 / log 3,
up to a constant factor, since 2^(-n) = (3^(-n))^(log 2/log 3). Proof by induction on n using the
splitting of C into thirds. -/
theorem stair_modulus (n : ℕ) (x : ℝ) (hx : x ∈ cantorSet) (y : ℝ) (hy : y ∈ cantorSet)
    (h : |x-y| < (1/3:ℝ)^n) : |stair x - stair y| ≤ (1/2:ℝ)^n := by
  -- Induction on the scale n. Base n = 0: both values lie in [0,1], so they differ by at most 1 =
  -- 2^0. Step: split each of x, y into the left or right third by `split_cantor`, x = u/3 or
  -- (2+u)/3 and y = v/3 or (2+v)/3, with u, v in C.
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, abs_le]
    constructor <;> linarith [(stair_range x).1, (stair_range x).2,
      (stair_range y).1, (stair_range y).2]
  | succ n ih =>
    -- Write 3^-(n+1) = 3^-n / 3 and 2^-(n+1) = 2^-n / 2, and unpack the absolute value in the
    -- hypothesis into two inequalities.
    rw [pow_succ] at h ⊢
    -- (1/3)^n <= 1. This is used below to show that points in different thirds are at least 1/3
    -- apart, hence not within 3^-(n+1).
    have hsmall := pow_le_one₀ (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num) (n := n)
    rw [abs_lt] at h
    -- Four cases. Same third (the first and the last case): the distance from u to v is three times
    -- that from x to y, so below 3^-n, the hypothesis gives |stair u - stair v| <= 2^-n, and
    -- `stair_L` or `stair_R` halves it. In the two remaining cases one point is at most 1/3
    -- and the other is at least 2/3. Thus |x-y| >= 1/3 >= 3^-(n+1), contradicting the hypothesis.
    rcases split_cantor hx with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩ <;>
      rcases split_cantor hy with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · rw [stair_L (cantorSet_subset_unitInterval hu).2, stair_L (cantorSet_subset_unitInterval hv).2,
        ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [ih u hu v hv (abs_lt.mpr (by constructor <;> linarith [h.1,h.2]))]
    · linarith [h.1, (cantorSet_subset_unitInterval hu).2, (cantorSet_subset_unitInterval hv).1]
    · linarith [h.2, (cantorSet_subset_unitInterval hu).1, (cantorSet_subset_unitInterval hv).2]
    · rw [stair_R (cantorSet_subset_unitInterval hu).1, stair_R (cantorSet_subset_unitInterval hv).1,
        ← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [ih u hu v hv (abs_lt.mpr (by constructor <;> linarith [h.1,h.2]))]

/-- A point omitted by the nth prefractal lies on a plateau. Its value is
already attained on the limiting Cantor set, even outside the unit interval. In detail: if x is not in
stage n of the construction of C, then some t in C has stair t = stair x, and stair is constant on a
neighborhood of x. Proved by induction on n. -/
private theorem plateau_aux (n : ℕ) (hx : x ∉ preCantorSet n) :
    (∃ t ∈ cantorSet, stair t = stair x) ∧ ∀ᶠ y in 𝓝 x, stair y = stair x := by
  -- Induction on n. Base: x lies outside [0,1]. Step: x outside stage n+1 means that both 3x and
  -- 3x-2 lie outside stage n, because stage n+1 is the union of the images of stage n under y ->
  -- y/3 and y -> (2+y)/3.
  induction n generalizing x with
  | zero =>
    -- Base case: x < 0 or x > 1. In either case stair is constant on a neighborhood of x (it is 0
    -- left of 0 and 1 right of 1), and the same value is taken at the point 0 or 1, which belongs
    -- to C.
    exact (not_and_or.mp (show ¬ (0 ≤ x ∧ x ≤ 1) from hx)).elim
      (fun h => by
        have ht := lt_of_not_ge h
        rw [stair_le_zero ht.le]
        exact ⟨⟨0,zero_mem_cantorSet,stair_zero⟩,
          (show ∀ᶠ y in 𝓝 x, y < 0 from gt_mem_nhds ht).mono fun _ he => stair_le_zero he.le⟩)
      (fun h => by
        have ht := lt_of_not_ge h
        rw [stair_ge_one ht.le]
        exact ⟨⟨1,one_mem,stair_one⟩,(show ∀ᶠ y in 𝓝 x, 1 < y from lt_mem_nhds ht).mono fun _ he => stair_ge_one he.le⟩)
  | succ n ih =>
    have hl : 3*x ∉ preCantorSet n := fun h => hx (Or.inl ⟨3*x,h,by dsimp; ring⟩)
    have hr : 3*x-2 ∉ preCantorSet n := fun h => hx (Or.inr ⟨3*x-2,h,by dsimp; ring⟩)
    -- Apply the hypothesis at 3x and at 3x-2. This gives points u and v of C with stair u =
    -- stair(3x) and stair v = stair(3x-2), and neighborhoods of 3x and of 3x-2 on which stair is
    -- constant.
    obtain ⟨⟨u,hu,he⟩,hlu⟩ := ih hl
    obtain ⟨⟨v,hv,hf⟩,hrv⟩ := ih hr
    constructor
    -- Value attained on C. If x <= 2/3 then 3x-2 <= 0, so stair(3x-2) = 0 and `refinement` gives
    -- stair x = stair(3x)/2 = stair(u)/2 = stair(u/3), and u/3 is in C. If x >= 2/3 then 3x >= 1,
    -- so stair(3x) = 1 and stair x = (1 + stair v)/2 = stair((2+v)/3), and (2+v)/3 is in C.
    · rcases le_total x (2/3) with ht|ht
      · refine ⟨u/3, left_mem hu, ?_⟩
        rw [stair_L (cantorSet_subset_unitInterval hu).2, he, refinement x,
          stair_le_zero (show 3*x-2 ≤ 0 by linarith), add_zero]
      · refine ⟨(2+v)/3, right_mem hv, ?_⟩
        rw [stair_R (cantorSet_subset_unitInterval hv).1, hf, refinement x,
          stair_ge_one (show 1 ≤ 3*x by linarith)]
    -- Local constancy. For y near x, the point 3y is near 3x and 3y-2 is near 3x-2, where stair is
    -- constant; so by `refinement` stair y is the same average as stair x.
    · have h1 : Tendsto (fun y : ℝ => 3*y) (𝓝 x) (𝓝 (3*x)) := (continuous_const.mul continuous_id : Continuous (fun y : ℝ => 3*y)).continuousAt
      have h2 : Tendsto (fun y : ℝ => 3*y-2) (𝓝 x) (𝓝 (3*x-2)) := h1.sub_const 2
      filter_upwards [h1.eventually hlu,h2.eventually hrv] with y ha hb
      rw [refinement y,refinement x, ha,hb]

/-- Off the Cantor set the staircase is flat and its value is attained on the set: if x is not in C then
some t in C has stair t = stair x, and stair is constant on a neighborhood of x. This is
`plateau_aux` for a stage n that omits x. -/
theorem plateau (hx : x ∉ cantorSet) :
    (∃ t ∈ cantorSet, stair t = stair x) ∧ ∀ᶠ y in 𝓝 x, stair y = stair x := by
  -- x is not in C, so it is missing from the intersection of the stages, that is, from some stage
  -- n; apply `plateau_aux` to that stage.
  rw [cantorSet, mem_iInter] at hx
  obtain ⟨n,hn⟩ := not_forall.mp hx
  exact plateau_aux n hn

/-- The staircase maps the Cantor set onto [0,1]. -/
theorem stair_surjective : stair '' cantorSet = Icc (0:ℝ) 1 := by
  -- Two inclusions. Image inside [0,1]: `stair_range`. Conversely let y be in [0,1]. The
  -- intermediate value theorem on [0,1] (stair is continuous, stair 0 = 0, stair 1 = 1) gives x
  -- with stair x = y. If x is in C we are done; otherwise `plateau` provides a point of C with the
  -- same value.
  refine Set.Subset.antisymm (image_subset_iff.mpr (fun x _ => stair_range x)) ?_
  intro y hy
  have hi := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) stair_cont.continuousOn
  rw [stair_zero,stair_one] at hi
  obtain ⟨x,_,he⟩ := hi hy
  rw [← he]
  by_cases h : x ∈ cantorSet
  · exact ⟨x,h,rfl⟩
  exact (plateau h).1

/-- A point of C has, at every scale 3^(-n), another point of C within that distance with a different
staircase value. Used to show that the difference quotients in the mass coordinate are never vacuous
(`varying_neBot`). -/
theorem many_scales (n : ℕ) (hx : x ∈ cantorSet) :
    ∃ y ∈ cantorSet, stair y ≠ stair x ∧ |x-y| ≤ (1/3:ℝ)^n := by
  -- Induction on n. Base n = 0: take y = 0 or y = 1, whichever has a staircase value different from
  -- stair x (the values 0 and 1 differ); both are within distance 1 of x, since x is in [0,1].
  -- Step: x = u/3 or (2+u)/3 with u in C (`split_cantor`). The hypothesis gives v in C within 3^-n
  -- of u with stair v different from stair u. The point v/3 (or (2+v)/3) is in C, is within
  -- 3^-(n+1) of x, and has a different value, because the maps stair_L and stair_R change the value
  -- injectively.
  induction n generalizing x with
  | zero =>
    obtain ⟨ha,hb⟩ := cantorSet_subset_unitInterval hx
    by_cases h : stair 0 = stair x
    · refine ⟨1,one_mem, ?_, ?_⟩
      · rw [← h, stair_zero, stair_one]; norm_num
      · rw [pow_zero, abs_le]; constructor <;> linarith
    · exact ⟨0,zero_mem_cantorSet,h,by rwa [sub_zero,abs_of_nonneg ha,pow_zero]⟩
  | succ n ih =>
    rw [pow_succ]
    rcases split_cantor hx with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩ <;>
      obtain ⟨v,hv,he,hv'⟩ := ih hu
    · refine ⟨v/3,left_mem hv, ?_, ?_⟩
      · rw [stair_L (cantorSet_subset_unitInterval hv).2,stair_L (cantorSet_subset_unitInterval hu).2]
        exact fun hh => he (by linarith)
      · rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<3)]
        linarith
    · refine ⟨(2+v)/3,right_mem hv, ?_, ?_⟩
      · rw [stair_R (cantorSet_subset_unitInterval hv).1,stair_R (cantorSet_subset_unitInterval hu).1]
        exact fun hh => he (by linarith)
      · rw [← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_pos (by norm_num : (0:ℝ)<3)]
        linarith

/-- At every point x of C, the filter of points of C with a different staircase value, tending to x, is
nontrivial. This is what makes a derivative in the mass coordinate unique. -/
theorem varying_neBot (hx : x ∈ cantorSet) :
    (𝓝[cantorSet ∩ {y | stair y ≠ stair x}] x).NeBot := by
  -- The filter of neighborhoods of x inside a set s is nontrivial exactly when x lies in the
  -- closure of s. Here s is the set of points of C with a value different from stair x. By
  -- `many_scales` there are points of s within 3^-n of x for every n, and 3^-n tends to 0.
  apply mem_closure_iff_nhdsWithin_neBot.mp
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (show (1:ℝ)/3 < 1 by norm_num)
  obtain ⟨y,hy,hne,hxy⟩ := many_scales n hx
  exact ⟨y,⟨hy,hne⟩,by rw [Real.dist_eq]; exact hxy.trans_lt hn⟩

/-- If the staircase takes the same value at a and at b, and a < x < b, then x is not in C. The interval
[a,b] is a plateau (stair is nondecreasing), while every point of C is a limit of points of C with a
different value (`varying_neBot`). -/
theorem plateau_interior {a b : ℝ} (ha : a < x) (hb : x < b) (he : stair a = stair b) :
    x ∉ cantorSet := by
  -- Suppose x were in C. By `varying_neBot` there would be points y of C, arbitrarily near x and
  -- hence inside (a,b), with stair y different from stair x. But stair is nondecreasing and stair a
  -- = stair b, so stair is constant on [a,b]: contradiction.
  intro hx
  haveI := varying_neBot hx
  obtain ⟨y,⟨_,hy⟩,hy'⟩ := ((eventually_mem_nhdsWithin (s := cantorSet ∩ {y | stair y ≠ stair x}) (a := x)).and
    (eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds ha hb))).exists
  exact hy (le_antisymm ((stair_mono hy'.2.le).trans (he.symm.le.trans (stair_mono ha.le)))
    ((stair_mono hb.le).trans (he.ge.trans (stair_mono hy'.1.le))))

/-- For every real x, the points of C near x other than x itself have a staircase value different from
stair x. So difference quotients in the mass coordinate, over points of C near x, have a nonzero
denominator, without removing any extra points from the neighborhood. -/
theorem eventually_vary (x : ℝ) :
    ∀ᶠ y in 𝓝[cantorSet \ {x}] x, stair y ≠ stair x := by
  -- Case analysis on whether x shares its value with some point to its left (a plateau ending at
  -- x), with some point to its right, or with none. A point y of C near x with the same value would
  -- put y, or x, strictly inside a plateau, which `plateau_interior` forbids for points of C. If x
  -- is not in C there are no points of C near x at all, because C is closed.
  by_cases hl : ∃ a < x, stair a = stair x
  · obtain ⟨a,ha,h⟩ := hl
    by_cases hx : x ∈ cantorSet
    · filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)]
        with y hy hy' he
      rcases lt_or_gt_of_ne (show y ≠ x from hy.2) with hxy|hxy
      · exact plateau_interior hy' hxy h hy.1
      · exact plateau_interior ha hxy (h.trans he.symm) hx
    · filter_upwards [eventually_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (isClosed_cantorSet.isOpen_compl.mem_nhds hx)]
        with y hy hy' using (hy' hy.1).elim
  · by_cases hr : ∃ b > x, stair b = stair x
    · obtain ⟨b,hb,h⟩ := hr
      filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)]
        with y hy hy' he
      rcases lt_or_gt_of_ne (show y ≠ x from hy.2) with hxy|hxy
      · exact hl ⟨y,hxy,he⟩
      · exact plateau_interior hxy hy' h.symm hy.1
    · filter_upwards [eventually_mem_nhdsWithin] with y hy he
      rcases lt_or_gt_of_ne (show y ≠ x from hy.2) with hxy|hxy
      · exact hl ⟨y,hxy,he⟩
      · exact hr ⟨y,hxy,he⟩

end GK.Fractal
