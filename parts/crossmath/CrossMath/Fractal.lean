import GrossmanKatz.Weighted
import Mathlib.Topology.Instances.CantorSet

/-!
# Calculus in the mass coordinate of the middle-thirds Cantor set

We construct the normalized Cantor staircase by uniform convergence. Slopes
are measured against differences in staircase height on mathlib's `cantorSet`.
Equal-height pairs are excluded from the quotient. The two approach filters agree at all
real points. The proof of nontriviality applies on the Cantor set. This is a concrete
version of the staircase
approach of Parvate and Gangal (arXiv:math-ph/0310047), without asserting
their general mass construction or any identification with Hausdorff measure.

Dovgoshey and coauthors use a contraction on bounded functions in [DovgosheyEtAl2006],
Proposition 4.2. Here each successive change is at most half the previous uniform bound, so a
geometric tail estimate gives `uniform_limit` on the whole real line.

Equal heights occur at the two ends of a gap. Yet `approach_eq` proves that omitting equal
heights leaves exactly the usual local limit on the punctured Cantor set. Thus `pullback`
transfers an ordinary derivative in the height variable. The staircase itself has slope one in
those units. Its ordinary slopes from zero along the Cantor points (1/3)^n grow without
bound. The sample at n = 0 is one.

Definition 45 and Lemma 49 in [ParvateGangal2003] describe the staircase quotient and its unit
value on the support. In the proof of Theorem 54 they multiply the local infimum and
supremum on the set by the staircase increment to bound the integral. For a positive
increment this bounds the quotient between those extrema. Here `weighted_mass_FTC`
applies the ordinary fundamental theorem in the height variable to a continuous integrand
and a positive continuous weight.

References
[DovgosheyEtAl2006] O. Dovgoshey, O. Martio, V. Ryazanov and M. Vuorinen, The Cantor function,
Expositiones Mathematicae 24, 2006, doi:10.1016/j.exmath.2005.05.002.
[ParvateGangal2003] A. Parvate and A. D. Gangal, Calculus on fractal subsets of real line - I,
formulation, arXiv, 2003, arXiv:math-ph/0310047.
-/
noncomputable section
namespace CrossMath.Fractal
open Set Filter Topology

/-- Piecewise linear distribution functions, saturated outside [0,1]. -/
def level : ℕ → ℝ → ℝ
  | 0, x => min 1 (max 0 x)
  | n + 1, x => (level n (3*x) + level n (3*x - 2)) / 2

/-- To the left of zero both arguments stay nonpositive, so every approximation is zero there. -/
theorem level_zero (n : ℕ) {x : ℝ} (hx : x ≤ 0) : level n x = 0 := by
  induction n generalizing x with
  | zero => simp [level, max_eq_left hx]
  | succ n ih => rw [level, ih (by linarith), ih (by linarith)]; norm_num

/-- At and beyond one both arguments stay at least one, keeping all later levels at one. -/
theorem level_one (n : ℕ) {x : ℝ} (hx : 1 ≤ x) : level n x = 1 := by
  induction n generalizing x with
  | zero => simp [level, min_eq_left (hx.trans (le_max_right _ _))]
  | succ n ih => rw [level, ih (by linarith), ih (by linarith)]; norm_num

/-- Each affine branch preserves order and averaging preserves it again. -/
theorem level_mono (n : ℕ) : Monotone (level n) := by
  -- Clipping preserves order. For the induction step both arguments grow with the input.
  induction n with
  | zero => intro a b h; simp only [level]; gcongr
  | succ n ih =>
    intro a b h
    rw [level, level]
    exact div_le_div_of_nonneg_right
      (add_le_add (ih (by linarith)) (ih (by linarith))) (by norm_num)

/-- The initial clipped line is continuous, as are both rescaled copies at each later level. -/
theorem level_continuous (n : ℕ) : Continuous (level n) := by
  -- Build each level out of continuous minima, maxima, affine substitutions and averages.
  induction n with
  | zero =>
    change Continuous (fun x : ℝ => min 1 (max 0 x))
    fun_prop
  | succ n ih =>
    change Continuous (fun x : ℝ => (level n (3*x) + level n (3*x - 2)) / 2)
    fun_prop

/-- Consecutive levels differ by at most the nth power of one half since one branch has already
saturated. -/
theorem level_step (x : ℝ) (n : ℕ) :
    dist (level n x) (level (n+1) x) ≤ 1 * (1/2 : ℝ)^n := by
  rw [Real.dist_eq, one_mul]
  induction n generalizing x with
  | zero =>
    -- Both starting values lie in the unit interval by monotonicity and the two constant
    -- regions.
    have lo (m : ℕ) : 0 ≤ level m x := by
      rw [← level_zero m (min_le_left 0 x)]
      exact level_mono m (min_le_right _ _)
    have hi (m : ℕ) : level m x ≤ 1 := by
      rw [← level_one m (le_max_left 1 x)]
      exact level_mono m (le_max_right _ _)
    rw [pow_zero, abs_le]
    constructor <;> linarith [lo 0, lo 1, hi 0, hi 1]
  | succ n ih =>
    -- Expand one step of the recursion to compare the two pairs of branch values.
    change |(level n (3*x) + level n (3*x-2))/2 -
      (level (n+1) (3*x) + level (n+1) (3*x-2))/2| ≤ _
    rw [pow_succ, abs_le]
    -- If the first argument is at most one the second is nonpositive, so its difference
    -- vanishes.
    by_cases h : 3*x ≤ 1
    · rw [level_zero n (by linarith : 3*x-2 ≤ 0), level_zero (n+1) (by linarith : 3*x-2 ≤ 0)]
      constructor <;> linarith [(abs_le.mp (ih (3*x))).1, (abs_le.mp (ih (3*x))).2]
    -- Otherwise the first branch is constant at one. Either way the remaining difference is
    -- halved.
    · rw [level_one n (le_of_not_ge h), level_one (n+1) (le_of_not_ge h)]
      constructor <;> linarith [(abs_le.mp (ih (3*x-2))).1, (abs_le.mp (ih (3*x-2))).2]

/-- The staircase is the pointwise limit of the successive approximations. -/
def stair (x : ℝ) : ℝ := limUnder atTop (fun n => level n x)

/-- The geometric bound makes the sequence at each input Cauchy in the complete real line. -/
theorem level_limit (x : ℝ) : Tendsto (fun n => level n x) atTop (𝓝 (stair x)) :=
  (cauchySeq_of_le_geometric (1/2) 1 (by norm_num) (level_step x)).tendsto_limUnder

/-- The same geometric tail controls all inputs at once, giving uniform convergence. -/
theorem uniform_limit : TendstoUniformly level stair atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  -- Choose a single level where the geometric factor is less than half the tolerance.
  have h : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [h (gt_mem_nhds (show 0 < ε/2 by linarith))] with n hn
  intro x
  rw [dist_comm]
  -- Sum the remaining geometric tail. Its factor of two is independent of the input.
  refine lt_of_le_of_lt (dist_le_of_le_geometric_of_tendsto (1/2) 1
    (by norm_num) (level_step x) (level_limit x) n) ?_
  change (1/2 : ℝ)^n < ε/2 at hn
  rw [show (1:ℝ)-1/2=1/2 by norm_num]
  linarith

/-- Uniform convergence preserves the continuity of the levels. -/
theorem stair_continuous : Continuous stair :=
  uniform_limit.continuous (Eventually.of_forall level_continuous).frequently

/-- Order inequalities for each level pass to the limit at each pair of inputs. -/
theorem stair_mono : Monotone stair := by
  intro x y h
  exact le_of_tendsto_of_tendsto (level_limit x) (level_limit y)
    (Eventually.of_forall fun n => level_mono n h)

/-- On the left constant region the limit remains zero. -/
theorem stair_zero {x : ℝ} (hx : x ≤ 0) : stair x = 0 :=
  tendsto_nhds_unique (level_limit x) (tendsto_const_nhds.congr (
    fun n => (level_zero n hx).symm))

/-- On the right constant region the limit remains one. -/
theorem stair_one {x : ℝ} (hx : 1 ≤ x) : stair x = 1 :=
  tendsto_nhds_unique (level_limit x) (tendsto_const_nhds.congr (
    fun n => (level_one n hx).symm))

/-- Passing to the limit in the recursion gives the two-copy formula for the staircase. -/
theorem refinement (x : ℝ) : stair x = (stair (3*x) + stair (3*x-2))/2 := by
  exact tendsto_nhds_unique ((level_limit x).comp (tendsto_add_atTop_nat 1))
    (((level_limit (3*x)).add (level_limit (3*x-2))).div_const 2)

/-- Scaling an input at most one into the left branch halves its height. -/
theorem left {x : ℝ} (h : x ≤ 1) : stair (x/3) = stair x / 2 := by
  rw [refinement (x/3), show 3 * (x/3) = x by ring, stair_zero (by linarith : x-2 ≤ 0), add_zero]

/-- For a nonnegative input the right branch halves its height and adds one half. -/
theorem right {x : ℝ} (h : 0 ≤ x) : stair ((2+x)/3) = (1 + stair x)/2 := by
  rw [refinement ((2+x)/3), show 3*((2+x)/3) = 2+x by ring,
    stair_one (by linarith : 1 ≤ 2+x), show 2+x-2 = x by ring]

/-- Throughout the closed middle third one branch contributes one and the other zero. -/
theorem plateau {x : ℝ} (h : x ∈ Icc (1/3 : ℝ) (2/3)) : stair x = 1/2 := by
  rw [refinement x, stair_one (by linarith [h.1] : 1 ≤ 3*x),
    stair_zero (by linarith [h.2] : 3*x-2 ≤ 0), add_zero]


/-- Both maps defining each finite stage keep points in the unit interval. -/
private theorem pre_bounds {n : ℕ} {x : ℝ} (h : x ∈ preCantorSet n) :
    x ∈ Icc (0 : ℝ) 1 := by
  -- Each stage is the union of two shrunken copies of the previous stage.
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;>
      obtain ⟨hl, hr⟩ := ih ht <;> constructor <;> linarith

/-- The right branch fixes one, which therefore belongs to every stage of the Cantor
construction. -/
theorem one_mem : (1 : ℝ) ∈ cantorSet := by
  -- Membership in all stages follows by repeatedly using one as its own right preimage.
  apply mem_iInter.mpr
  intro n
  induction n with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

/-- Shrinking a Cantor point toward zero by a factor of three gives another Cantor point. -/
theorem cantor_left {x : ℝ} (h : x ∈ cantorSet) : x/3 ∈ cantorSet := by
  -- Check the initial interval separately. At later stages the original point supplies a left
  -- preimage.
  apply mem_iInter.mpr
  intro n
  obtain ⟨hl, hr⟩ := cantorSet_subset_unitInterval h
  cases n with
  | zero => exact ⟨by linarith, by linarith⟩
  | succ n => exact Or.inl ⟨x, mem_iInter.mp h n, rfl⟩

/-- Shrinking a Cantor point toward one by a factor of three also preserves membership. -/
theorem cantor_right {x : ℝ} (h : x ∈ cantorSet) : (2+x)/3 ∈ cantorSet := by
  -- The unit interval bounds give the initial case and the original point supplies each right
  -- preimage.
  apply mem_iInter.mpr
  intro n
  obtain ⟨hl, hr⟩ := cantorSet_subset_unitInterval h
  cases n with
  | zero => exact ⟨by linarith, by linarith⟩
  | succ n => exact Or.inr ⟨x, mem_iInter.mp h n, rfl⟩

/-- Every Cantor point comes from one of the two branches, with a preimage in every finite
stage. -/
theorem branches {x : ℝ} (h : x ∈ cantorSet) :
    (∃ u ∈ cantorSet, x = u/3) ∨ (∃ u ∈ cantorSet, x = (2+u)/3) := by
  -- The first third is disjoint from the last one. The position of x fixes the branch at every
  -- stage.
  by_cases hx : 3*x ≤ 1
  · left
    refine ⟨3*x, mem_iInter.mpr fun n => ?_, by ring⟩
    -- A right preimage would be negative, so the left preimage belongs to the required earlier
    -- stage.
    rcases mem_iInter.mp h (n+1) with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · rwa [show 3*x=t by linarith]
    · linarith [(pre_bounds ht).1]
  · right
    -- In the other case a left preimage would exceed one. Subtract two after expanding by three.
    refine ⟨3*x-2, mem_iInter.mpr fun n => ?_, by ring⟩
    rcases mem_iInter.mp h (n+1) with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · linarith [(pre_bounds ht).2]
    · rwa [show 3*x-2=t by linarith]

/-- Every Cantor point has arbitrarily close Cantor points at other heights. -/
theorem another_height {x : ℝ} (h : x ∈ cantorSet) (n : ℕ) :
    ∃ y ∈ cantorSet, stair y ≠ stair x ∧ |x-y| ≤ (1/3 : ℝ)^n := by
  induction n generalizing x with
  | zero =>
    -- At the coarsest scale choose whichever endpoint has a different height.
    obtain ⟨hl, hr⟩ := cantorSet_subset_unitInterval h
    by_cases e : stair 0 = stair x
    · refine ⟨1, one_mem, ?_, ?_⟩
      · rw [← e, stair_zero le_rfl, stair_one le_rfl]; norm_num
      · rw [abs_le, pow_zero]; constructor <;> linarith
    · refine ⟨0, zero_mem_cantorSet, e, ?_⟩
      rw [abs_le, pow_zero]; constructor <;> linarith
  | succ n ih =>
    -- Pull the given point back to a preceding stage and find a nearby point there.
    rcases branches h with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · obtain ⟨v, hv, hne, hd⟩ := ih hu
      -- The left branch divides distance by three and the height difference by two.
      refine ⟨v/3, cantor_left hv, ?_, ?_⟩
      · rw [left (cantorSet_subset_unitInterval hv).2, left (cantorSet_subset_unitInterval hu).2]
        exact fun e => hne (by linarith)
      · rw [abs_le, pow_succ]; constructor <;> linarith [(abs_le.mp hd).1, (abs_le.mp hd).2]
    · obtain ⟨v, hv, hne, hd⟩ := ih hu
      -- The right branch adds the same offsets to both points, preserving the same two scale
      -- factors.
      refine ⟨(2+v)/3, cantor_right hv, ?_, ?_⟩
      · rw [right (cantorSet_subset_unitInterval hv).1, right (cantorSet_subset_unitInterval hu).1]
        exact fun e => hne (by linarith)
      · rw [abs_le, pow_succ]; constructor <;> linarith [(abs_le.mp hd).1, (abs_le.mp hd).2]

/-- Approach along Cantor points whose heights differ from the target height, allowing division
by the change. -/
def approach (x : ℝ) := 𝓝[cantorSet ∩ {y | stair y ≠ stair x}] x

/-- Arbitrarily close points at other heights make the restricted limit meaningful at every
Cantor point. -/
theorem approach_neBot {x : ℝ} (hx : x ∈ cantorSet) : (approach x).NeBot := by
  -- It suffices to find an admissible point in every open ball about x.
  apply mem_closure_iff_nhdsWithin_neBot.mp
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  -- Choose a power of one third below the ball radius and use the different-height witness.
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/3 : ℝ) < 1)
  obtain ⟨y, hy, hne, hy'⟩ := another_height hx n
  exact ⟨y, ⟨hy, hne⟩, by rw [Real.dist_eq]; exact hy'.trans_lt hn⟩

/-- Relative derivative on the Cantor support, measured in staircase units. -/
def HasMassDeriv (f : ℝ → ℝ) (d x : ℝ) : Prop :=
  x ∈ cantorSet ∧ Tendsto (fun y => (f y - f x)/(stair y - stair x)) (approach x) (𝓝 d)

/-- Since admissible points occur in every neighborhood, a mass derivative has only one possible
value. -/
theorem HasMassDeriv.unique {f : ℝ → ℝ} {d e x : ℝ}
    (hd : HasMassDeriv f d x) (he : HasMassDeriv f e x) : d = e := by
  haveI := approach_neBot hd.1
  exact tendsto_nhds_unique hd.2 he.2

/-- A function differentiable at the target height keeps that derivative when composed with the
staircase and measured in height units. -/
theorem pullback {g : ℝ → ℝ} {x d : ℝ} (hx : x ∈ cantorSet)
    (hg : HasDerivAt g d (stair x)) : HasMassDeriv (g ∘ stair) d x := by
  -- Continuity sends nearby points to nearby heights. Excluding equal heights punctures that
  -- limit.
  have ht : Tendsto stair (approach x) (𝓝[≠] (stair x)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(stair_continuous.tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩
    exact mem_of_superset self_mem_nhdsWithin fun _ h => h.2
  -- Compose the ordinary slope limit with this map to get the required quotient.
  refine ⟨hx, ?_⟩
  simpa only [Function.comp_def, slope_def_field] using
    (hasDerivAt_iff_tendsto_slope.mp hg).comp ht

/-- Apply the pullback to the identity. The staircase has derivative one relative to its own
height. -/
theorem unit_slope {x : ℝ} (hx : x ∈ cantorSet) : HasMassDeriv stair 1 x :=
  pullback (g := id) hx (hasDerivAt_id (stair x))

/-- The ordinary derivative of the square gives twice the height as its mass derivative. -/
theorem square_slope {x : ℝ} (hx : x ∈ cantorSet) :
    HasMassDeriv (fun y => stair y ^ 2) (2 * stair x) x := by
  simpa using pullback hx ((hasDerivAt_id (stair x)).pow 2)

/-- A sequence of actual Cantor sites, with exact mass at each scale. -/
theorem samples (n : ℕ) : (1/3 : ℝ)^n ∈ cantorSet ∧
    stair ((1/3 : ℝ)^n) = (1/2 : ℝ)^n := by
  -- Start at one. Each use of the left branch divides the input by three and the height by
  -- two.
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ⟨one_mem, stair_one le_rfl⟩
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_one_div, mul_one_div]
    exact ⟨cantor_left ih.1, by rw [left (cantorSet_subset_unitInterval ih.1).2, ih.2]⟩

/-- Each step toward zero divides the height by two and the distance by three, increasing their
ratio. -/
theorem sample_slope (n : ℕ) : slope stair 0 ((1/3 : ℝ)^n) = (3/2 : ℝ)^n := by
  rw [slope_def_field, (samples n).2, stair_zero le_rfl, sub_zero, sub_zero, ← div_pow]
  norm_num

/-- Even slopes restricted to the same set have no finite limit at zero
when the denominator is ordinary Euclidean displacement. -/
theorem no_finite_euclidean_slope (d : ℝ) : ¬ HasDerivWithinAt stair d cantorSet 0 := by
  intro hd
  -- The positive sample points belong to the Cantor set and converge to zero without hitting
  -- it.
  have ht : Tendsto (fun n : ℕ => (1/3 : ℝ)^n) atTop (𝓝[cantorSet \ {0}] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), ?_⟩
    refine Eventually.of_forall fun n => ⟨(samples n).1, ?_⟩
    exact (pow_pos (by norm_num : (0:ℝ) < 1/3) n).ne'
  -- A finite derivative would give a finite limit along these samples, whose slopes instead
  -- tend to infinity.
  have hs := (hasDerivWithinAt_iff_tendsto_slope.mp hd).comp ht
  apply not_tendsto_nhds_of_tendsto_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3/2)) d
  simpa only [Function.comp_def, sample_slope] using hs

/-- Pull back any of the supplied Grossman–Katz derivatives along the
staircase. The derivative is read in the output coordinate of the generator. -/
theorem gk_pullback {A B : Type*} {α : GK.Scale A} {β : GK.Scale B}
    {f : A → B} {x : ℝ} {d : B} (hx : x ∈ cantorSet)
    (hf : GK.HasD α β f d (α (stair x))) :
    HasMassDeriv (fun y => β.symm (f (α (stair y)))) (β.symm d) x := by
  -- Decode the output scale to recover an ordinary derivative at the staircase height.
  have h : HasDerivAt (GK.coord α β f) (β.symm d) (stair x) := by
    simpa only [GK.HasD, Equiv.symm_apply_apply] using hf
  exact pullback (g := GK.coord α β f) hx h

/-- No bijective scale can realize this staircase even when restricted to
the Cantor set. Two endpoints share a height. -/
theorem stair_not_injective : ¬ Set.InjOn stair cantorSet := by
  intro hij
  -- The two endpoints of the middle gap have equal heights. Injectivity would identify
  -- distinct numbers.
  have h : stair (1/3) = stair ((2+0)/3) := by
    rw [left le_rfl, right le_rfl, stair_zero le_rfl, stair_one le_rfl, add_zero]
  have := hij (cantor_left one_mem) (cantor_right zero_mem_cantorSet) h
  norm_num at this

/-- The self-similarity exponent solves the two-branch scaling equation.
No Hausdorff dimension theorem is assumed. -/
def exponent : ℝ := Real.log 2 / Real.log 3

/-- Raising three to the chosen exponent gives two by cancellation of the positive logarithm. -/
theorem exponent_identity : (3 : ℝ)^exponent = 2 := by
  have h3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 3)).ne'
  rw [exponent, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3),
    mul_div_cancel₀ _ h3, Real.exp_log (by norm_num)]

/-- The power law is exact along the endpoint sequence. -/
theorem sample_power (n : ℕ) : stair ((1/3 : ℝ)^n) = ((1/3 : ℝ)^n)^exponent := by
  -- Commute the real exponent with the integer power and evaluate it on one third.
  rw [(samples n).2, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/3),
    mul_comm (n : ℝ), Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/3),
    Real.div_rpow (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 3),
    Real.one_rpow, exponent_identity]

/-- Equal endpoint heights force constancy in between, contrary to nearby height changes at any
interior Cantor point. -/
private theorem no_three {x y z : ℝ} (hy : y ∈ cantorSet)
    (hxy : x < y) (hyz : y < z) (h : stair x = stair z) : False := by
  -- Near the middle point find a different height still strictly between the two given inputs.
  haveI := approach_neBot hy
  have hu : ∀ᶠ t in approach y, t ∈ Ioo x z :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hxy hyz)
  have hv : ∀ᶠ t in approach y, stair t ≠ stair y :=
    mem_of_superset self_mem_nhdsWithin fun _ ht => ht.2
  obtain ⟨t, ht, hne⟩ := (hu.and hv).exists
  -- Monotonicity traps both interior heights between equal values, contradicting the choice.
  apply hne
  linarith [stair_mono hxy.le, stair_mono hyz.le,
    stair_mono ht.1.le, stair_mono ht.2.le]

/-- Endpoint pairs have equal height, but they never affect the local
limit. The filter is exactly the usual punctured Cantor neighborhood. -/
theorem approach_eq (x : ℝ) : approach x = 𝓝[cantorSet \ {x}] x := by
  apply le_antisymm
  -- Unequal heights already force distinct inputs.
  · apply nhdsWithin_mono
    exact fun y hy => ⟨hy.1, fun he => hy.2 (congrArg stair he)⟩
  -- For the converse consider points on the left. If an equal height occurs there, restrict to
  -- the smaller interval.
  · have hl : ∀ᶠ y in 𝓝[cantorSet \ {x}] x, y < x → stair y ≠ stair x := by
      by_cases h : ∃ a, a < x ∧ stair a = stair x
      · obtain ⟨a, ha, he⟩ := h
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)]
          with y hy hay
        -- No Cantor point can lie strictly inside that interval. Without a matching height the claim
        -- is automatic.
        exact fun hyx _ => no_three hy.1 hay hyx he
      · exact Eventually.of_forall fun y hy e => h ⟨y,hy,e⟩
    -- The same argument on the right excludes any matching height sufficiently near x.
    have hr : ∀ᶠ y in 𝓝[cantorSet \ {x}] x, x < y → stair y ≠ stair x := by
      by_cases h : ∃ a, x < a ∧ stair a = stair x
      · obtain ⟨a, ha, he⟩ := h
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)]
          with y hy hya
        exact fun hxy _ => no_three hy.1 hxy hya he.symm
      · exact Eventually.of_forall fun y hy e => h ⟨y,hy,e⟩
    -- Every distinct real input lies to one side. Combine both restrictions on a common
    -- neighborhood.
    apply nhdsWithin_le_of_mem
    filter_upwards [self_mem_nhdsWithin, hl, hr] with y hy hyl hyr
    exact ⟨hy.1, (lt_or_gt_of_ne (show y ≠ x from hy.2)).elim hyl hyr⟩

/-- Integrate in the staircase coordinate with any supplied positive
continuous Grossman–Katz weight. Differentiation with respect to unweighted
staircase height recovers the density times the integrand. -/
theorem weighted_mass_FTC (u : GK.Weight) {g : ℝ → ℝ} (hg : Continuous g)
    (a : ℝ) {x : ℝ} (hx : x ∈ cantorSet) :
    HasMassDeriv (fun y => u.integral g (stair a) (stair y))
      (u (stair x) * g (stair x)) x :=
  pullback (g := u.integral g (stair a)) hx (u.firstFTC hg (stair a) (stair x))

/-- The staircase itself cannot be the cumulative mass of any such
strictly positive continuous density, even just on the Cantor support. -/
theorem no_positive_density (u : GK.Weight) : ¬ Set.EqOn u.primitive stair cantorSet := by
  intro h
  -- Equality on the support would transfer injectivity of the strictly increasing primitive to
  -- the staircase.
  apply stair_not_injective
  intro x hx y hy e
  exact u.strictMono_primitive.injective ((h hx).trans (e.trans (h hy).symm))

end CrossMath.Fractal
