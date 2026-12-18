import GKRelatives.CantorCalculus
import Mathlib.Analysis.NormedSpace.FunctionSeries

/-!
# Recovering the jumps invisible to Cantor mass differentiation

For points a ≤ b of Cantor's set, integrate a continuous mass derivative
over [a,b] and add the endpoint differences across gaps in [a,b].
The recovery formula below covers absolutely summable jumps, with finite
and time-scale specializations. We do not differentiate an infinite series
of step functions term by term.

What is proved. Let C be Cantor's middle-third set and `stair` its Cantor function (devil's staircase).
A mass derivative of f at x in C is the limit of (f y - f x)/(stair y - stair x) as y tends to x
within C, skipping points with the same staircase value. The two ends of a gap of C have the same
staircase value, so this derivative cannot see how f changes across a gap. For a <= b in C,
`summable_gap_recovery` and `gap_recovery` say: f b - f a equals the integral of the mass derivative
g against the Cantor measure, plus the sum of the gap increments f(sigma u) - f u over the gaps
whose left end u lies in [a,b). Here sigma u is the infimum of the points of C strictly right of u;
if sigma u > u it is the right end of the gap starting at u, and otherwise sigma u = u. Hypotheses:
g is continuous on C, f has mass derivative g at every point of C, and the gap increments are
absolutely summable (this is automatic when f is monotone on C, `monotone_jumps_summable`).
truncation error bars (`gap_truncation`, `bounded_slope_truncation`), a form with Hilger's time-scale
derivative (`mixed_FTC`), and an example (`mixedExample`) whose mass derivative is 1 while the middle
gap carries an arbitrary signed jump.

Idea of the argument. (1) One-sided comparison, `flat_comparison`: assume f has mass derivative 0 on
C and each gap increment of f is at most that of V, which is nondecreasing and continuous on C. Then
f b - f a <= V b - V a. If this fails, let eps be half the excess at b. The points x of C in [a,b]
with f x <= f a + (V x - V a) + eps * (stair x - stair a) form a closed set containing a, so it has
a largest point u. Then u < b, because the staircase allowance at b is at most eps. If u is the left
end of a gap, the gap bound extends the inequality to the right end of the gap. Otherwise a nearby
point of C to the right satisfies the inequality, by the derivative estimate (slope 0 is below eps)
and monotonicity of V. Either way u was not the largest, a contradiction. (2) For summable
increments j, subtract finitely many steps of height j - |j| (which is <= 0) from f, compare the
result with the cumulative sum of |j|, and pass to the limit over the finite sets
(`flat_le_gapSum`). This avoids differentiating an infinite sum term by term. (3) Subtract the mass
integral of g from f: the result has mass derivative 0 and the same gap increments (a mass integral
takes equal values at both ends of a gap). Apply (2) to it and to its negative; the two opposite
inequalities give equality (`summable_gap_recovery`).

Comparison with the literature. Derivatives with respect to a nondecreasing left-continuous function
g, with fundamental theorems, are treated in [Maia2025]; as we read it (Proposition 3.3 there,
recalled from earlier work), a function that is continuous in the sense of g is constant on each
interval where g is constant, so gap jumps are excluded there, not recovered; the sections consulted
did not discuss Cantor derivators. The F^alpha calculus of [Parvate2003] constructs a staircase from
a mass function and integrates using values of f on the fractal set only; we did not work out how
its fundamental theorems (Theorems 54 and 55, which assume f continuous) treat a function with
different values at the two ends of a gap. The cited time-scale overview [WikiTimeScale2026] lists
the Cantor set as an example. At a point u with sigma u > u where f has a mass derivative,
`hilger_gap` proves that the Hilger derivative exists and equals the endpoint difference divided by
the gap width; this quotient follows from the scattered-point theorem in the local Hilger
development, not from the page. In `mixed_FTC`, multiplying the Hilger derivative by that width
recovers the gap increment. We did not find the formula 'mass integral plus summable gap
increments', or the truncation bounds, stated in the sources consulted. Route: no published proof
read; the supremum argument adapts the zero-derivative comparison in CantorCalculus. Caution: the shape
of the formula matches the classical decomposition of a monotone or bounded-variation function
into a continuous part plus a sum of jumps (its saltus function), so the decomposition itself is
not new; what is checked here is the gap-calculus form of it.

References
[Maia2025] Lamiae Maia, F. Adrian F. Tojo, "The Fundamental Theorem of Calculus for Lebesgue-Stieltjes
  integrals involving non-monotonic derivators", arXiv preprint, 2025, arXiv:2509.05247.
[Parvate2003] Abhay Parvate, A. D. Gangal, "Calculus on fractal subsets of real line - I: formulation",
  arXiv preprint, 2003, arXiv:math-ph/0310047.
[WikiTimeScale2026] Wikipedia contributors, "Time-scale calculus", Wikipedia, 2026 (page read, no identifier).
-/

noncomputable section
open Filter Set
open scoped Topology
namespace GK.Fractal

variable {a b x : ℝ} {f g : ℝ → ℝ}

/-- The increment missed by the staircase at a jump. The value is zero
at right-dense points. Each gap has exactly one left endpoint.
For u in the Cantor set, `gapJump f u` is f(sigma u) - f u, the change of f across the gap that
starts at u. A mass derivative cannot see this change. It is 0 when u is not the left end of a gap. -/
def gapJump (f : ℝ → ℝ) (u : ↥cantorSet) : ℝ :=
  f (Hilger.sigma cantorTime u) - f u

/-- Add one height after the point u. A nonzero height will only be
used when u has a strictly larger time-scale successor.
The table j lists gap heights. `gapTerm j u` is the step function that is 0 up to and including u
and equals j u after u. It is the building block of `gapSum`. -/
def gapTerm (j : ↥cantorSet → ℝ) (u : ↥cantorSet) (x : ℝ) : ℝ :=
  if (u : ℝ) < x then j u else 0

/-- The cumulative sum of jumps strictly before x.
At x the term indexed by u is j u if u < x and 0 otherwise. Lean's unordered sum of this family
equals its sum when the family is summable, and is defined to be 0 otherwise. For summable j (the
case used below) it adds up j u over all u in the Cantor set with u < x. -/
def gapSum (j : ↥cantorSet → ℝ) (x : ℝ) : ℝ :=
  ∑' u, gapTerm j u x

variable {j : ↥cantorSet → ℝ}

/-- A single step function has mass derivative 0 at every point x of the Cantor set, provided the height
is 0 at right-dense u (sigma u = u). If u is right-dense the function is identically 0. Otherwise it
is locally constant on the Cantor set near x: no point of the set lies strictly between u and sigma
u. -/
private theorem gapTerm_zero (u : ↥cantorSet)
    (h : Hilger.sigma cantorTime u = u → j u = 0) (hx : x ∈ cantorSet) :
    HasMassDerivAt (gapTerm j u) 0 x := by
  -- The mass derivative is a limit of difference quotients; we show the quotient is eventually 0,
  -- by showing the numerator (value at y minus value at x) is eventually 0 for y in the Cantor set
  -- near x.
  refine hasMass_iff.mpr ⟨hx, tendsto_const_nhds.congr' ?_⟩
  -- Case sigma u = u: u is not the left end of a gap, so j u = 0 by hypothesis and the function is
  -- identically 0.
  rcases (Hilger.le_sigma cantorTime u).eq_or_lt with hσ|hσ
  · simp [gapTerm, h hσ.symm]
  -- Case u < sigma u (u is the left end of a gap). If u < x, then u < y for y near x, so the
  -- function equals the constant j u near x and the numerator is 0. If x <= u, then x < sigma u, so
  -- y < sigma u for y in the set near x; as no point of the set lies strictly between u and sigma
  -- u, y <= u and the function is 0 at y and at x.
  rcases lt_or_ge (u : ℝ) x with hlt|hle
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hlt)] with y hy
    simp [gapTerm, hlt, show (u : ℝ) < y from hy]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hle.trans_lt hσ)),
      self_mem_nhdsWithin] with y hy hyC
    have hn : ¬ (u : ℝ) < y := fun h' =>
      (not_le.mpr (show y < Hilger.sigma cantorTime u from hy))
        (Hilger.sigma_le cantorTime hyC.1 h')
    simp [gapTerm, hn, not_lt.mpr hle]

/-- Assume j u = 0 whenever sigma u = u. The step at u contributes j u to the increment at the gap
indexed by u and 0 to every other increment, so a nonzero step is seen only across the gap that
starts at u. -/
private theorem gapTerm_jump (u v : ↥cantorSet)
    (h : Hilger.sigma cantorTime u = u → j u = 0) :
    gapJump (gapTerm j u) v = if u = v then j u else 0 := by
  rw [gapJump, gapTerm, gapTerm]
  -- Compare u with v. If u < v the step is on at both ends of the gap at v, so the increment is 0.
  -- If u = v the step switches on across the gap starting at u: the increment is j u (or 0 if u is
  -- right-dense, where j u = 0 by hypothesis). If u > v then sigma v <= u, since the next point
  -- after v is no further than u, so the step is off at both ends.
  rcases lt_trichotomy (u : ℝ) (v : ℝ) with hlt|he|hgt
  · have hne : u ≠ v := fun h' => hlt.ne (congrArg Subtype.val h')
    simp [hlt, hlt.trans_le (Hilger.le_sigma cantorTime v), hne]
  · obtain rfl := Subtype.ext he
    rcases (Hilger.le_sigma cantorTime u).eq_or_lt with hσ|hσ
    · simp [h hσ.symm]
    · simp [hσ]
  · have hne : u ≠ v := fun h' => hgt.ne (congrArg Subtype.val h'.symm)
    simp [not_lt.mpr hgt.le, not_lt.mpr (Hilger.sigma_le cantorTime u.2 hgt), hne]

/-- The step takes only the values 0 and j u, so its absolute value is at most |j u|. -/
private theorem gapTerm_bound (j : ↥cantorSet → ℝ) (u : ↥cantorSet) (x : ℝ) :
    ‖gapTerm j u x‖ ≤ |j u| := by
  rw [Real.norm_eq_abs, gapTerm]
  split <;> simp

/-- Summability here is unordered (a limit over finite subsets), so for real terms it implies that the
absolute heights |j u| are summable. Every step value has absolute value at most |j u|, which gives
absolute convergence at each x. -/
private theorem gapTerm_summable (hj : Summable j) (x : ℝ) :
    Summable (fun u => gapTerm j u x) :=
  Summable.of_norm_bounded hj.abs (fun u => gapTerm_bound j u x)

/-- Suppose j is summable and j u = 0 whenever sigma u = u. Each step is locally constant on the Cantor
set (mass derivative 0, hence continuous), and the bounds |j u| give uniform convergence by the
Weierstrass M-test, so the cumulative sum is continuous on the set. -/
private theorem gapSum_cont (hj : Summable j)
    (hz : ∀ u : ↥cantorSet, Hilger.sigma cantorTime u = u → j u = 0) :
    ContinuousOn (gapSum j) cantorSet :=
  continuousOn_tsum (fun u _ hx => (gapTerm_zero u (hz u) hx).continuous)
    hj.abs (fun u x _ => gapTerm_bound j u x)

/-- If j is summable and every height is nonnegative, the cumulative sum is nondecreasing: as x
increases, every active step stays active and only nonnegative terms can be added. -/
private theorem gapSum_mono (hj : Summable j) (hn : ∀ u, 0 ≤ j u) :
    Monotone (gapSum j) := by
  intro x y hxy
  apply (gapTerm_summable hj x).tsum_le_tsum _ (gapTerm_summable hj y)
  intro u
  by_cases h : (u : ℝ) < x
  · simp [gapTerm, h.trans_le hxy, h]
  · simp only [gapTerm, if_neg h]
    split <;> simp [hn]

/-- The cumulative sum has gap increment exactly j v at the gap starting at v, if j is summable and
vanishes at right-dense points. -/
private theorem gapSum_jump (hj : Summable j)
    (hz : ∀ u : ↥cantorSet, Hilger.sigma cantorTime u = u → j u = 0) (v : ↥cantorSet) :
    gapJump (gapSum j) v = j v := by
  -- Write the increment of the sum as the sum of the increments of the terms (both series converge
  -- absolutely, so they may be subtracted termwise). By `gapTerm_jump` the increment of the term u
  -- at the gap v is j v when u = v and 0 otherwise, so a single term survives.
  rw [gapJump, gapSum, gapSum, ← (gapTerm_summable hj _).tsum_sub (gapTerm_summable hj _)]
  change ∑' u, gapJump (gapTerm j u) v = j v
  simp_rw [fun u => gapTerm_jump u v (hz u)]
  rw [tsum_eq_single v (fun u h => if_neg h), if_pos rfl]

/-- If every step height is 0 whenever sigma u = u, a finite sum of step functions has mass derivative 0
at every point of the Cantor set: each step has derivative 0 (`gapTerm_zero`) and mass derivatives
add. -/
private theorem partial_zero (s : Finset ↥cantorSet)
    (hz : ∀ u : ↥cantorSet, Hilger.sigma cantorTime u = u → j u = 0)
    (hx : x ∈ cantorSet) :
    HasMassDerivAt (fun t => ∑ u ∈ s, gapTerm j u t) 0 x := by
  -- Induction on the finite set: the empty sum is the constant 0, whose mass derivative is 0;
  -- adding one step function (mass derivative 0 by `gapTerm_zero`) keeps it 0, since mass
  -- derivatives add.
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, HasMassDerivAt] using
      And.intro hx (Staircase.hasD_const clock cantorSet x 0)
  | @insert u s hu ih =>
    simp only [Finset.sum_insert hu]
    exact ⟨hx, by simpa only [add_zero] using ((gapTerm_zero u (hz u) hx).2.add ih.2)⟩

/-- Assume j u = 0 whenever sigma u = u. A finite sum of steps over the set s has gap increment j v at
each v in s and 0 at every other v. -/
private theorem partial_jump (s : Finset ↥cantorSet)
    (hz : ∀ u : ↥cantorSet, Hilger.sigma cantorTime u = u → j u = 0) (v : ↥cantorSet) :
    gapJump (fun t => ∑ u ∈ s, gapTerm j u t) v =
      if v ∈ s then j v else 0 := by
  -- The increment of a finite sum is the sum of the increments; by `gapTerm_jump` only the term u =
  -- v can contribute, and it does so exactly when v is in the finite set.
  rw [gapJump, ← Finset.sum_sub_distrib]
  change ∑ u ∈ s, gapJump (gapTerm j u) v = _
  simp_rw [fun u => gapTerm_jump u v (hz u)]
  exact Finset.sum_ite_eq' _ _ _


/-- One-sided comparison for mass-flat paths, allowing a continuous monotone
budget V to pay for positive changes at gaps. The supremum argument adapts
the zero-derivative comparison in CantorCalculus.
Hypotheses: f has mass derivative 0 at every point of the Cantor set, V is continuous on the Cantor
set and nondecreasing, and every gap increment of f is at most that of V. Conclusion: f b - f a <= V
b - V a for a <= b in the set. -/
theorem flat_comparison {V : ℝ → ℝ}
    (hd : ∀ x ∈ cantorSet, HasMassDerivAt f 0 x)
    (hc : ContinuousOn V cantorSet) (hm : Monotone V)
    (hJ : ∀ u, gapJump f u ≤ gapJump V u)
    (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a ≤ b) :
    f b - f a ≤ V b - V a := by
  -- Suppose the inequality fails and let eps be half the excess. Look for the last point u of the
  -- Cantor set in [a,b] where f stays below the budget line f a + (V x - V a) + eps * (stair x -
  -- stair a). The contradiction is that one can always go a little further right.
  by_contra! h
  let ε := ((f b - f a) - (V b - V a)) / 2
  have he : 0 < ε := half_pos (sub_pos.mpr h)
  let S := {x | x ∈ cantorSet ∩ Icc a b ∧
    f x ≤ f a + (V x - V a) + ε * (stair x - stair a)}
  -- Both sides are continuous on the closed set C meet [a,b]. The points where the left side is at
  -- most the right side form a closed subset, since the difference of the two sides is continuous
  -- and must be at most 0.
  have hf : ContinuousOn f (cantorSet ∩ Icc a b) :=
    (show ContinuousOn f cantorSet from fun x hx => (hd x hx).continuous).mono inter_subset_left
  have hl : ContinuousOn (fun x => f a + (V x - V a) + ε * (stair x - stair a))
      (cantorSet ∩ Icc a b) :=
    (continuousOn_const.add ((hc.mono inter_subset_left).sub continuousOn_const)).add
      (continuous_const.mul (stair_cont.sub continuous_const)).continuousOn
  have hS : IsClosed S :=
    (isClosed_cantorSet.inter isClosed_Icc).isClosed_le hf hl
  -- S contains a and is bounded by b, so u = sup S exists, and it lies in S because S is closed.
  have hn : S.Nonempty := ⟨a,⟨ha,left_mem_Icc.mpr hab⟩,by simp⟩
  have hu : BddAbove S := ⟨b,fun _ hy => hy.1.2.2⟩
  let u := sSup S
  have hs : u ∈ S := hS.csSup_mem hn hu
  have huC := hs.1.1
  have hau := hs.1.2.1
  have hline := hs.2
  -- u < b. If u = b, then b would lie in S, but there f b - f a - (V b - V a) = 2 * eps is larger
  -- than eps >= eps * (stair b - stair a), because the staircase takes values in [0,1].
  have hub : u < b := by
    refine lt_of_le_of_ne hs.1.2.2 ?_
    intro heq
    rw [heq] at hline
    have hh : ε*(stair b - stair a) ≤ ε :=
      mul_le_of_le_one_right he.le (by linarith [(stair_range b).2,(stair_range a).1])
    linarith [show 2*ε = f b - f a - (V b - V a) by unfold ε; ring]
  -- It now suffices to find a point of S strictly to the right of u, which contradicts u = sup S.
  suffices ∃ v ∈ S, u < v by
    obtain ⟨v,hv,huv⟩ := this
    exact (not_le.mpr huv) (le_csSup hu hv)
  rcases (Hilger.le_sigma cantorTime u).eq_or_lt with hσ|hσ
  -- Case sigma u = u (u right-dense) and u < b: points of the set strictly right of u approach u.
  -- At sufficiently close such v < b, the staircase values differ (`eventually_vary`) and the
  -- quotient is below eps by the derivative hypothesis; stair v - stair u > 0 by monotonicity.
  -- Multiply through, and use V v >= V u, to get v in S.
  · haveI := Hilger.right_dense cantorTime hb hub hσ.symm
    have hsub : 𝓝[cantorTime.carrier ∩ Ioi u] u ≤ 𝓝[cantorSet \ {u}] u :=
      nhdsWithin_mono u (fun _ hy => ⟨hy.1, (show u < _ from hy.2).ne'⟩)
    have hslp := ((hasMass_iff.mp (hd u huC)).2.mono_left hsub).eventually (gt_mem_nhds he)
    have hn' := (eventually_vary u).filter_mono hsub
    obtain ⟨v,⟨⟨⟨hv,hv'⟩,hvb⟩,hne⟩,hsl⟩ :=
      (((eventually_mem_nhdsWithin.and
        (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hub))).and hn').and hslp).exists
    change u < v at hv'
    change v < b at hvb
    have hp := sub_pos.mpr (lt_of_le_of_ne (stair_mono hv'.le) (Ne.symm hne))
    have hh : f v - f u < ε * (stair v - stair u) := (div_lt_iff₀ hp).mp hsl
    exact ⟨v,⟨⟨hv,hau.trans hv'.le,hvb.le⟩,by linarith [hm hv'.le]⟩,hv'⟩
  -- Case u < sigma u (u is the left end of a gap): jump across the gap to v = sigma u. The gap
  -- hypothesis bounds the increment of f by that of V, and the staircase is the same at u and sigma
  -- u, so v lies in S; also v <= b because b is in the set and u < b.
  · have hgap : f (Hilger.sigma cantorTime u) - f u ≤
        V (Hilger.sigma cantorTime u) - V u := hJ ⟨u,huC⟩
    exact ⟨Hilger.sigma cantorTime u,
      ⟨⟨Hilger.sigma_mem cantorTime huC,hau.trans hσ.le,Hilger.sigma_le cantorTime hb hub⟩,by
        rw [jump_same_mass u]
        linarith⟩,hσ⟩


/-- The cumulative sum is linear in the table of heights, for summable tables. -/
private theorem gapSum_sub {k : ↥cantorSet → ℝ} (hj : Summable j) (hk : Summable k) (x : ℝ) :
    gapSum (fun u => j u - k u) x = gapSum j x - gapSum k x := by
  -- Subtract the two series termwise (both are absolutely summable), then check the termwise
  -- identity: the step of j - k at u is the step of j minus the step of k.
  simp only [gapSum]
  rw [← (gapTerm_summable hj x).tsum_sub (gapTerm_summable hk x)]
  apply tsum_congr
  intro u
  simp only [gapTerm]
  split <;> simp

/-- If f has mass derivative 0 on the Cantor set and its gap increments form the summable table j, then
f b - f a <= gapSum j b - gapSum j a for a <= b in the set. Only this one-sided bound is proved
here; `summable_gap_recovery` obtains equality. See the header, step (2). -/
private theorem flat_le_gapSum (hd : ∀ x ∈ cantorSet, HasMassDerivAt f 0 x)
    (hj : Summable j) (he : ∀ u, gapJump f u = j u)
    (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a ≤ b) :
    f b - f a ≤ gapSum j b - gapSum j a := by
  -- Split j = k + m with k = |j| >= 0 and m = j - |j| <= 0. Subtract the m-steps at finitely many
  -- gaps; the remaining increment is k at each selected gap and at most k at every other gap, so
  -- the cumulative sum of k supplies the comparison bound.
  let k := fun u => |j u|
  let m := fun u => j u - k u
  have hk : Summable k := hj.abs
  have hm : Summable m := hj.sub hk
  -- At a right-dense point the increment of f is f u - f u = 0, so j, k and m all vanish there; the
  -- step lemmas need this.
  have hz (u : ↥cantorSet) (h : Hilger.sigma cantorTime u = u) : j u = 0 := by
    rw [← he, gapJump, h, sub_self]
  have hkz (u : ↥cantorSet) (h : Hilger.sigma cantorTime u = u) : k u = 0 := by
    simp [k, hz u h]
  have hmz (u : ↥cantorSet) (h : Hilger.sigma cantorTime u = u) : m u = 0 := by
    simp [m, hz u h, hkz u h]
  -- Key estimate: (f b - gapSum m b) - (f a - gapSum m a) <= gapSum k b - gapSum k a. Use
  -- `flat_comparison` with each finite sum of m-steps. As the finite subsets grow by inclusion, the
  -- sums at a and b converge to gapSum m a and gapSum m b (`le_of_tendsto`). Every finite
  -- comparison has the same upper bound, so the limit has it too.
  have hlim : (f b - gapSum m b) - (f a - gapSum m a) ≤ gapSum k b - gapSum k a := by
    refine le_of_tendsto
      (((gapTerm_summable hm b).hasSum.const_sub (f b)).sub
        ((gapTerm_summable hm a).hasSum.const_sub (f a))) ?_
    refine Eventually.of_forall (fun s => ?_)
    let p := fun x => ∑ u ∈ s, gapTerm m u x
    have hd' (x : ℝ) (hx : x ∈ cantorSet) :
        HasMassDerivAt (fun t => f t - p t) 0 x := by
      simpa only [sub_zero] using (hd x hx).sub (partial_zero s hmz hx)
    apply flat_comparison hd' (gapSum_cont hk hkz) (gapSum_mono hk (fun u => abs_nonneg _))
      _ ha hb hab
    intro u
    rw [gapSum_jump hk hkz]
    have hp : gapJump (fun t => f t - p t) u = gapJump f u - gapJump p u := by
      simp only [gapJump]
      ring
    rw [hp, he, show gapJump p u = _ from partial_jump s hmz u]
    split
    · exact le_of_eq (sub_sub_cancel _ _)
    · rw [sub_zero]
      exact le_abs_self _
  -- gapSum is linear, so gapSum m = gapSum j - gapSum k; substituting this into the key estimate
  -- gives the claim.
  rw [show gapSum m b = _ from gapSum_sub hj hk b, show gapSum m a = _ from gapSum_sub hj hk a] at hlim
  linarith

/-- Absolute summability of the jumps suffices for exact recovery.
No differentiability of the infinite cumulative jump sum is assumed.
Statement: for a <= b in the Cantor set, with g continuous on the set, f mass differentiable with
derivative g, and summable gap increments, f b - f a = massIntegral g a b + (gapSum of the
increments at b minus at a). Proof: subtract the mass integral of g, apply `flat_le_gapSum` to the
difference and to its negative. -/
theorem summable_gap_recovery (hg : ContinuousOn g cantorSet)
    (hd : ∀ x ∈ cantorSet, HasMassDerivAt f (g x) x)
    (hj : Summable (gapJump f)) (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a ≤ b) :
    f b - f a = massIntegral g a b + (gapSum (gapJump f) b - gapSum (gapJump f) a) := by
  -- Remove the integrated part: h = f - (mass integral of g from a) has mass derivative g - g = 0
  -- (fundamental theorem for the mass integral), and the same gap increments as f, because the mass
  -- integral takes equal values at the two ends of every gap (`compatible_iff_jumps`).
  let h := fun t => f t - massIntegral g a t
  have hd' (x : ℝ) (hx : x ∈ cantorSet) : HasMassDerivAt h 0 x := by
    simpa only [sub_self] using (hd x hx).sub (firstFTC hg a hx)
  have he (u : ↥cantorSet) : gapJump h u = gapJump f u := by
    have hp := compatible_iff_jumps.mp (mass_primitive_compatible hg a) u u.2
    simp only [h, gapJump, ← hp]
    ring
  have hup := flat_le_gapSum hd' hj he ha hb hab
  -- Lower bound: apply the same lemma to -h, which has mass derivative 0 and gap increments -j,
  -- then flip the sign. The two bounds together are an equality.
  have hd'' (x : ℝ) (hx : x ∈ cantorSet) : HasMassDerivAt (fun t => 0 - h t) 0 x := by
    exact ⟨hx, by simpa only [sub_zero] using
      (Staircase.hasD_const clock cantorSet x 0).sub (hd' x hx).2⟩
  have hn (u : ↥cantorSet) : gapJump (fun t => 0 - h t) u = -gapJump f u := by
    rw [← he u]
    simp only [gapJump]
    ring
  have hdown := flat_le_gapSum hd'' hj.neg hn ha hb hab
  have hneg (x : ℝ) : gapSum (fun u => -gapJump f u) x = -gapSum (gapJump f) x := by
    rw [gapSum, gapSum, ← tsum_neg]
    apply tsum_congr
    intro u
    simp only [gapTerm]
    split <;> simp
  rw [hneg, hneg] at hdown
  -- The interval integral with both limits equal to a is 0. Hence h b - h a = f b - f a -
  -- massIntegral g a b, and the two bounds give equality by linear arithmetic.
  have hflat : massIntegral g a a = 0 := by simp [massIntegral]
  dsimp only [h] at hup hdown
  linarith


/-- The gap contributions for an oriented interval with a ≤ b.
The jump at a belongs to the interval, and the jump at b does not.
When a < b the jump at a is included and the jump at b is excluded; when a = b every contribution is
0. Concretely, it is the gap increment of f at u if a <= u < b, and 0 otherwise. -/
def gapOn (f : ℝ → ℝ) (a b : ℝ) (u : ↥cantorSet) : ℝ :=
  if a ≤ (u : ℝ) ∧ (u : ℝ) < b then gapJump f u else 0

/-- Restricting a summable table of gap increments to a window keeps it summable (bounded in absolute
value by the original). -/
theorem gapOn_summable (hj : Summable (gapJump f)) (a b : ℝ) : Summable (gapOn f a b) := by
  apply Summable.of_norm_bounded hj.abs
  intro u
  rw [Real.norm_eq_abs, gapOn]
  split <;> simp

/-- The recovery formula of `summable_gap_recovery`, with the correction written as a sum over the gaps
whose left end lies in [a,b), for a <= b in the Cantor set. The conversion uses the identity [u < b]
j - [u < a] j = [a <= u < b] j for a <= b. -/
theorem gap_recovery (hg : ContinuousOn g cantorSet)
    (hd : ∀ x ∈ cantorSet, HasMassDerivAt f (g x) x)
    (hj : Summable (gapJump f)) (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a ≤ b) :
    f b - f a = massIntegral g a b + ∑' u, gapOn f a b u := by
  -- Start from the cumulative form and merge the two series into one, term by term.
  rw [summable_gap_recovery hg hd hj ha hb hab, gapSum, gapSum,
    ← (gapTerm_summable hj b).tsum_sub (gapTerm_summable hj a)]
  congr 1
  apply tsum_congr
  intro u
  -- Termwise: for u < a both steps are on, so the difference is 0 and u is outside the window; for
  -- u >= a the step at a is off, so the difference is the step at b, which is the increment if u <
  -- b and 0 otherwise.
  rcases lt_or_ge (u : ℝ) a with h|h
  · simp [gapTerm, h, h.trans_le hab, gapOn, not_le.mpr h]
  · simp [gapTerm, gapOn, h, not_lt.mpr h]

/-- The gap correction needs values only on the active gaps: it is a finite sum if all increments
outside s vanish, and a finite superset of the nonzero jumps works just as well. Under the mass-
derivative hypotheses, f b - f a is the mass integral of g plus the sum of the increments indexed by
s whose left ends lie in [a,b). The set s may include indices where the increment is zero. -/
theorem finite_gap_recovery (hg : ContinuousOn g cantorSet)
    (hd : ∀ x ∈ cantorSet, HasMassDerivAt f (g x) x)
    (s : Finset ↥cantorSet) (hs : ∀ u ∉ s, gapJump f u = 0)
    (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a ≤ b) :
    f b - f a = massIntegral g a b +
      ∑ u ∈ s.filter (fun u : ↥cantorSet => a ≤ (u : ℝ) ∧ (u : ℝ) < b), gapJump f u := by
  rw [gap_recovery hg hd (summable_of_ne_finset_zero hs) ha hb hab, Finset.sum_filter]
  exact congrArg (_ + ·) (tsum_eq_sum (fun u hu => by simp [gapOn, hs u hu]))

/-- Keeping finitely many jumps incurs at most the omitted total variation
of the jumps within this interval.
Under the hypotheses of `gap_recovery`, retain only the gap increments indexed by the finite set s.
Subtracting this approximation from the exact formula leaves the sum of the omitted increments with
left ends in [a,b). The triangle inequality bounds its absolute value by the sum of their absolute
values. -/
theorem gap_truncation (hg : ContinuousOn g cantorSet)
    (hd : ∀ x ∈ cantorSet, HasMassDerivAt f (g x) x)
    (hj : Summable (gapJump f)) (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a ≤ b)
    (s : Finset ↥cantorSet) :
    |f b - f a - (massIntegral g a b + ∑ u ∈ s, gapOn f a b u)| ≤
      ∑' u : ↥(s : Set ↥cantorSet)ᶜ, |gapOn f a b u| := by
  have h := gapOn_summable hj a b
  rw [gap_recovery hg hd hj ha hb hab, ← h.sum_add_tsum_compl (s := s),
    add_sub_add_left_eq_sub, add_sub_cancel_left]
  simpa only [Real.norm_eq_abs, Function.comp_apply] using
    norm_tsum_le_tsum_norm (h.subtype (s : Set ↥cantorSet)ᶜ).norm

/-- Hilger slopes need only be known at strictly right-scattered points.
There is no hypothesis on their existence at right-dense points.
Let a <= b be in the Cantor set. Suppose g is continuous on the set, f has mass derivative g there,
f has Hilger slope D u wherever sigma u > u, and the family (sigma u - u) * D u is absolutely
summable. Then f b - f a = massIntegral g a b plus the sum, over gaps with left end in [a,b), of
graininess (sigma u - u) times D u. At a right-scattered point the increment equals graininess times
the Hilger slope; at points with sigma u = u the graininess is 0 and the term is 0. -/
theorem mixed_FTC {D : ℝ → ℝ} (hg : ContinuousOn g cantorSet)
    (hd : ∀ x ∈ cantorSet, HasMassDerivAt f (g x) x)
    (hD : ∀ x ∈ cantorSet, x < Hilger.sigma cantorTime x → Hilger.HasDelta cantorTime f (D x) x)
    (hj : Summable (fun u : ↥cantorSet => Hilger.grain cantorTime u * D u))
    (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a ≤ b) :
    f b - f a = massIntegral g a b + ∑' u : ↥cantorSet,
      if a ≤ (u : ℝ) ∧ (u : ℝ) < b then Hilger.grain cantorTime u * D u else 0 := by
  -- Identify the gap increments with graininess times D. At right-dense u both sides are 0
  -- (graininess 0). At a gap's left end the Hilger slope satisfies f(sigma u) = f u + grain u * D
  -- u, which is the increment.
  have he : gapJump f = fun u : ↥cantorSet => Hilger.grain cantorTime u * D u := by
    funext u
    rcases (Hilger.le_sigma cantorTime u).eq_or_lt with h|h
    · simp [gapJump, Hilger.grain, ← h]
    · simp [gapJump, (hD u u.2 h).jump]
  rw [← he] at hj
  rw [gap_recovery hg hd hj ha hb hab]
  simp only [gapOn, he]

/-- Such a Hilger derivative at a true jump is fixed by the given endpoint
values. Its existence is automatic from mass differentiability.
So the Hilger slope at a left gap end exists as soon as f has a mass derivative there (mass
differentiability gives continuity within the set), and its value is the difference quotient across
the gap. Hypothesis: x < sigma x. -/
theorem hilger_gap {d : ℝ} (hd : HasMassDerivAt f d x) (h : x < Hilger.sigma cantorTime x) :
    Hilger.HasDelta cantorTime f
      ((f (Hilger.sigma cantorTime x) - f x) / Hilger.grain cantorTime x) x :=
  Hilger.scattered_quotient hd.1 h.ne' hd.continuous


/-- For a monotone path the disjoint gap increments spend at most the
total increment. This also controls gap widths by taking the identity.
Statement: for f nondecreasing on the Cantor set and a finite set s of gaps lying inside [a,b] (left
end >= a, right end <= b), the increments add up to at most f b - f a. Proof: induction removing the
rightmost gap. -/
theorem sum_gap_le (hf : MonotoneOn f cantorSet)
    (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a ≤ b) (s : Finset ↥cantorSet)
    (hs : ∀ u ∈ s, a ≤ (u : ℝ) ∧ Hilger.sigma cantorTime u ≤ b) :
    ∑ u ∈ s, gapJump f u ≤ f b - f a := by
  -- Induct on the gaps, peeling off the rightmost one u. The others end at or before u, so by
  -- induction they contribute at most f u - f a; the gap at u adds f(sigma u) - f u; and f(sigma u)
  -- <= f b by monotonicity, since sigma u <= b.
  induction s using Finset.induction_on_max generalizing b with
  | h0 =>
    rw [Finset.sum_empty]
    exact sub_nonneg.mpr (hf ha hb hab)
  | step u s hlt ih =>
    have hu := hs u (Finset.mem_insert_self _ _)
    have hrec := ih u.2 hu.1 (fun v hv =>
      ⟨(hs v (Finset.mem_insert_of_mem hv)).1, Hilger.sigma_le cantorTime u.2 (hlt v hv)⟩)
    rw [Finset.sum_insert (fun hu' => lt_irrefl _ (hlt u hu')), gapJump]
    have hle := hf (Hilger.sigma_mem cantorTime u.2) hb hu.2
    linarith

/-- A function nondecreasing on the Cantor set has summable gap increments: they are nonnegative and
every finite partial sum is at most f 1 - f 0, by `sum_gap_le` on [0,1]. -/
theorem monotone_jumps_summable (hf : MonotoneOn f cantorSet) :
    Summable (gapJump f) := by
  -- A series of nonnegative terms converges when its finite partial sums are bounded. The bound is
  -- f 1 - f 0 by `sum_gap_le`, since the Cantor set lies in [0,1].
  apply summable_of_sum_le (c := f 1 - f 0)
  · exact fun u => sub_nonneg.mpr
      (hf u.2 (Hilger.sigma_mem cantorTime u.2) (Hilger.le_sigma cantorTime u))
  · exact fun s => sum_gap_le hf zero_mem_cantorSet one_mem zero_le_one s (fun u _ =>
      ⟨(cantorSet_subset_unitInterval u.2).1,
        (cantorSet_subset_unitInterval (Hilger.sigma_mem cantorTime u.2)).2⟩)

/-- Width of the relevant gap, or zero if the left endpoint is outside [a,b).
For u in [a,b) the value is the graininess sigma u - u; outside [a,b) it is 0. -/
def gapWidth (a b : ℝ) (u : ↥cantorSet) : ℝ :=
  if a ≤ (u : ℝ) ∧ (u : ℝ) < b then Hilger.grain cantorTime u else 0

/-- Inside the window the width is sigma u - u >= 0, and outside the window it is 0. -/
theorem gapWidth_nonneg (a b : ℝ) (u : ↥cantorSet) : 0 ≤ gapWidth a b u := by
  rw [gapWidth]
  split
  · exact Hilger.grain_nonneg _ _
  · exact le_rfl

/-- The total width of finitely many gaps inside the window is at most b - a: this is `sum_gap_le`
applied to the identity function, whose gap increment is the gap width. -/
theorem gapWidth_sum_le (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a ≤ b)
    (s : Finset ↥cantorSet) : ∑ u ∈ s, gapWidth a b u ≤ b - a := by
  -- Keep only the gaps whose left end lies in [a,b); they satisfy the hypotheses of `sum_gap_le`
  -- (right end sigma u <= b, since b is in the set and u < b), and the others have width 0 in
  -- `gapWidth`.
  let t := s.filter (fun u : ↥cantorSet => a ≤ (u : ℝ) ∧ (u : ℝ) < b)
  have ht (u) (hu : u ∈ t) : a ≤ (u : ℝ) ∧ Hilger.sigma cantorTime u ≤ b := by
    have hm := (Finset.mem_filter.mp hu).2
    exact ⟨hm.1, Hilger.sigma_le cantorTime hb hm.2⟩
  have h := sum_gap_le (f := fun x => x) (fun _ _ _ _ h => h) ha hb hab t ht
  simpa only [t, Finset.sum_filter, gapJump, gapWidth, Hilger.grain] using h

/-- A bound on the absolute Hilger slopes gives a computable error bar
from finitely many jumps and their widths.
Let a <= b be in the Cantor set. Suppose g is continuous on the set and is the mass derivative of f
there. If every gap increment has absolute value at most K times its width, with K >= 0, the
absolute truncation error from keeping the gaps in the finite set s is at most K times the total
width of the omitted gaps in [a,b). This is at most K * (b - a - the sum of the kept widths), the
subtraction taken before multiplication by K. -/
theorem bounded_slope_truncation {K : ℝ} (hK : 0 ≤ K)
    (hg : ContinuousOn g cantorSet) (hd : ∀ x ∈ cantorSet, HasMassDerivAt f (g x) x)
    (hlip : ∀ u : ↥cantorSet, |gapJump f u| ≤ K * Hilger.grain cantorTime u)
    (ha : a ∈ cantorSet) (hb : b ∈ cantorSet) (hab : a ≤ b)
    (s : Finset ↥cantorSet) :
    |f b - f a - (massIntegral g a b + ∑ u ∈ s, gapOn f a b u)| ≤
      K * (b - a - ∑ u ∈ s, gapWidth a b u) := by
  -- Widths are summable because the identity function is monotone (`monotone_jumps_summable`);
  -- hence the increments are summable too, by comparison with K times the width.
  have hσ : Summable (fun u : ↥cantorSet => Hilger.grain cantorTime u) :=
    monotone_jumps_summable (f := fun x => x) (fun _ _ _ _ h => h)
  have hj : Summable (gapJump f) :=
    Summable.of_norm_bounded (hσ.mul_left K) (fun u => by rw [Real.norm_eq_abs]; exact hlip u)
  apply (gap_truncation hg hd hj ha hb hab s).trans
  -- The total width in the window is at most b - a. Subtract the retained widths to bound the
  -- omitted widths by b - a minus the retained widths.
  have hw : Summable (gapWidth a b) :=
    summable_of_sum_le (gapWidth_nonneg a b) (gapWidth_sum_le ha hb hab)
  have hbound : ∑' u, gapWidth a b u ≤ b - a :=
    hw.tsum_le_of_sum_le (gapWidth_sum_le ha hb hab)
  rw [← hw.sum_add_tsum_compl (s := s)] at hbound
  have htail : ∑' u : ↥(s : Set ↥cantorSet)ᶜ, gapWidth a b u ≤ b - a - ∑ u ∈ s, gapWidth a b u :=
    le_sub_iff_add_le'.mpr hbound
  -- It remains to compare the omitted increments termwise: |gapOn u| <= K * gapWidth u (inside the
  -- window by the slope bound, and 0 = 0 outside), then sum over the complement of s.
  apply le_trans _ (mul_le_mul_of_nonneg_left htail hK)
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum ?_
    (((gapOn_summable hj a b).subtype (s : Set ↥cantorSet)ᶜ).abs)
    ((hw.subtype (s : Set ↥cantorSet)ᶜ).mul_left K)
  intro u
  simp only [Function.comp_apply, gapOn, gapWidth]
  split
  · exact hlip _
  · simp


/-- The same path can carry both kinds of variation. Its mass derivative
is identically one, while the middle gap carries an arbitrary signed jump.
Here stair is the Cantor function and step is 0 left of 1/2 and 1 from 1/2 on; 1/2 lies in the
middle gap. -/
def mixedExample (k x : ℝ) : ℝ := stair x + step x * k

/-- At every point of the Cantor set the example has mass derivative 1: stair contributes 1, and step
times the constant k contributes 0 * k + step * 0 = 0 (step has mass derivative 0 on the set). -/
theorem mixedExample_mass (k : ℝ) (hx : x ∈ cantorSet) :
    HasMassDerivAt (mixedExample k) 1 x := by
  refine ⟨hx, ?_⟩
  have hd := (mass_stair hx).2.add
    ((zero_step hx).2.mul (Staircase.hasD_const clock cantorSet x k))
  simpa only [mixedExample, zero_mul, mul_zero, add_zero] using hd

/-- At the left end 1/3 of the middle gap the example has Hilger slope 3k: the increment across the gap
is k and the gap width is 1/3, so the slope is k/(1/3). -/
theorem mixedExample_delta (k : ℝ) :
    Hilger.HasDelta cantorTime (mixedExample k) (3*k) (1/3) := by
  have hx : (1:ℝ)/3 ∈ cantorSet := left_mem one_mem
  have hσ : Hilger.sigma cantorTime (1/3) ≠ 1/3 := by rw [middle_jump]; norm_num
  -- At 1/3 the next Cantor point is 2/3. To prove that 3k is the Hilger derivative, it suffices to
  -- prove continuity within the Cantor set at 1/3 and that the increment across the gap is its
  -- width times 3k.
  refine (Hilger.scattered_iff (T := cantorTime) hx hσ).mpr
    ⟨(mixedExample_mass k hx).continuous, ?_⟩
  -- Increment across the middle gap: the staircase has the same value at 1/3 and 2/3, while step
  -- jumps from 0 (since 1/3 < 1/2) to 1 (since 2/3 >= 1/2), so the increment is k = (1/3) * (3k).
  rw [mixedExample, mixedExample, jump_same_mass, Hilger.grain, middle_jump]
  norm_num [step]
  ring

/-- Both sides equal 1 + k: the mass integral of 1 over [0,1] is 1, and the middle gap contributes (1/3)
* (3k) = k. This exhibits a signed jump of arbitrary size k that the mass derivative cannot see. -/
theorem mixedExample_recovery (k : ℝ) :
    mixedExample k 1 - mixedExample k 0 =
      massIntegral (fun _ => 1) 0 1 + Hilger.grain cantorTime (1/3) * (3*k) := by
  -- Every gap increment outside the middle gap is 0. The increment at its left end u = 1/3 is k.
  let u : ↥cantorSet := ⟨1/3, left_mem one_mem⟩
  have hu : ∀ v ∉ ({u} : Finset ↥cantorSet), gapJump (mixedExample k) v = 0 := by
    intro v hv
    have hne : (v : ℝ) ≠ 1/3 := fun h => hv (Finset.mem_singleton.mpr (Subtype.ext h))
    -- Any other gap lies entirely left of 1/2 (left end below 1/3) or entirely right of it (left
    -- end at least 2/3), so step has the same value at both ends and the increment is 0.
    rw [gapJump, mixedExample, mixedExample, jump_same_mass]
    rcases lt_or_gt_of_ne hne with h|h
    · have hσ := Hilger.sigma_le cantorTime u.2 h
      change Hilger.sigma cantorTime v ≤ 1/3 at hσ
      simp only [step, if_pos (show (v : ℝ) < 1/2 by linarith),
        if_pos (show Hilger.sigma cantorTime v < 1/2 by linarith), sub_self]
    · have hg := Hilger.sigma_le cantorTime v.2 h
      rw [middle_jump] at hg
      have hvσ := Hilger.le_sigma cantorTime v
      simp only [step, if_neg (show ¬ (v : ℝ) < 1/2 by linarith),
        if_neg (show ¬ Hilger.sigma cantorTime v < 1/2 by linarith), sub_self]
  have hj : gapJump (mixedExample k) u = Hilger.grain cantorTime (1/3) * (3*k) := by
    change mixedExample k (Hilger.sigma cantorTime (1/3)) - mixedExample k (1/3) = _
    rw [(mixedExample_delta k).jump, add_sub_cancel_left]
  -- Apply the finite recovery formula with the single gap u, then evaluate the sum.
  rw [finite_gap_recovery (g := fun _ => 1) continuousOn_const
      (fun x hx => mixedExample_mass k hx) {u} hu zero_mem_cantorSet one_mem zero_le_one]
  simp [Finset.sum_filter, hj, show (0:ℝ) ≤ u.val by dsimp [u]; norm_num,
    show u.val < (1:ℝ) by dsimp [u]; norm_num]

end GK.Fractal
