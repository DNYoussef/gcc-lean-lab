import GKRelatives.Dimension

/-!
# Comparing positive responses when the global gain is unknown

The two hypotheses may have different gains, each constant across observations.
Normalize the first to one. The instrument errors are relative to each noiseless
reading. Overlap includes equality at the endpoints of the error intervals.

Terms. `Confusable s x z eps` says there is a gain c > 0 and one reading y with, at every index i in
s, y_i within relative error eps of x_i and within relative error eps of c * z_i. So hypothesis x
and hypothesis z (up to an unknown global gain) can produce the same instrument readings. Main
result: on a nonempty finite set s, assume 0 <= eps < 1 and x_i, z_i > 0 for i in s. Then
`confusable_iff` says the pair is confusable iff (1-eps)^2 * x_i * z_j <= (1+eps)^2 * x_j * z_i for
all i, j in s. With r_i = x_i / z_i, dividing out the positive factors gives r_i / r_j <=
((1+eps)/(1-eps))^2 for all i, j, that is, max r / min r <= ((1+eps)/(1-eps))^2. In the
coordinatewise order, max r is the smallest M with x_i <= M z_i at every index, and min r is the
largest m with m z_i <= x_i at every index. The quantity log (max r / min r) is Birkhoff's version
of Hilbert's projective metric between x and z ([LemmensNussbaum2013], Section 2, Eq. (2.3) defines
it through such constants of domination; the coordinate form is our specialization). So x and z are
confusable iff that distance is at most 2 log ((1+eps)/(1-eps)).

The argument. (1) Each reading gives an interval of admissible gains (`intervals`). (2) For a finite
nonempty family of nonempty closed intervals on a line, pairwise intersection implies a common
point: the largest left end exists and is at most every right end. This is the one-dimensional case
of the finite Helly theorem ([WikiHelly2026] states it for convex sets in R^d; the page does not
spell out d = 1); here it is proved directly. (3) The intervals at i and j meet exactly when L_i <=
U_j and L_j <= U_i; the theorem checks both by ranging over all ordered pairs, after clearing the
positive denominators. Consequences: for positive responses and 0 <= eps < 1, a single observation
always admits a common reading (`singleton`). If the full set separates a pair, two indices from
that set already separate it (`two_suffice`); different pairs may need different indices.

Comparison with the literature. We did not find this confusability criterion, with closed relative
error bands, stated in the sources consulted. The sources consulted supply Hilbert's projective
metric and the general statement of Helly's theorem; the closed relative-error criterion here
follows by applying those ideas to the admissible gain intervals. The identification with Hilbert's
projective metric is a restatement, not something proved here. The Lean proof establishes the finite
interval intersection step directly by choosing the largest left endpoint; the cited Helly source
supplies only the general theorem statement, so no published proof was compared.

References
[LemmensNussbaum2013] Bas Lemmens, Roger Nussbaum, "Birkhoff's version of Hilbert's metric and its
  applications in analysis", arXiv preprint, 2013, arXiv:1304.7921.
[WikiHelly2026] Wikipedia contributors, "Helly's theorem", Wikipedia, 2026 (page read, no identifier).
-/

noncomputable section
open Finset
namespace GK.ShapeTest
variable {ι : Type*} {s : Finset ι} {x z : ι → ℝ} {ε : ℝ}

/-- Hypotheses x and z are confusable at relative error eps on the index set s if some gain c > 0 and
some reading y make both consistent: |y i - x i| <= eps * x i and |y i - c * z i| <= eps * (c * z i)
for all i in s. The bands are closed, so touching bands count as overlap. -/
def Confusable (s : Finset ι) (x z : ι → ℝ) (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ y : ι → ℝ, ∀ i ∈ s,
    |y i - x i| ≤ ε * x i ∧ |y i - c * z i| ≤ ε * (c * z i)

/-- An unknown gain corresponds to intersecting closed intervals for its value.
Hypotheses: 0 <= eps < 1 and x, z positive on s. Confusable iff some gain c > 0 lies in every
interval [L_i, U_i] = [(1-eps) x_i / ((1+eps) z_i), (1+eps) x_i / ((1-eps) z_i)]. Forward: (1-eps)
x_i <= y_i <= (1+eps) c z_i gives the lower end, and (1-eps) c z_i <= y_i <= (1+eps) x_i gives the
upper end. Backward: take y_i to be the larger of the two lower endpoints (1-eps) x_i and (1-eps) c
z_i. Each lower endpoint is at most the upper endpoint of its own band because eps >= 0, and the
gain inequalities put each lower endpoint at or below the upper endpoint of the other band, so y_i
lies in both bands. -/
theorem intervals (he : 0 ≤ ε) (he' : ε < 1)
    (hx : ∀ i ∈ s, 0 < x i) (hz : ∀ i ∈ s, 0 < z i) :
    Confusable s x z ε ↔ ∃ c : ℝ, 0 < c ∧ ∀ i ∈ s,
      (1-ε)*x i/((1+ε)*z i) ≤ c ∧ c ≤ (1+ε)*x i/((1-ε)*z i) := by
  have hm : 0 < 1-ε := sub_pos.mpr he'
  have hp : 0 < 1+ε := by positivity
  constructor
  -- Forward direction: read the two absolute-value bounds as two-sided inequalities and solve each
  -- for c.
  · rintro ⟨c,hc,y,hy⟩
    refine ⟨c,hc,fun i hi => ?_⟩
    obtain ⟨h1,h2⟩ := hy i hi
    rw [abs_le] at h1 h2
    rw [div_le_iff₀ (mul_pos hp (hz i hi)), le_div_iff₀ (mul_pos hm (hz i hi))]
    constructor <;> linarith
  -- Take y_i to be the larger of the two lower endpoints, so both lower bounds hold. For each upper
  -- bound, `max_le_iff` reduces the goal to bounding both lower endpoints by that upper endpoint,
  -- and linarith proves the resulting inequalities.
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,fun i => max ((1-ε)*x i) ((1-ε)*(c*z i)), fun i hi => ?_⟩
    obtain ⟨h1,h2⟩ := h i hi
    rw [div_le_iff₀ (mul_pos hp (hz i hi))] at h1
    rw [le_div_iff₀ (mul_pos hm (hz i hi))] at h2
    have a := mul_nonneg he (hx i hi).le
    have b := mul_nonneg he (mul_pos hc (hz i hi)).le
    have p := le_max_left ((1-ε)*x i) ((1-ε)*(c*z i))
    have q := le_max_right ((1-ε)*x i) ((1-ε)*(c*z i))
    rw [abs_le, abs_le]
    refine ⟨⟨by linarith, ?_⟩, ⟨by linarith, ?_⟩⟩
    · rw [sub_le_iff_le_add, max_le_iff]
      constructor <;> linarith
    · rw [sub_le_iff_le_add, max_le_iff]
      constructor <;> linarith

/-- The common-gain uncertainty cancels. The test involves cross-products only, so rational bounds on
the inputs can certify a comparison when the product bounds settle the inequality. Statement: for s
nonempty, 0 <= eps < 1 and x, z positive on s, confusable iff for all i, j in s, (1-eps)^2 x_i z_j
<= (1+eps)^2 x_j z_i. By `intervals` it is the question whether the intervals [L_i, U_i] share a
point. A common gain c gives L_i <= c <= U_j for all i, j, which is the cross-product inequality
after clearing positive denominators. Conversely, if L_i <= U_j for all i, j, the largest left end
L_k lies in every interval. -/
theorem confusable_iff (hs : s.Nonempty) (he : 0 ≤ ε) (he' : ε < 1)
    (hx : ∀ i ∈ s, 0 < x i) (hz : ∀ i ∈ s, 0 < z i) :
    Confusable s x z ε ↔ ∀ i ∈ s, ∀ j ∈ s,
      (1-ε)^2 * x i * z j ≤ (1+ε)^2 * x j * z i := by
  have hm : 0 < 1-ε := sub_pos.mpr he'
  have hp : 0 < 1+ε := by positivity
  let L := fun i => (1-ε)*x i/((1+ε)*z i)
  let U := fun i => (1+ε)*x i/((1-ε)*z i)
  -- L i <= U j iff the cross-multiplied inequality holds (the denominators are positive, so the
  -- direction is kept).
  have eq (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      L i ≤ U j ↔ (1-ε)^2 * x i * z j ≤ (1+ε)^2 * x j * z i := by
    unfold L U
    rw [div_le_div_iff₀ (mul_pos hp (hz i hi)) (mul_pos hm (hz j hj))]
    ring_nf
  rw [intervals he he' hx hz]
  constructor
  · rintro ⟨c,_,hc⟩ i hi j hj
    exact (eq i hi j hj).mp ((hc i hi).1.trans (hc j hj).2)
  -- If every pair of intervals meets, take c = max L, attained at some k: it is >= each L_i by
  -- choice, and <= each U_i because L_k <= U_i.
  · intro h
    obtain ⟨k,hk,hmx⟩ := s.exists_max_image L hs
    exact ⟨L k, div_pos (mul_pos hm (hx k hk)) (mul_pos hp (hz k hk)), fun i hi =>
      ⟨hmx i hi, (eq k hk i hi).mpr (h k hk i hi)⟩⟩

/-- A single observation cannot distinguish the two responses, even at zero noise.
For x_i, z_i > 0 and 0 <= eps < 1, a single observation cannot separate the responses: the gain c =
x_i / z_i makes their noiseless readings agree, so y_i = x_i satisfies both error bounds even at eps
= 0. -/
theorem singleton (i : ι) (he : 0 ≤ ε) (he' : ε < 1) (hx : 0 < x i) (hz : 0 < z i) :
    Confusable {i} x z ε := by
  apply (confusable_iff (singleton_nonempty _) he he' (by simpa) (by simpa)).mpr
  simp only [mem_singleton, forall_eq]
  -- (1-eps)^2 <= (1+eps)^2 because their difference is 4 eps >= 0 (nlinarith); then multiply by x_i
  -- >= 0 and z_i >= 0.
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by nlinarith : (1-ε)^2 ≤ (1+ε)^2) hx.le) hz.le

/-- If two signals can be separated at a given noise level, some two samples
already separate this pair. Different pairs may need different times.
Let s be nonempty, x and z positive on s, and 0 <= eps < 1. If the responses are not confusable on
s, there are two indices in s on which they are already not confusable. Proof: negating the pair
criterion produces a violating pair, and the same pair violates it on the two-point set. -/
theorem two_suffice [DecidableEq ι] (hs : s.Nonempty) (he : 0 ≤ ε) (he' : ε < 1)
    (hx : ∀ i ∈ s, 0 < x i) (hz : ∀ i ∈ s, 0 < z i)
    (h : ¬Confusable s x z ε) :
    ∃ i ∈ s, ∃ j ∈ s, ¬Confusable {i,j} x z ε := by
  rw [confusable_iff hs he he' hx hz] at h
  push_neg at h
  obtain ⟨i,hi,j,hj,h⟩ := h
  -- The pair {i, j} is a subset of s, so the positivity hypotheses restrict to it.
  have sub : ({i,j} : Finset ι) ⊆ s := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact hi
    · exact hj
  refine ⟨i,hi,j,hj,?_⟩
  rw [confusable_iff (insert_nonempty _ _) he he'
    (fun a ha => hx a (sub ha)) (fun a ha => hz a (sub ha))]
  exact fun p => (not_le.mpr h) (p i (by simp) j (by simp))

end GK.ShapeTest
