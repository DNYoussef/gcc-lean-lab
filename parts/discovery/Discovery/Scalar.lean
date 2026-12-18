import Discovery.Binary

/-! A sharp entropy estimate on finite probability spaces. The secant of
x log x reduces the whole problem to the binary inequality.

What is proved, in plain words. Write phi(x) = x log x. For a positive function f and a probability
law p on a finite set s, `gap s p f` = sum p phi(f) - phi(sum p f) is the Jensen gap of the convex
function phi. Jensen's inequality says the gap is nonnegative (not stated as a lemma here). When f =
u is a density with mean 1, phi(1) = 0 and the gap is the relative entropy H = sum p u log u.
* `gap_lt`: if a^2 <= f <= b^2 on s with 0 < a < b, then 2 gap < (b - a)^2.
* `gap_control`: for f > 0 on s, if (sqrt (f i) - sqrt (f j))^2 <= A for all i, j in s, then 2 gap
  <= A, and 2 gap = A forces A = 0.
* `entropy_control`: for a normalized density u whose square root has squared oscillation at most A
  on s, 2 H <= A, and equality forces A = 0. `entropy_le_half_osc` gives the inequality alone. The
  older estimate `GK.EntropyMixing.entropy_le_osc` states H <= A; this file gains the factor 2.

Idea of the argument. phi is convex, so on [a^2, b^2] it lies below its chord. Write each value as f
i = r i b^2 + q i a^2 with r i, q i >= 0 and r i + q i = 1. Then phi (f i) <= r i phi (b^2) + q i
phi (a^2). Averaging with the weights p turns the gap into at most the gap of a two-point law (P, Q)
on the values b^2 and a^2, whose mean is the same as the mean of f. The binary inequality
`binary_strict` (file `Discovery.Binary`) bounds twice that two-point gap by (b - a)^2 for every
weight. Take a and b to be the square roots of the smallest and largest value of f. If f is constant
the gap and the oscillation are both 0, which settles the equality case. Sharpness of the factor 2:
on two points of weight 1/2 with density values 1 - t and 1 + t, both 2 H and the squared
oscillation (sqrt (1 + t) - sqrt (1 - t))^2 equal t^2 up to terms of order t^4.

Comparison with the literature. Example 3.8, formula (3.11) of [BobkovTetali2006] gives the sharp
log-Sobolev constant for a biased Bernoulli law, credited there to Diaconis and Saloff-Coste. Lemma
4.1 of [ChafaiMalrieu2010] states the explicit two-point inequality (see `Discovery.Binary`). Our
`binary_strict` gives a strict bound with the uniform coefficient 1/2 for distinct positive
endpoints, for every weight. We did not find the statement that, on any finite probability space,
the entropy of a density is at most half the squared oscillation of its square root, in the sources
consulted. The chord step is the elementary fact that a convex function lies below its chord.
Searches tried: entropy bounded by the oscillation of the square root; Ent(f^2) against (max f - min
f)^2; Jensen gap of x log x bounded by the extreme values. The closest page opened is
[Dragomir2003], Section 4, Theorem 5 (4.6): a converse Jensen bound for the Shannon entropy of a
probability vector in terms of its largest and smallest entries. Dragomir bounds the same relative
entropy in the special case of a uniform reference law (p i = 1/n and u i = n q i, so the entropy of
u is ln n - H(q)); his bound uses the extreme entries of q, while ours uses the squared range of the
square root of the density. No published proof of this statement was read, so we make no claim about
whether the route is known. The text of [BobkovTetali2006] was also searched for an oscillation or
range bound on the entropy, with no hit.

References
[BobkovTetali2006] S. G. Bobkov, P. Tetali, "Modified Logarithmic Sobolev Inequalities in Discrete
  Settings", J. Theoret. Probab. 19 (2006) 289-336, doi:10.1007/s10959-006-0016-3.
[ChafaiMalrieu2010] D. Chafai, F. Malrieu, "On fine properties of mixtures with respect to
  concentration of measure and Sobolev type inequalities", Ann. Inst. Henri Poincare Probab. Stat. 46
  (2010) 72-96, arXiv:0805.0987.
[Dragomir2003] S. S. Dragomir, "A converse of the Jensen inequality for convex mappings of several
  variables and applications", arXiv:math/0304345 (2003). -/
noncomputable section
namespace Discovery.Entropy
open Finset Real GK GK.EntropyMixing

variable {V : Type*} {s : Finset V} {p f : V → ℝ}

/-- The Jensen gap of x log x: the p-average of phi (f i) minus phi of the p-average of f. Here it is
only a definition. For a density of mean 1 it equals the entropy (`entropy_control`). -/
def gap (s : Finset V) (p f : V → ℝ) : ℝ :=
  (∑ i ∈ s, p i * phi (f i)) - phi (∑ i ∈ s, p i * f i)

/-- Squared oscillation of square roots, in strictly separated endpoint form. Hypotheses: p >= 0 sums to
1 on s, 0 < a < b, and every value f i lies in [a^2, b^2]. Conclusion: twice the Jensen gap is strictly
less than (b - a)^2. Reason: the chord of the convex function x log x between a^2 and b^2 lies above its
graph, which reduces the gap to a two-point gap that `binary_strict` bounds uniformly in the weights. -/
theorem gap_lt (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hf : ∀ i ∈ s, a^2 ≤ f i ∧ f i ≤ b^2) :
    2 * gap s p f < (b-a)^2 := by
  -- Since 0 < a < b we have a^2 < b^2, so the chord has positive length (nlinarith).
  have d : 0 < b^2-a^2 := by nlinarith
  -- Barycentric coordinates of f i between a^2 and b^2: r i = (f i - a^2)/(b^2 - a^2) and q i =
  -- (b^2 - f i)/(b^2 - a^2). They are >= 0 because a^2 <= f i <= b^2, they add to 1 (`one`), and r
  -- i b^2 + q i a^2 = f i (`m`).
  let r (i : V) := (f i-a^2)/(b^2-a^2)
  let q (i : V) := (b^2-f i)/(b^2-a^2)
  have hr (i : V) (hi : i ∈ s) : 0 ≤ r i :=
    div_nonneg (sub_nonneg.mpr (hf i hi).1) d.le
  have hq (i : V) (hi : i ∈ s) : 0 ≤ q i :=
    div_nonneg (sub_nonneg.mpr (hf i hi).2) d.le
  have one (i : V) : r i + q i = 1 := by
    unfold r q
    rw [← add_div,div_eq_iff d.ne']
    ring
  have m (i : V) : r i*b^2+q i*a^2 = f i := by
    unfold r q
    field_simp
    ring
  -- Convexity of x log x (Real.convexOn_mul_log) at the convex combination f i of b^2 and a^2: the
  -- function value is at most the chord value r i phi (b^2) + q i phi (a^2).
  have major (i : V) (hi : i ∈ s) : phi (f i) ≤ r i*phi (b^2)+q i*phi (a^2) := by
    have k := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (sq_nonneg b))
      (Set.mem_Ici.mpr (sq_nonneg a)) (hr i hi) (hq i hi) (one i)
    simp only [smul_eq_mul,m] at k
    exact k
  -- P and Q are the total weights that p puts on the upper and lower endpoint after the splitting.
  -- They form a two-point probability law (P + Q = 1), and its mean P b^2 + Q a^2 equals the mean
  -- of f (`avg`).
  let P := ∑ i ∈ s, p i*r i
  let Q := ∑ i ∈ s, p i*q i
  have p0 : 0 ≤ P := sum_nonneg fun i hi => mul_nonneg (hp i hi) (hr i hi)
  have q0 : 0 ≤ Q := sum_nonneg fun i hi => mul_nonneg (hp i hi) (hq i hi)
  have prob : P+Q = 1 := by
    unfold P Q
    rw [← sum_add_distrib,← hs]
    exact sum_congr rfl fun i _ => by rw [← mul_add,one,mul_one]
  have avg : P*b^2+Q*a^2 = ∑ i ∈ s, p i*f i := by
    unfold P Q
    rw [sum_mul,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [mul_assoc,mul_assoc,← mul_add,m]
  -- Average the pointwise chord bound with the weights p i >= 0: the first term of the gap is at
  -- most P phi (b^2) + Q phi (a^2).
  have chord : (∑ i ∈ s, p i*phi (f i)) ≤ P*phi (b^2)+Q*phi (a^2) := by
    unfold P Q
    rw [sum_mul,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [mul_assoc,mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left (major i hi) (hp i hi)
  -- binary_strict gives 2 * (P phi(b^2) + Q phi(a^2) - phi(P b^2 + Q a^2)) < (b - a)^2. The two
  -- means agree (`avg`), so subtracting phi of the common mean from the chord bound proves the
  -- claim (linarith).
  have bnd := binary_strict p0 q0 prob ha hab
  rw [avg] at bnd
  unfold gap
  linarith only [bnd,chord]

/-- Unnormalized scalar inequality with its equality case. Hypotheses: p >= 0 sums to 1 on s, f > 0 on
s, and the squared differences of square roots (sqrt (f i) - sqrt (f j))^2 are at most A for all i, j in
s. Conclusion: 2 gap <= A, and if 2 gap = A then A = 0. Why we need the equality clause: it lets later
files turn an equality in the entropy bound into zero entropy. -/
theorem gap_control (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    (hf : ∀ i ∈ s, 0 < f i) {A : ℝ}
    (osc : ∀ i ∈ s, ∀ j ∈ s, (√(f i) - √(f j))^2 ≤ A) :
    2 * gap s p f ≤ A ∧ (2 * gap s p f = A → A = 0) := by
  -- s is nonempty because its weights sum to 1 (an empty sum is 0).
  have ne : s.Nonempty := by
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad,sum_empty] at hs
    exact zero_ne_one hs
  -- l and h: points of s where f is smallest and largest (s is finite and nonempty).
  obtain ⟨l,hl,mn⟩ := s.exists_min_image f ne
  obtain ⟨h,hh,mx⟩ := s.exists_max_image f ne
  -- Two cases: smallest value equals largest (f is constant), or it is strictly smaller.
  rcases (mn h hh).eq_or_lt with eq|lt
  -- Constant case. Every p-average of g (f i) is g (f l), because the weights sum to 1 (`const`).
  -- So the gap is phi (f l) - phi (f l) = 0. The hypothesis at the pair (l, l) gives 0 <= A. Both
  -- claims follow.
  · have e (i : V) (hi : i ∈ s) : f i = f l := le_antisymm ((mx i hi).trans_eq eq.symm) (mn i hi)
    have const (g : ℝ → ℝ) : (∑ i ∈ s, p i*g (f i)) = g (f l) := by
      calc
        _ = ∑ i ∈ s, p i*g (f l) := sum_congr rfl fun i hi => by rw [e i hi]
        _ = _ := by rw [← sum_mul,hs,one_mul]
    have z : gap s p f = 0 := by
      unfold gap
      rw [const phi,const (fun t => t),sub_self]
    have a := osc l hl l hl
    rw [z]
    simp at a
    exact ⟨by simpa using a, by intro H; linarith⟩
  -- Non-constant case. gap_lt with a = sqrt (min f) and b = sqrt (max f) gives 2 gap < (b - a)^2,
  -- and the hypothesis at the pair (h, l) bounds (b - a)^2 by A. So the inequality is strict, and
  -- equality 2 gap = A is impossible.
  · have u := gap_lt (f := f) hp hs (sqrt_pos.mpr (hf l hl))
      (sqrt_lt_sqrt (hf l hl).le lt) (fun i hi => by
        rw [sq_sqrt (hf l hl).le,sq_sqrt (hf h hh).le]
        exact ⟨mn i hi,mx i hi⟩)
    have r := u.trans_le (osc h hh l hl)
    exact ⟨r.le,fun e => (r.ne e).elim⟩

/-- Hypotheses: (s, p, u) normalized, that is p is a probability law on s and u is a positive density
with sum p u = 1, and the squared oscillation of sqrt u on s is at most A. Conclusion: 2 H <= A for the
entropy H, and 2 H = A only if A = 0. This is `gap_control` for f = u. -/
theorem entropy_control {u : V → Pos} (h : Normalized s p u) {A : ℝ}
    (osc : ∀ i ∈ s, ∀ j ∈ s, (√(u i).val - √(u j).val)^2 ≤ A) :
    2 * entropy s p u ≤ A ∧ (2 * entropy s p u = A → A = 0) := by
  -- Apply gap_control to the values of u. The type `Pos` gives their positivity, and `Normalized`
  -- supplies the two probability-weight conditions.
  have t := gap_control (f := fun i => (u i).val) h.nonneg h.prob
    (fun i _ => (u i).property) osc
  -- For a normalized density the p-average of u is 1 and phi 1 = 1 * log 1 = 0, so the Jensen gap
  -- is exactly the entropy.
  simpa only [gap,phi,h.mass,log_one,mul_zero,sub_zero,entropy] using t

/-- For a positive density u normalized under p, 2 H <= A whenever A bounds the squared oscillation of
sqrt u on s. This is the first claim of `entropy_control`. -/
theorem entropy_le_half_osc {u : V → Pos} (h : Normalized s p u) {A : ℝ}
    (osc : ∀ i ∈ s, ∀ j ∈ s, (√(u i).val - √(u j).val)^2 ≤ A) :
    2 * entropy s p u ≤ A := (entropy_control h osc).1
end Discovery.Entropy
