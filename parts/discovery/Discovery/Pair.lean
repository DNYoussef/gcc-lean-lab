import Discovery.Probes

/-! For distinct vertices joined by positive-conductance edges, in a network with nonnegative
conductances, the resistance of a single pair is exactly the optimal constant for its half-half
experiment (`resistance_spec`). All other vertices remain in the energy.

What is proved, in plain words. A network has finitely many edges e from a e to b e with conductance
w e >= 0. For a potential h the energy is E(h) = sum_e w e (h (a e) - h (b e))^2 (`energy`). For a
positive density u the dissipation is prod(u) = sum_e w e (u (a e) - u (b e)) (log u (a e) - log u
(b e)) (`prod`). With phi(x) = x log x and a probability law p on a finite set s, the entropy of a
density u with sum p u = 1 is H = sum_{i in s} p i phi (u i).
* `network`: if C >= 0 satisfies (f k - f l)^2 <= C E(f) for every potential f and all k, l in s,
  then 8 H <= C prod(u) for every such density u, and equality forces H = 0.
* `pair_upper`: for distinct sites i and j, the case s = {i, j} with law (1/2, 1/2). If (h i - h
  j)^2 <= C E(h) for every h (`PairControl`), then 8 pairEntropy <= C prod(u) whenever u i + u j =
  2. All other vertices keep their edges in E and prod; only the entropy is taken on the pair.
* `pair_equiv`: the converse. If 8 pairEntropy <= C prod(u) holds for every density with u i + u j =
  2, then `PairControl` holds. So C works for these two-site experiments exactly when it controls
  the pair. If i and j are linked by positive-conductance edges, `resistance_spec` in
  `Discovery.Resistance` identifies the least such C as the pair resistance.
* `pair_probe`: for 0 < delta < 1 and any test potential h with h i != h j (no resistance needed), a
  density u with u i + u j = 2 within delta of 1, with positive pair entropy, and (1 - delta) (h i -
  h j)^2 prod(u) <= 8 (1 + delta) E(h) pairEntropy(u). For a linked pair, taking h with quotient
  near the resistance and delta small gives experiments whose dissipation-to-entropy ratio is close
  to 8 over the resistance; `Discovery.SharpRate` (`local_pair_iff`) uses it to show that the
  constant 8 over the resistance cannot be improved.

Idea of the argument. Upper bound: put the test potential f = sqrt u in the control hypothesis, then
use `entropy_control` (twice the entropy is at most the squared oscillation of sqrt u, file
`Discovery.Scalar`) and `sqrt_bound` (4 E(sqrt u) <= prod u). Converse and probe: linearize at the
density 1 + t (h - mean) (`finite_probe`, `variance_necessary` in `Discovery.Probes`); on the two
point law (1/2, 1/2) the variance of h is (h i - h j)^2 / 4.

Comparison with the literature. Example 3.9 of [BobkovTetali2006] treats two-point Markov kernels,
the setting of the single-edge case once the law and the energy normalization are matched (not done
here). Their Proposition 3.6 uses the edgewise square-root estimate behind `sqrt_bound`, and their
Proposition 3.5 uses the perturbation of the constant density behind `Discovery.Probes`. Here the
network upper bound also uses the chord-based oscillation estimate of `Discovery.Scalar`. We did not
find in the sources consulted the network statement with the pair resistance as the exact optimal
constant on the experiments u i + u j = 2, nor the explicit- radius probe `pair_probe`. No published
proof of the exact network-pair statement or of the quantitative pair probe was read, so we claim
nothing about the whole route. The effective-resistance side is in `Discovery.Resistance`
([DoyleSnell2000]). Scope. `pairEntropy` averages phi(u i) and phi(u j) for any positive u. For
distinct sites, `half_eval` identifies this average with the weighted entropy expression on {i, j}.
The condition u i + u j = 2 makes u a density of total mass 1 under those weights.

References
[BobkovTetali2006] S. G. Bobkov, P. Tetali, "Modified Logarithmic Sobolev Inequalities in Discrete
  Settings", J. Theoret. Probab. 19 (2006) 289-336, doi:10.1007/s10959-006-0016-3.
[DoyleSnell2000] P. G. Doyle, J. L. Snell, "Random walks and electric networks", arXiv:math/0001057
  (version 3.02, 2000). -/
noncomputable section
namespace Discovery.Entropy
open Finset Real GK GK.EntropyMixing
variable {V E : Type*} [Fintype E] {a b : E → V} {w : E → ℝ}
  {s : Finset V} {i j : V} {p : V → ℝ} {u : V → Pos} {C : ℝ}

/-- The uniform implication on any prescribed set. Equality forces zero entropy. Hypotheses: w >= 0, C
>= 0, (s, p, u) normalized (p a probability law on s, u a positive density with sum p u = 1), and hres:
for every potential f and all k, l in s, (f k - f l)^2 <= C E(f). Conclusion: 8 H <= C prod(u), with
equality only if H = 0. Why: apply the control to f = sqrt u to bound the oscillation of sqrt u, get 2 H
<= C E(sqrt u) from `entropy_control`, and 4 E(sqrt u) <= prod(u) from `sqrt_bound`. -/
theorem network (hw : ∀ e, 0 ≤ w e) (hc : 0 ≤ C) (h : Normalized s p u)
    (hres : ∀ f : V → ℝ, ∀ k ∈ s, ∀ l ∈ s, (f k-f l)^2 ≤ C*energy a b w f) :
    8 * entropy s p u ≤ C * prod a b w u ∧
    (8 * entropy s p u = C * prod a b w u → entropy s p u = 0) := by
  -- Take f = sqrt u as the test potential. By hres, the squared oscillation of f on s is at most C
  -- E(f).
  let f := fun k => √(u k).val
  -- entropy_control: L says 2 H <= C E(f), and Q says that 2 H = C E(f) would force C E(f) = 0.
  obtain ⟨L,Q⟩ := entropy_control h (hres f)
  -- sqrt_bound: 4 E(sqrt u) <= prod(u). Multiplying by C >= 0 gives 4 C E(f) <= C prod(u).
  have g := mul_le_mul_of_nonneg_left (sqrt_bound a b hw u) hc
  change C * (4 * energy a b w f) ≤ _ at g
  -- First claim: 8 H <= 4 C E(f) <= C prod(u), a linear combination of L and g (linarith).
  constructor
  · linarith only [L,g]
  -- Equality case. If 8 H = C prod(u), then 4 C E(f) <= C prod(u) = 8 H <= 4 C E(f), so 2 H = C
  -- E(f) (t). Then Q gives C E(f) = 0, hence H = 0.
  intro e
  have t : 2*entropy s p u = C*energy a b w f := by linarith only [L,g,e]
  linarith only [t,Q t]

/-- The average of phi (u i) and phi (u j), where phi(x) = x log x. For distinct sites i and j and u i +
u j = 2, it is the relative entropy of the density u under the half-half law on {i, j} (`half_eval`). -/
def pairEntropy (i j : V) (u : V → Pos) := (phi (u i).val+phi (u j).val)/2

/-- C controls the pair (i, j): for every potential h, (h i - h j)^2 <= C E(h). For nonnegative
conductances and distinct linked vertices, `resistance_spec` says that C controls the pair exactly when
C is at least the pair resistance. -/
def PairControl (a b : E → V) (w : E → ℝ) (i j : V) (C : ℝ) : Prop :=
  ∀ h : V → ℝ, (h i-h j)^2 ≤ C*energy a b w h

section WeightedPair
variable [DecidableEq V]
/-- The law (1/2, 1/2) on the two distinct points {i, j} has total mass 1. -/
private theorem half_prob (ne : i ≠ j) :
    (∑ _k ∈ ({i,j} : Finset V), (1/2:ℝ)) = 1 := by
  rw [sum_insert (by simpa using ne),sum_singleton]
  norm_num

/-- For distinct sites i and j, the half-half law gives u the mass (u i + u j)/2, which equals 1 when u
i + u j = 2. -/
private theorem half_normal (ne : i ≠ j) (hm : (u i).val + (u j).val = 2) :
    Normalized {i,j} (fun _ => 1/2) u := by
  refine ⟨fun _ _ => by norm_num,half_prob ne,?_⟩
  rw [sum_insert (by simpa using ne),sum_singleton]
  linarith

/-- For distinct i and j, the quantity defined by `entropy` with half-half weights on {i, j} equals
`pairEntropy i j v`. This holds even before imposing v i + v j = 2. -/
private theorem half_eval (ne : i ≠ j) (v : V → Pos) :
    entropy {i,j} (fun _ => 1/2) v = pairEntropy i j v := by
  unfold entropy pairEntropy phi
  rw [sum_insert (by simpa using ne),sum_singleton]
  ring

/-- For distinct sites i and j, the half-half mean is the midpoint of h i and h j. Both squared
deviations are (h i - h j)^2/4, so four times the variance is (h i - h j)^2. -/
private theorem half_variance (ne : i ≠ j) (h : V → ℝ) :
    4*variance {i,j} (fun _ => 1/2) h = (h i-h j)^2 := by
  simp only [variance,mean,sum_insert (show i ∉ ({j} : Finset V) by simpa using ne),sum_singleton]
  ring
end WeightedPair

/-- Hypotheses: w >= 0, C >= 0, i != j, PairControl C, and u i + u j = 2. Conclusion: 8 pairEntropy <= C
prod(u), with equality only if pairEntropy = 0. It is `network` for s = {i, j}. -/
theorem pair_upper (hw : ∀ e, 0 ≤ w e) (hc : 0 ≤ C) (ne : i ≠ j)
    (ctrl : PairControl a b w i j C) (hm : (u i).val + (u j).val = 2) :
    8 * pairEntropy i j u ≤ C * prod a b w u ∧
      (8 * pairEntropy i j u = C * prod a b w u → pairEntropy i j u = 0) := by
  classical
  -- Rewrite pairEntropy as the entropy under the half-half law on {i, j}, so that `network`
  -- applies; its normalization is half_normal.
  rw [← half_eval ne]
  apply network hw hc (half_normal ne hm)
  intro f k hk l hl
  have r := ctrl f
  have z := mul_nonneg hc (energy_nonneg a b hw f)
  -- Each of k, l is i or j. Four cases: if k = l the left side is 0 and C E(f) >= 0 (z); the pair
  -- (i, j) is the control r; the pair (j, i) has the same square. linarith closes each case.
  simp only [mem_insert,mem_singleton] at hk hl
  rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;> linarith

/-- Hypotheses: w >= 0, C >= 0, i != j. Conclusion: 8 pairEntropy <= C prod(u) holds for every positive
density u with u i + u j = 2 exactly when PairControl C. For distinct vertices joined by a path of
positive-conductance edges, `resistance_spec` identifies the pair resistance as the least C that works.
All network edges still contribute to E and prod. -/
theorem pair_equiv (hw : ∀ e, 0 ≤ w e) (hc : 0 ≤ C) (ne : i ≠ j) :
    (∀ u : V → Pos, (u i).val+(u j).val=2 →
      8*pairEntropy i j u ≤ C*prod a b w u) ↔ PairControl a b w i j C := by
  classical
  -- (->) From the entropy inequality to PairControl: given a potential h, apply the necessity
  -- result `variance_necessary`. (<-) is `pair_upper`.
  constructor
  · intro H h
    -- For the half-half law, (h i - h j)^2 = 4 Var(h), so the goal is 4 Var(h) <= C E(h).
    rw [← half_variance ne]
    -- variance_necessary: if 8 H <= C prod(u) for all normalized densities then 4 Var(h) <= C E(h)
    -- for all h. Remaining: the inequality for every u of mass 1 under the half-half law.
    apply variance_necessary a b hw hc (fun _ _ => by norm_num) (half_prob ne)
    intro u m
    -- Mass 1 under the half-half law means (u i + u j)/2 = 1, that is u i + u j = 2, which is the
    -- side condition of the hypothesis H.
    have he := m.mass
    rw [sum_insert (by simpa using ne),sum_singleton] at he
    rw [half_eval ne]
    exact H u (by linarith)
  · exact fun ctrl _ m => (pair_upper hw hc ne ctrl m).1

/-- A two-site experiment of contrast at most delta with an explicit error factor. The potential h may
be any test, even when the extremal resistance is unknown. Hypotheses: w >= 0, i != j, an arbitrary
potential h with h i != h j, and 0 < delta < 1. Conclusion: a positive density u with u i + u j = 2 and
|u k - 1| <= delta for all k, with pairEntropy > 0, such that (1 - delta) (h i - h j)^2 prod(u) <= 8 (1
+ delta) E(h) pairEntropy(u). For a distinct linked pair, choose h with (h i - h j)^2/E(h) close to the
resistance R and delta small; the resulting upper bound on prod(u)/pairEntropy then approaches 8/R. -/
theorem pair_probe (a b : E → V) (hw : ∀ e, 0 ≤ w e) (ne : i ≠ j)
    (h : V → ℝ) (diff : h i ≠ h j) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    ∃ u : V → Pos, (u i).val+(u j).val=2 ∧ (∀ k, |(u k).val-1| ≤ δ) ∧
      0 < pairEntropy i j u ∧
      (1-δ)*(h i-h j)^2 * prod a b w u ≤
        8*(1+δ)*energy a b w h * pairEntropy i j u := by
  classical
  -- Perturb the density 1 in the direction h - mean for the half-half law. finite_probe gives t >
  -- 0, a density u within delta of 1, and the bounds t^2 Var(h) <= 2 (1 + delta) H (lo) and (1 -
  -- delta) prod(u) <= t^2 E(h) (hi).
  obtain ⟨t,u,tp,norm,_,small,lo,hi⟩ :=
    finite_probe a b hw (fun _ _ => by norm_num) (half_prob ne) h hd hd'
  -- Mass 1 under the half-half law gives u i + u j = 2.
  have sum := norm.mass
  rw [sum_insert (by simpa using ne),sum_singleton] at sum
  rw [half_eval ne] at lo
  -- For this law 4 Var(h) = (h i - h j)^2, so lo reads t^2 (h i - h j)^2 <= 8 (1 + delta)
  -- pairEntropy (l).
  have v := half_variance ne h
  have l : t^2 * (h i-h j)^2 ≤ 8*(1+δ)*pairEntropy i j u := by
    rw [← v]
    linarith only [lo]
  -- The entropy is positive: t > 0, h i != h j, so the left side of l is positive, and 8 (1 +
  -- delta) > 0.
  have pp : 0 < pairEntropy i j u := pos_of_mul_pos_right
    (lt_of_lt_of_le (mul_pos (pow_pos tp _) (sq_pos_of_ne_zero (sub_ne_zero.mpr diff))) l)
    (by positivity)
  refine ⟨u,by linarith,small,pp,?_⟩
  -- Multiply the target by t^2 > 0 and cancel at the end. The product t^2 (1 - delta) (h i - h j)^2
  -- prod(u) is at most 8 (1 + delta) pairEntropy (1 - delta) prod(u) by l (times (1 - delta)
  -- prod(u) >= 0), and that is at most 8 (1 + delta) pairEntropy t^2 E(h) by hi (times 8 (1 +
  -- delta) pairEntropy >= 0). linarith checks the chain.
  apply le_of_mul_le_mul_left _ (pow_pos tp 2)
  linarith only [mul_le_mul_of_nonneg_right l
    (mul_nonneg (sub_nonneg.mpr hd'.le) (prod_nonneg a b hw u)),
    mul_le_mul_of_nonneg_left hi (show 0 ≤ 8*(1+δ)*pairEntropy i j u by positivity)]
end Discovery.Entropy
