import Discovery.Pair

/-! The positive-law restriction costs nothing in the sharp constant.

What is proved, in plain words. On a finite network (edges e from a e to b e with conductance
w e >= 0) the energy of a potential h is E(h) = sum_e w e (h (a e) - h (b e))^2 (`energy`)
and the dissipation of a positive density u is D(u) = sum_e w e (u (a e) - u (b e))
(log u (a e) - log u (b e)) (`prod`). For a probability law p and a density u with
sum p u = 1 the entropy is H = sum p u log u (`entropy`). A constant C is said to control
all pairs (`Controls`) when (h i - h j)^2 <= C E(h) for every potential h and vertices
i, j. On a connected network with nonnegative conductances and at least two vertices,
`diameter_spec` in `Discovery.Resistance` shows that these C are exactly those at least the
resistance diameter. Below, all conductances and C are assumed nonnegative.
* `spread_on`, `spread`: for two vertices i, j and any 0 < delta < 1 there is a law with
  positive mass at every vertex whose variance satisfies 4 Var(h) >= (1 - delta)(h i - h j)^2
  for every h. It starts with delta times the uniform law and adds (1 - delta)/2 at i and
  again at j (both additions go to one vertex if i = j).
* `uniform_upper`: if C controls all pairs, then 8 H <= C D for every law and density, and
  equality forces H = 0 (this is `network` with the whole vertex set; the law may give zero
  mass to some vertices).
* `positive_iff`: the inequality 8 H <= C D for every full-support law and every density holds
  if and only if C controls all pairs.
* `uniform_iff`: the same with all laws allowed. `sharp_entropy` is `uniform_iff` written in
  the original notation, with explicit sums. `sharp_pair` is the two-site version: for distinct
  vertices i, j and densities with u i + u j = 2, the bound 4 (u i log u i + u j log u j)
  <= C D holds for all such densities exactly when (h i - h j)^2 <= C E(h) for all h. The
  vertex type there may be infinite.

Idea of the argument. The upper bound is `network`: apply pair control to f = sqrt u; the
entropy oscillation estimate (`entropy_control`) then gives 2 H <= C E(sqrt u). Since
4 E(sqrt u) <= D (`sqrt_bound`) and C >= 0, multiplying the entropy bound by four gives
8 H <= C D. For the converse, linearize at the density 1: for a test
potential h the density 1 + t (h - mean) with small t has entropy about t^2 Var(h)/2 and
dissipation about t^2 E(h) (`variance_necessary`, in `Discovery.Probes`). So the entropy
bound forces 4 Var(h) <= C E(h) for the chosen law. Choosing the law with `spread` makes the
variance at least (1 - delta)/4 of (h i - h j)^2, which gives the pair inequality up to a factor
1 - delta, for every 0 < delta < 1, and `close_order` lets delta tend to 0.

Comparison with the literature. For one edge of conductance c, the sharp rate uniform over
laws is 8c; this agrees with the symmetric equality case of Example 3.9 in [BobkovTetali2006]
after converting to the D/H normalization (see `Discovery.SharpLSI`). The linearization
step is the idea of Proposition 3.5 of that paper, where an inequality is applied to
1 + f/n with n growing to show that every modified log-Sobolev constant is at most the
spectral gap. Our variant chooses the law as well as the test density: the variance is at
least (1 - delta) times the variance of the half-half law on the chosen pair, which tends to
(h i - h j)^2/4 as delta tends to zero. The resulting description of the best uniform
constant as 8 over the resistance diameter we did not find stated in the sources consulted.

References
[BobkovTetali2006] S. G. Bobkov and P. Tetali, "Modified Logarithmic Sobolev Inequalities
  in Discrete Settings", J. Theoret. Probab. 19 (2006) 289-336,
  doi:10.1007/s10959-006-0016-3. Read in full as an author-hosted preprint: Propositions
  3.5 and 3.6 with proofs, Examples 3.8 and 3.9. -/
noncomputable section
namespace Discovery.Entropy
open Finset Real GK GK.EntropyMixing
variable {V E : Type*} [Fintype V] [Fintype E] {a b : E → V} {w : E → ℝ}
  {i j : V} {p : V → ℝ} {u : V → Pos} {C : ℝ}

/-- C controls all pairs: for every potential h and vertices i, j, (h i - h j)^2 <= C E(h).
For C and the conductances nonnegative, this says |h i - h j| <= sqrt(C E(h)). On a connected
network with nonnegative conductances and at least two vertices, the least valid C is the
resistance diameter (`diameter_spec`). -/
def Controls (a b : E → V) (w : E → ℝ) (C : ℝ) : Prop :=
  ∀ (h : V → ℝ) (i j : V), (h i-h j)^2 ≤ C*energy a b w h

omit [Fintype V] in
/-- Add uniform background of total mass δ to a pair, retaining a lower
variance estimate valid even when the center shifts. Statement: for i, j in a finite set s
and 0 < delta < 1 there are weights p k > 0 at every vertex k, with total weight 1 on s (only
the weights on s enter the mean and the variance), such that
(1 - delta)(h i - h j)^2 <= 4 Var_p(h) for every potential h. Construction: p k = delta/n
(n = size of s) plus (1 - delta)/2 at i and at j. The variance then contains the two terms
(1 - delta)/2 ((h i - m)^2 + (h j - m)^2), m the mean under p, and for any reals
(x - m)^2 + (y - m)^2 = ((x - y)^2 + (x + y - 2m)^2)/2 >= (x - y)^2/2. The mean m need not
be the midpoint of h i and h j (the background mass moves it), and the second square covers
exactly that shift. -/
theorem spread_on {s : Finset V} {i j : V} (hi : i ∈ s) (hj : j ∈ s) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    ∃ p : V → ℝ, (∀ k, 0 < p k) ∧ (∑ k ∈ s, p k = 1) ∧
      ∀ h : V → ℝ, (1-δ)*(h i-h j)^2 ≤ 4*variance s p h := by
  classical
  -- n is the size of s, positive because s contains i.
  let n := (s.card : ℝ)
  have np : 0 < n := by
    unfold n
    exact_mod_cast (card_pos.mpr (show s.Nonempty from ⟨i,hi⟩))
  -- Each vertex gets background weight delta/n; add r at i and add r at j (both additions land on
  -- one vertex if i = j).
  let r := (1-δ)/2
  have rp : 0 < r := half_pos (sub_pos.mpr hd')
  let p := fun k : V => δ/n + (if i=k then r else 0) + (if j=k then r else 0)
  -- Every vertex gets at least the positive background mass.
  have pos (k : V) : 0 < p k := by
    unfold p
    split_ifs <;> positivity
  -- Averages under p: the background part averages f over s, plus r f(i) and r f(j).
  have eval (f : V → ℝ) : (∑ k ∈ s, p k * f k) = δ/n * (∑ k ∈ s, f k) + r*f i + r*f j := by
    simp only [p,add_mul,ite_mul,zero_mul,sum_add_distrib,← mul_sum,Finset.sum_ite_eq,if_pos hi,if_pos hj]
  -- Taking f = 1 gives total mass delta/n * n + r + r = delta + (1 - delta) = 1.
  have one := eval (fun _ => 1)
  have pr : ∑ k ∈ s, p k = 1 := by
    simp only [mul_one,sum_const,nsmul_eq_mul] at one
    change (∑ k ∈ s, p k) = δ/n * n + r+r at one
    rw [one,div_mul_cancel₀ _ np.ne']
    unfold r
    ring
  refine ⟨p,pos,pr,fun h => ?_⟩
  -- Expand the variance with `eval`: background term + r (h i - m)^2 + r (h j - m)^2.
  unfold variance
  rw [eval]
  -- With B the background contribution to the variance and m the mean on s, the identity
  -- (x - m)^2 + (y - m)^2 = ((x - y)^2 + (x + y - 2m)^2)/2 gives
  -- 4 Var(h) - (1 - delta)(h i - h j)^2 = 4 B + (1 - delta)(h i + h j - 2m)^2 >= 0. Here `back`
  -- gives B >= 0 and `v` gives nonnegativity of the second term; linarith uses four times the
  -- background bound.
  have back := mul_nonneg (div_pos hd np).le (sum_nonneg (s := s)
    (f := fun k => (h k - mean s p h)^2) (fun _ _ => sq_nonneg _))
  have v := mul_nonneg (sub_nonneg.mpr hd'.le)
    (sq_nonneg (h i+h j-2*mean s p h))
  unfold r
  linarith only [back,v]

/-- `spread_on` for the whole (finite) vertex set. -/
theorem spread (i j : V) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    ∃ p : V → ℝ, (∀ k, 0 < p k) ∧ (∑ k, p k = 1) ∧
      ∀ h : V → ℝ, (1-δ)*(h i-h j)^2 ≤ 4*variance univ p h :=
  spread_on (mem_univ i) (mem_univ j) hd hd'

/-- Assume the conductances and C are nonnegative. If C controls all pairs, then
8 H <= C D for every law p and density u, and equality forces H = 0. This is `network` with s
equal to the whole vertex set; the law p may give zero mass to some vertices. -/
theorem uniform_upper (hw : ∀ e, 0 ≤ w e) (hc : 0 ≤ C)
    (r : Controls a b w C) (h : Normalized univ p u) :
    8*entropy univ p u ≤ C*prod a b w u ∧
      (8*entropy univ p u = C*prod a b w u → entropy univ p u = 0) :=
  network hw hc h (fun f k _ l _ => r f k l)

/-- Quantifying over full-support vertex weights suffices for the converse. Statement: for
C >= 0 and nonnegative conductances, the bound 8 H <= C D holds for every full-support law p
and every density u of mean 1 if and only if C controls all pairs. Backward direction:
`uniform_upper`. Forward: for a
potential h and vertices i, j, `spread` gives a full-support law with (1 - delta)(h i - h j)^2
<= 4 Var(h); the hypothesis and `variance_necessary` give 4 Var(h) <= C E(h); so
(1 - delta)(h i - h j)^2 <= C E(h) for every 0 < delta < 1, and `close_order` removes delta. -/
theorem positive_iff (a b : E → V) (hw : ∀ e, 0 ≤ w e) (hc : 0 ≤ C) :
    (∀ (p : V → ℝ) (u : V → Pos), (∀ k, 0 < p k) → Normalized univ p u →
      8*entropy univ p u ≤ C*prod a b w u) ↔ Controls a b w C := by
  constructor
  · intro H h i j
    -- Y = C E(h) >= 0.
    have y := mul_nonneg hc (energy_nonneg a b hw h)
    -- It is enough to show (1 - delta) X <= (1 + delta) Y for all delta in (0, 1), where X = (h i - h j)^2.
    apply close_order (sq_nonneg _) y
    intro δ hd hd'
    -- A full-support law whose variance sees the pair (i, j), and the variance bound it forces.
    obtain ⟨p,hp,hs,v⟩ := spread i j hd hd'
    have bound := variance_necessary a b hw hc (fun k _ => (hp k).le) hs
      (fun u norm => H p u hp norm) h
    -- (1 - delta) X <= 4 Var <= Y <= (1 + delta) Y, the last step because Y >= 0.
    exact ((v h).trans bound).trans (le_mul_of_one_le_left y (by linarith))
  · exact fun r _ _ _ h => (uniform_upper hw hc r h).1

/-- Under the same hypotheses, allow every probability law, including laws with zero weights:
8 H <= C D for all laws and densities iff C controls all pairs. Forward: restrict to full-support
laws and use `positive_iff`. Backward:
`uniform_upper`. -/
theorem uniform_iff (a b : E → V) (hw : ∀ e, 0 ≤ w e) (hc : 0 ≤ C) :
    (∀ (p : V → ℝ) (u : V → Pos), Normalized univ p u →
      8*entropy univ p u ≤ C*prod a b w u) ↔ Controls a b w C := by
  constructor
  · intro H
    exact (positive_iff a b hw hc).mp (fun p u _ h => H p u h)
  · exact fun r _ _ h => (uniform_upper hw hc r h).1

/-- Resolved first sharp entropy target, stated in the original notation. Words: for
nonnegative conductances and C >= 0, 8 H <= C D holds for every law and density exactly when (h i -
h j)^2 <= C E(h) for every
potential and pair, with D and E written as explicit sums over the edges. It is `uniform_iff`;
the two statements agree by unfolding the definitions of `prod`, `energy` and `Controls`. -/
theorem sharp_entropy (a b : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (C : ℝ) (hc : 0 ≤ C) :
    (∀ (p : V → ℝ) (u : V → Pos), Normalized Finset.univ p u →
      8 * entropy Finset.univ p u ≤ C * ∑ e, w e *
        ((u (a e)).val - (u (b e)).val) *
        (Real.log (u (a e)).val - Real.log (u (b e)).val)) ↔
    ∀ (h : V → ℝ) (i j : V), (h i - h j)^2 ≤
      C * ∑ e, w e * (h (a e) - h (b e))^2 :=
  uniform_iff a b hw hc

end Discovery.Entropy

namespace Discovery.Entropy
open Real GK
/-- Resolved two-site target. The ambient vertex type may be infinite. Words: for finitely
many edges with nonnegative conductances, distinct i, j and C >= 0, the bound 4 (u i log u i + u j
log u j) <= C D(u) holds for every positive density
with u i + u j = 2 exactly when (h i - h j)^2 <= C E(h) for every potential h. The left side
is 8 times the half-half entropy of the pair (`pairEntropy`), so this is `pair_equiv`
rewritten with the entropy and the dissipation as explicit expressions. -/
theorem sharp_pair {V E : Type*} [Fintype E] (i j : V) (hi : i ≠ j)
    (a b : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (C : ℝ) (hc : 0 ≤ C) :
    (∀ u : V → Pos, (u i).val + (u j).val = 2 →
      4 * ((u i).val * Real.log (u i).val +
           (u j).val * Real.log (u j).val) ≤
        C * ∑ e, w e * ((u (a e)).val - (u (b e)).val) *
          (Real.log (u (a e)).val - Real.log (u (b e)).val)) ↔
    ∀ h : V → ℝ, (h i-h j)^2 ≤
      C * ∑ e, w e * (h (a e)-h (b e))^2 := by
  refine Iff.trans ?_ (pair_equiv (a := a) (b := b) hw hc hi)
  -- 8 pairEntropy = 4 (phi (u i) + phi (u j)), and phi x = x log x: a ring identity.
  have val (u : V → Pos) : 8*pairEntropy i j u =
      4 * ((u i).val*log (u i).val + (u j).val*log (u j).val) := by
    unfold pairEntropy phi
    ring
  simp only [val,prod]
end Discovery.Entropy
