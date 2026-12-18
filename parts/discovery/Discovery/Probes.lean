import Discovery.Bounds

/-! Linearization with an explicit radius. The ambient vertex type need
not be finite. Only the law's support set and the edge list are finite.

What is proved, in plain words. A network has finitely many edges e from a e to b e with conductance
w e >= 0. For a potential h the energy is E(h) = sum_e w e (h (a e) - h (b e))^2, for a positive
density u the dissipation is prod(u) = sum_e w e (u (a e) - u (b e)) (log u (a e) - log u (b e)),
and for a probability law p on a finite set s the entropy is H = sum p u log u. This file supplies
the "linearization": a density 1 + t (h - mean) close to 1 for which the entropy is at least t^2
Var(h)/(2 (1 + delta)) and the dissipation at most t^2 E(h)/(1 - delta).
* `finite_probe`: for every potential h and 0 < delta < 1 there is t > 0 and a positive density u,
  normalized under p, equal to 1 + t (h - mean) on s, with |u - 1| <= delta everywhere, t^2 Var(h)
  <= 2 (1 + delta) H and (1 - delta) prod(u) <= t^2 E(h).
* `variance_local`: for C >= 0 and rho > 0, if 8 H <= C prod(u) holds for every normalized density
  within rho of 1 at every vertex, then 4 Var(h) <= C E(h) for every potential h (a Poincare-type
  inequality).
* `variance_necessary`: the same when the hypothesis holds for all normalized densities.
* `close_order_small`, `variance_nonneg`: small helpers; the first replaces the limit delta -> 0.

Idea of the argument. Let S be s together with every edge endpoint, put f = h - mean, and take t =
delta/(1 + max over S of |f|). Set u = 1 + t f on S and u = 1 elsewhere, so |u - 1| <= delta
everywhere. Entropy is bounded below by the variance (`entropy_lower`, second order in t) and
dissipation above by the energy (`prod_upper`), with error factors (1 +- delta). Inserting u in 8 H
<= C prod(u) and cancelling t^2 gives (1 - delta) 4 Var <= (1 + delta) C E for all small delta,
hence 4 Var <= C E.

Comparison with the literature. Applying the entropy inequality to 1 + eps f and letting eps tend to
0 to compare the log-Sobolev constants with the spectral gap is the argument of Proposition 3.5 in
[BobkovTetali2006] (author-hosted preprint numbering). Our files replace the limit by an explicit
radius delta, with explicit error factors, so that no asymptotic expansion is quoted (the proof of
their Theorem 6.5 expands the entropy as half the variance plus a cubic error). We did not find the
explicit-radius form stated in the sources consulted, and we did not compare line by line with their
proof beyond the one-line description above. Verdict on the route: the same idea, in a quantitative
variant. The normalization of the Dirichlet form (their energy versus our sum over edges) was not
matched here.

References
[BobkovTetali2006] S. G. Bobkov, P. Tetali, "Modified Logarithmic Sobolev Inequalities in Discrete
  Settings", J. Theoret. Probab. 19 (2006) 289-336, doi:10.1007/s10959-006-0016-3. -/
noncomputable section
namespace Discovery.Entropy
open Finset Real GK GK.EntropyMixing

variable {V E : Type*} [Fintype E] {s : Finset V} {p : V → ℝ}
    {w : E → ℝ} {δ C : ℝ}

/-- The weighted sum of h over s, which is its mean when p is a probability law. -/
def mean (s : Finset V) (p h : V → ℝ) := ∑ i ∈ s, p i*h i

/-- The weighted sum of squared deviations from `mean s p h`. For a probability law p, this is the
variance. -/
def variance (s : Finset V) (p h : V → ℝ) :=
  ∑ i ∈ s, p i * (h i-mean s p h)^2

/-- The variance is nonnegative when the weights are: a sum of nonnegative weights times squares. -/
theorem variance_nonneg (hp : ∀ i ∈ s, 0 ≤ p i) (h : V → ℝ) : 0 ≤ variance s p h :=
  sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)

/-- A density that is affine in the prescribed potential throughout the finite experiment. It achieves
simultaneous entropy and dissipation error bounds. Hypotheses: w >= 0, p >= 0 sums to 1 on the finite
set s, h is any potential, and 0 < delta < 1. The vertex type need not be finite. Conclusion: there are
t > 0 and a positive density u, normalized under p, with u = 1 + t (h - mean) on s, |u - 1| <= delta
everywhere, t^2 Var(h) <= 2 (1 + delta) H, and (1 - delta) prod(u) <= t^2 E(h). The leading quadratic
terms are t^2 Var(h)/2 for the entropy and t^2 E(h) for the dissipation; the inequalities give a finite-
radius lower bound on the entropy and upper bound on the dissipation. -/
theorem finite_probe (a b : E → V) (hw : ∀ e, 0 ≤ w e)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    (h : V → ℝ) (hd : 0 < δ) (hd' : δ < 1) :
    ∃ (t : ℝ) (u : V → Pos), 0 < t ∧ Normalized s p u ∧
      (∀ i ∈ s, (u i).val = 1+t*(h i-mean s p h)) ∧
      (∀ i, |(u i).val-1| ≤ δ) ∧
      t^2 * variance s p h ≤ 2*(1+δ)*entropy s p u ∧
      (1-δ)*prod a b w u ≤ t^2*energy a b w h := by
  classical
  -- s is nonempty because its weights sum to 1 (an empty sum is 0).
  have ne : s.Nonempty := by
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad,sum_empty] at hs
    exact zero_ne_one hs
  -- S is the finite set s together with every edge endpoint. The weights may vanish on some of s.
  -- The density is perturbed on S and equal to 1 outside S, so only finitely many vertices matter.
  let S := s ∪ (univ.image a ∪ univ.image b)
  have sub : s ⊆ S := subset_union_left
  -- Centre the potential: f = h - mean has p-average 0, which keeps the total mass equal to 1.
  let f := fun i => h i - mean s p h
  -- k is a point of S where |f| is largest (S is finite and nonempty).
  obtain ⟨k,_,km⟩ := S.exists_max_image (fun i => |f i|) (ne.mono sub)
  -- Choose t = delta/(max |f| + 1). Then |t f i| <= delta for i in S (`sm`), so 1 + t f i >= 1 -
  -- delta > 0 and the density stays within delta of 1.
  let t := δ/(|f k|+1)
  have den : 0 < |f k|+1 := by positivity
  have tp : 0 < t := div_pos hd den
  have sm (i : V) (hi : i ∈ S) : |t*f i| ≤ δ := by
    rw [abs_mul,abs_of_pos tp]
    calc
      _ ≤ t*(|f k|+1) := mul_le_mul_of_nonneg_left
        ((km i hi).trans (le_add_of_nonneg_right zero_le_one)) tp.le
      _ = δ := div_mul_cancel₀ _ den.ne'
  -- The probe density: 1 + t f on S, and 1 off S. It is positive because |t f| <= delta < 1.
  let u : V → Pos := fun i => ⟨if i ∈ S then 1+t*f i else 1,by
    split
    · rename_i hi
      linarith [(abs_le.mp (sm i hi)).1]
    · exact one_pos⟩
  have ui (i : V) (hi : i ∈ S) : (u i).val = 1+t*(h i-mean s p h) := by
    simp only [u,if_pos hi,f]
  have small (i : V) : |(u i).val-1| ≤ δ := by
    by_cases hi : i ∈ S
    · rw [ui i hi,add_sub_cancel_left]
      exact sm i hi
    · simpa [u,hi] using hd.le
  -- Mass: sum p (1 + t (h - mean)) = sum p + t (sum p h - mean sum p) = 1, since sum p = 1 and mean
  -- = sum p h.
  have mass : (∑ i ∈ s, p i * (u i).val) = 1 := by
    calc
      _ = ∑ i ∈ s, (p i + t*(p i*h i - p i*mean s p h)) := by
        refine sum_congr rfl fun i hi => ?_
        rw [ui i (sub hi)]
        ring
      _ = 1 := by
        rw [sum_add_distrib,← mul_sum,sum_sub_distrib,← sum_mul,hs,one_mul]
        unfold mean
        ring
  have norm : Normalized s p u := ⟨hp,hs,mass⟩
  refine ⟨t,u,tp,norm,fun i hi => ui i (sub hi),small,?_,?_⟩
  -- Entropy bound. entropy_lower (upper bound B = 1 + delta on u) gives sum p (u - 1)^2 <= 2 (1 +
  -- delta) H, and sum p (u - 1)^2 = t^2 Var(h) because u - 1 = t f on s.
  · have el := entropy_lower norm (show 1 ≤ 1+δ by linarith)
      (fun i _ => by linarith [(abs_le.mp (small i)).2])
    refine le_trans (le_of_eq ?_) el
    unfold variance
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [ui i (sub hi)]
    ring
  -- Dissipation bound. u >= 1 - delta, so prod_upper gives (1 - delta) prod(u) <= E(u). Then E(u) =
  -- t^2 E(h), because each edge difference u (a e) - u (b e) equals t (h (a e) - h (b e)): the
  -- constants cancel.
  · refine (prod_upper a b hw (u := u) (sub_pos.mpr hd')
      (fun i => by linarith [(abs_le.mp (small i)).1])).trans_eq ?_
    unfold energy
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    -- Both endpoints of every edge lie in S, where u = 1 + t f.
    have ai : a e ∈ S := mem_union_right _ (mem_union_left _ (mem_image_of_mem a (mem_univ e)))
    have bi : b e ∈ S := mem_union_right _ (mem_union_right _ (mem_image_of_mem b (mem_univ e)))
    simp only [ui _ ai,ui _ bi]
    ring

/-- Variant of `close_order` with a radius: if x, y >= 0 and (1 - d) x <= (1 + d) y for every d with 0 <
d < 1 and d <= rho (rho > 0), then x <= y. -/
theorem close_order_small {ρ x y : ℝ} (hr : 0 < ρ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ d : ℝ, 0 < d → d < 1 → d ≤ ρ → (1-d)*x ≤ (1+d)*y) : x ≤ y := by
  -- Reduce to `close_order`. For d in (0, 1) apply the hypothesis at d' = min d rho. Since x, y >=
  -- 0 and d' <= d, (1 - d) x <= (1 - d') x and (1 + d') y <= (1 + d) y, which gives the required
  -- inequality at d.
  apply close_order hx hy
  intro d hd lt
  have le := min_le_left d ρ
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left le 1) hx).trans
    ((h _ (lt_min hd hr) (le.trans_lt lt) (min_le_right d ρ)).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right le 1) hy))

/-- Local variance inequality for any fixed probability law. Hypotheses: w >= 0, C >= 0, p a probability
law on s, and the entropy-dissipation inequality 8 H <= C prod(u) for every normalized density u with |u
- 1| <= rho everywhere (rho > 0). Conclusion: 4 Var(h) <= C E(h) for every potential h. So a rate that
is valid only near equilibrium already controls the variance by the energy, which is the content of the
necessity direction. The step from near-equilibrium to all h is the scaling t -> 0 done with explicit
constants. -/
theorem variance_local {ρ : ℝ} (hρ : 0 < ρ) (a b : E → V) (hw : ∀ e, 0 ≤ w e) (hc : 0 ≤ C)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    (H : ∀ u, Normalized s p u → (∀ i, |(u i).val-1| ≤ ρ) → 8 * entropy s p u ≤ C * prod a b w u)
    (h : V → ℝ) : 4 * variance s p h ≤ C * energy a b w h := by
  -- By `close_order_small` it suffices to show (1 - delta) 4 Var(h) <= (1 + delta) C E(h) for all
  -- delta in (0, 1) with delta <= rho.
  apply close_order_small hρ (mul_nonneg (by norm_num) (variance_nonneg hp h))
    (mul_nonneg hc (energy_nonneg a b hw h))
  intro δ hd hd' small
  -- The probe density of `finite_probe` is within delta <= rho of 1, so the hypothesis H applies to
  -- it.
  obtain ⟨t,u,tp,norm,_,bound,el,pu⟩ := finite_probe a b hw hp hs h hd hd'
  have L := sub_pos.mpr hd'
  have U : 0 < 1+δ := by positivity
  -- Prove the target multiplied by t^2 > 0 (le_of_mul_le_mul_left cancels it afterwards). The chain
  -- is 4 (1 - delta) t^2 Var <= (1 - delta)(1 + delta) 8 H <= (1 - delta)(1 + delta) C prod(u) <=
  -- (1 + delta) C t^2 E(h): multiply the entropy bound by 4 (1 - delta), the hypothesis H at u by
  -- (1 - delta)(1 + delta), and the dissipation bound by C (1 + delta). linarith checks it.
  apply le_of_mul_le_mul_left _ (pow_pos tp 2)
  linarith only [mul_le_mul_of_nonneg_left el (show 0 ≤ 4*(1-δ) by positivity),
    mul_le_mul_of_nonneg_left (H u norm (fun k => (bound k).trans small)) (mul_pos L U).le,
    mul_le_mul_of_nonneg_left pu (mul_nonneg hc U.le)]

/-- Necessary variance inequality for any fixed probability law. Fix a probability law p on s. If 8 H <=
C prod(u) holds for every positive density normalized under this law, it holds in particular for those
within distance 1 of the constant density 1. Applying `variance_local` with rho = 1 gives 4 Var(h) <= C
E(h) for every potential h. -/
theorem variance_necessary (a b : E → V) (hw : ∀ e, 0 ≤ w e) (hc : 0 ≤ C)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    (H : ∀ u, Normalized s p u → 8 * entropy s p u ≤ C * prod a b w u)
    (h : V → ℝ) : 4 * variance s p h ≤ C * energy a b w h := by
  exact variance_local one_pos a b hw hc hp hs (fun u m _ => H u m) h
end Discovery.Entropy
