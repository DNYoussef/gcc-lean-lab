import Discovery.Edges

/-! Sharpness of 12 over vertex laws at every level. This includes
full-support laws and arbitrarily small deviations from equilibrium.

What is proved, in plain words. On the level-n graph of the Sierpinski gasket (conductance (5/3)^n
per edge, `GK.Gasket`), consider an experiment: a vertex law p and a positive density u of mean 1
under p. Its entropy is H = `entropy` and its dissipation is D = `dissipation u n`. The imported
file `Discovery.Heat` proves 12 H <= D, with equality only when H = 0 (`entropy_twelve`). Here we
show that 12 cannot be raised, even if we only look at laws with every vertex weight positive and
densities within any radius rho > 0 of 1:
* `necessary`: if 8 H <= C D holds for all such experiments, then C >= 2/3 (the resistance diameter
  of the gasket graph, `diameter_exact`), so 8/C <= 12.
* `sharp_rate`: let rho > 0. Over normalized experiments with H > 0 that pass a test admitting
  every full-support experiment with |u k - 1| <= rho at every vertex k, the infimum of D/H is
  exactly 12, and every quotient exceeds 12.
* `infimum` and `local_infimum`: the infimum is 12 with no restriction, and 12 with the full-support,
  within-rho restriction, at every level n.
* `counterexample`: for every k > 12 there is a full-support experiment within rho of 1 with
  H > 0 and D < k H.

Idea of the argument. This is the abstract sharpness lemma `rate_lemma` (`Discovery.SharpRate`)
applied to R = 2/3, since 8/R = 12. Its three inputs are: D >= 0 (a sum of nonnegative terms), the
strict inequality 12 H < D when H > 0 (`entropy_twelve`), and a necessity statement (`necessary`).
For necessity, fix a potential f and a pair i, j. For small delta, `spread_on` gives a full-support
law p putting most of its mass on the pair, so that (1 - delta)(f i - f j)^2 <= 4 variance_p(f).
`variance_local` then applies the local certificate to probe densities equal to
1 + t (f - mean_p f) on level n and within delta (at most rho) of 1 at every vertex, for small t:
their entropy and dissipation are, to leading order, t^2 variance/2 and t^2 energy, so cancelling
t^2 gives 4 variance_p(f) <= C energy f. Combining,
(1 - delta)(f i - f j)^2 <= (1 + delta) C energy f, and delta -> 0 (`close_order`) gives
(f i - f j)^2 <= C energy f for all f, that is, C is at least the resistance diameter 2/3.

Comparison with the literature. The conductance (5/3)^n is the standard renormalization of the
gasket [CucuringuStrichartz2008] (p. 320; the standard energy has renormalization factor 3/5). The
resistance between two points there is defined by 1/R = min E(u) over u with u(x) = 0 and u(y) = 1
(formula (1.1), p. 319). For distinct points with positive finite resistance, rescale a potential
with nonzero gap to boundary values 0 and 1: R is then the least constant in the pointwise bound
|u(x) - u(y)|^2 <= R E(u).
The value 2/3 for the resistance diameter and the resulting sharp constant 12 over vertex laws
were not found stated in the sources consulted. On a finite network with at least two vertices,
nonnegative conductances and positive-conductance paths between every pair, the same method gives
the sharp rate 8/R of `Discovery.SharpRate`, with R the resistance diameter. Bobkov and Tetali discuss
fixed two-point laws in
[BobkovTetali2006] (Example 3.9, and the biased two-point constants are in Example 3.8, formula
(3.11)). The linearization idea in `necessary` is the one used in [BobkovTetali2006]
(Proposition 3.5): apply the inequality to small perturbations 1 + f/n of the constant density at
a fixed law and let n grow. Here we use that linearization for each full-support law in a family
whose mass concentrates on a chosen pair of vertices, which is what reaches the resistance
diameter.

References
[BobkovTetali2006] S. G. Bobkov, P. Tetali, "Modified Logarithmic Sobolev Inequalities in Discrete
  Settings", J. Theoret. Probab. 19 (2006) 289-336, doi:10.1007/s10959-006-0016-3.
[CucuringuStrichartz2008] M. Cucuringu, R. S. Strichartz, "Infinitesimal resistance metrics on
  Sierpinski gasket type fractals", Analysis 28 (2008) 319-331, doi:10.1524/anly.2008.0917. -/
noncomputable section
namespace Discovery.Gasket
open GK GK.Gasket GK.EntropyMixing
open Discovery.Entropy (Quotients StrictInf Near)

/-- The set of quotients D/H over all experiments (p, u) on the level-n gasket that are normalized
(p a probability on the vertices, u a density of mean 1), pass the given test, and have H > 0. -/
def rates (n : ℕ) (test : Data → (Vertex → Pos) → Prop) : Set ℝ :=
  Quotients (X := Data × (Vertex → Pos))
    (fun x => Normalized (graphVertices n) x.1 x.2 ∧ test x.1 x.2)
    (fun x => entropy (graphVertices n) x.1 x.2) (fun x => dissipation x.2 n)

/-- Even a local certificate for full-support laws cannot improve 2/3. If 8 H <= C D holds for
every full-support law and every normalized density within rho of 1 (rho > 0, C >= 0), then
C >= 2/3, the resistance diameter of the level-n gasket (`diameter_exact`). -/
theorem necessary (n : ℕ) {ρ C : ℝ} (hr : 0 < ρ) (hc : 0 ≤ C)
    (H : ∀ (p : Data) (u : Vertex → Pos), (∀ k ∈ graphVertices n, 0 < p k) →
      Normalized (graphVertices n) p u → Near ρ u →
      8*entropy (graphVertices n) p u ≤ C*dissipation u n) : 2/3 ≤ C := by
  -- It suffices to show (f i - f j)^2 <= C * energy f for all potentials f and level-n vertices.
  apply (diameter_exact n C).mp
  intro f i j hi hj
  have eg : 0 ≤ graphEnergy f n := cost_pos f n .root
  have y := mul_nonneg hc eg
  -- Compare up to a factor: (1 - delta) X <= (1 + delta) Y for all small delta forces X <= Y.
  apply Discovery.Entropy.close_order (sq_nonneg _) y
  intro δ hd hd'
  -- A full-support law with variance of f at least (1 - delta)/4 times (f i - f j)^2.
  obtain ⟨p,hp,hs,v⟩ := Discovery.Entropy.spread_on
    (mem_graphVertices.mpr hi) (mem_graphVertices.mpr hj) hd hd'
  -- The local certificate, applied to densities near 1 built from f, gives 4 variance <= C energy.
  have l := Discovery.Entropy.variance_local hr (src n) (dst n) (weight_nonneg n) hc
    (fun k _ => (hp k).le) hs
    (fun u norm small => by rw [prod_eq]; exact H p u (fun k _ => hp k) norm small) f
  -- Chain: (1-delta)(f i - f j)^2 <= 4 variance <= C energy <= (1+delta) C energy.
  rw [energy_eq] at l
  exact ((v f).trans l).trans (le_mul_of_one_le_left y (by linarith))

/-- Fix rho > 0. Among normalized experiments with H > 0 passing a test that admits every
full-support law and density within rho of 1, the infimum of D/H is exactly 12, and every quotient
exceeds 12 (`StrictInf`). This is
`rate_lemma` with R = 2/3: nonnegativity of D, the strict bound 12 H < D from `entropy_twelve`, and
`necessary` for the matching lower bound on any valid constant. -/
theorem sharp_rate (n : ℕ) {ρ : ℝ} {test : Data → (Vertex → Pos) → Prop}
    (hr : 0 < ρ) (incl : ∀ p u, (∀ i ∈ graphVertices n, 0 < p i) → Near ρ u → test p u) :
    StrictInf (rates n test) 12 := by
  unfold rates
  -- Rewrite 12 as 8/R with R = 2/3, the form `rate_lemma` expects.
  rw [show (12:ℝ) = 8/(2/3) by norm_num]
  refine Discovery.Entropy.rate_lemma (by norm_num) ?_ ?_ ?_
  -- Dissipation is nonnegative: it equals the edge-list form, a sum of nonnegative terms.
  · intro x
    rw [← prod_eq]
    exact Discovery.Entropy.prod_nonneg _ _ (weight_nonneg n) _
  -- 12 H <= D with equality only if H = 0, so H > 0 gives the strict inequality 12 H < D.
  · intro x hx pos
    obtain ⟨l,e⟩ := entropy_twelve hx.1 (fun _ h => mem_graphVertices.mp h)
    have t := l.lt_of_ne (fun h => pos.ne' (e h))
    linarith only [t]
  -- Any valid constant C (8 H <= C D) must be at least 2/3, by `necessary`.
  · intro c hc H
    exact necessary n hr hc (fun p u hp norm small =>
      H (p,u) ⟨norm,incl p u hp small⟩)

/-- Among all normalized experiments on the level-n gasket with H > 0, the infimum of D/H is
exactly 12. -/
theorem infimum (n : ℕ) : sInf (rates n (fun _ _ => True)) = 12 :=
  (sharp_rate n one_pos (fun _ _ _ _ => trivial)).infimum

/-- Restricting to full-support laws and densities within any radius rho > 0 of 1 does not change
the infimum: it is still exactly 12. -/
theorem local_infimum (n : ℕ) {ρ : ℝ} (hr : 0 < ρ) :
    sInf (rates n (fun p u => (∀ i ∈ graphVertices n, 0 < p i) ∧ Near ρ u)) = 12 :=
  (sharp_rate n hr (fun _ _ pos near => ⟨pos,near⟩)).infimum

/-- There is a counterexample to every larger rate at every level, in
every positive-radius neighborhood, using strictly positive vertex weights. That is, for k > 12 some
normalized full-support experiment within rho of 1 has H > 0 and D < k H. It is read off from the
fact that 12 is the infimum (`approach`): some quotient D/H lies below k. -/
theorem counterexample (n : ℕ) {ρ k : ℝ} (hr : 0 < ρ) (hk : 12 < k) :
    ∃ (p : Data) (u : Vertex → Pos), Normalized (graphVertices n) p u ∧
      (∀ i ∈ graphVertices n, 0 < p i) ∧ Near ρ u ∧ 0 < entropy (graphVertices n) p u ∧
      dissipation u n < k*entropy (graphVertices n) p u := by
  -- Apply sharpness with the test "full support and within rho of 1", then pick a quotient below k.
  have H := sharp_rate n (test := fun p u => (∀ i ∈ graphVertices n, 0 < p i) ∧ Near ρ u)
    hr (fun _ _ pos near => ⟨pos,near⟩)
  obtain ⟨_,⟨x,⟨norm,hp,near⟩,pos,rfl⟩,lt⟩ := H.approach k hk
  exact ⟨x.1,x.2,norm,hp,near,pos,(div_lt_iff₀ pos).mp lt⟩
end Discovery.Gasket
