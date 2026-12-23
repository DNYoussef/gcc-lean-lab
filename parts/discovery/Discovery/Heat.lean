import Discovery.Diameter
import Discovery.Scalar

/-! Gasket dissipation and heat flow. The rescaling and integrating-factor
steps follow GKResearchLab/EntropyMixing.lean, now with exact geometry.

What is proved, in plain words. On the level-n graph of the Sierpinski gasket (each edge has
conductance (5/3)^n), let u be a positive density relative to a vertex law p, and let H be its
relative entropy and D its dissipation (the rate at which heat flow loses entropy).
* `dirichlet_diameter`: one constant R bounds the squared gap, (u v - u z)^2 <= R * dirichlet u,
  for every function u of finite energy and every pair of vertices v, z (of any finite level)
  exactly when R >= 2/3. So 2/3 is the exact resistance diameter of the gasket in this
  normalization.
* `entropy_twelve`: 12 H <= D for every finite vertex set s that lies inside level n and every
  normalized pair (p, u) on s, with equality only when H = 0. The law p may have zero weights.
* `decay_support`: on [a, b] with a <= b, if u stays normalized on s throughout and satisfies the
  weak heat equation (`HeatAt`) at every time, the entropy obeys
  H(u b) <= exp(-12 (b - a)) H(u a), in the renormalized clock. `decay_twelve` is the full level-n
  case, where only normalization at time a is assumed (the heat equation preserves it).
* Under the hypotheses of `decay_twelve`, `variation_twelve` bounds the
  square of half the p-weighted sum of |u b i - 1| by exp(-12 (b - a))
  times the entropy at time a.
* `physical_decay`: with a <= b, initial normalization at a on the full level-n graph and the
  physical weak heat equation (`PhysicalAt`) throughout, the rate is 2 / 5^n, that is
  both H(u b) and the squared variation at b are at most exp(-2 (b - a) / 5^n) H(u a).

Idea of the argument. (1) The edge inequality 4 (sqrt y - sqrt x)^2 <= (y - x)(log y - log x) gives
D >= 4 E, where E is the level-n energy of sqrt u (`gasket_dissipation`). (2) Twice the entropy is
at most any bound on the squared oscillation of sqrt u over the support (imported `entropy_control`),
and that squared oscillation is at most the resistance diameter 2/3 times E (`sharp_osc`). So
2 H <= (2/3) E, and with 4 E <= D this gives 12 H <= D. (3) Along the flow dH/dt = -D
(`HeatAt.entropy_deriv`), so F(t) = exp(12 t) H(t) has derivative exp(12 t)(12 H - D) <= 0 and is
nonincreasing, which gives the decay. (4) Total variation is controlled by entropy through
`variation_sq_le`, a Pinsker-type bound (with a weaker constant than Pinsker's) proved in
`GKResearchLab/EntropyMixing.lean` with Cauchy-Schwarz and a Hellinger-type bound.
(5) The physical clock differs from the renormalized one by the factor 6 * 5^n, which turns the
rate 12 into 12 / (6 * 5^n) = 2 / 5^n. The earlier `physical_mixing` in
`GKResearchLab/EntropyMixing.lean` states the weaker rate 1/(4 * 5^n), which is 8 times smaller.

Comparison with the literature. Step (3) is the standard route from a modified logarithmic Sobolev
inequality to exponential entropy decay: differentiate the relative entropy along the semigroup
(derivative minus the entropy-production form), apply the inequality, integrate. [BobkovTetali2006]
do this in Lemma 2.3 and Theorem 2.4 (Section 2, p. 5) for finite Markov chains and obtain
D(mu_t || pi) <= D(mu_0 || pi) exp(-2 rho_0 t), where rho_0 is the modified log-Sobolev constant of
their inequality (1.5). Both arguments differentiate the entropy and bound its derivative; the
Lean proof then shows that exp(12 t) H(t) is nonincreasing. Both derive exponential decay from an
entropy-production inequality; here the input constant 12 comes from `entropy_twelve` and the gasket
resistance bound,
whereas [BobkovTetali2006] take the constant as a hypothesis. The resistance metric on the gasket is
defined in [CucuringuStrichartz2008] by 1/R = min E(u) over u with u(x) = 0 and u(y) = 1 (formula
(1.1), p. 319). For distinct points with positive finite resistance, rescale a potential with
nonzero gap to boundary values 0 and 1: then R is the least constant in the squared-gap bound,
which is the pointwise bound used here. The energy normalization (5/3)^n is the
standard one (p. 320 there). We did not find the value 2/3 of the resistance diameter, or the rate
12, stated in the sources consulted.

References
[BobkovTetali2006] S. G. Bobkov, P. Tetali, "Modified Logarithmic Sobolev Inequalities in Discrete
  Settings", J. Theoret. Probab. 19 (2006) 289-336, doi:10.1007/s10959-006-0016-3.
  Numbering follows the authors' manuscript at https://tetali.math.gatech.edu/PUBLIS/BT_ENT.pdf
[CucuringuStrichartz2008] M. Cucuringu, R. S. Strichartz, "Infinitesimal resistance metrics on
  Sierpinski gasket type fractals", Analysis 28 (2008) 319-331, doi:10.1524/anly.2008.0917.
  Pages 319-320, (1.1) and the standard energy normalization.
  https://www.stats.ox.ac.uk/~cucuring/Infinitesimal_Resistance_Metrics.pdf -/
noncomputable section
namespace Discovery.Gasket
open Finset Real GK GK.Gasket GK.EntropyMixing

/-- The exact resistance diameter of the gasket. One constant R satisfies
(u v - u z)^2 <= R * dirichlet u for every function u of finite energy and all vertices v, z
if and only if R >= 2/3. Here `dirichlet u` is the supremum over levels of the renormalized graph
energy. -/
theorem dirichlet_diameter (R : ℝ) :
    (∀ u : Data, FiniteEnergy u → ∀ v z : Vertex,
      (u v-u z)^2 ≤ R*dirichlet u) ↔ 2/3 ≤ R := by
  constructor
  -- Necessity: the harmonic extension of the boundary values (1, -1, 0) has energy 6 at every
  -- level, and its corners a, b differ by 2. So 4 <= 6 R, that is R >= 2/3.
  · intro h
    have e : IsHarmonic extremal := extension_harmonic _
    have g := h extremal e.finite (.outer .a) (.outer .b)
    have t : dirichlet extremal = 6 :=
      e.dirichlet_eq.trans ((e.energy_constant 0).symm.trans (extremal_energy 0))
    rw [t] at g
    change ((1:ℝ)- -1)^2 ≤ R*6 at g
    linarith
  -- Sufficiency: `limit_osc` gives (u v - u z)^2 <= (2/3) dirichlet u, and (2/3) <= R with
  -- dirichlet u >= 0 (the level-0 energy is a lower bound of the supremum).
  · intro h u hu i j
    have pe : 0 ≤ dirichlet u := (cost_pos u 0 .root).trans (hu.le 0)
    exact (limit_osc hu i j).trans (mul_le_mul_of_nonneg_right h pe)

/-- Includes zero vertex weights, arbitrary finite supports in level n,
and all positive densities normalized on that support. The conclusion is 12 H <= D, and equality
forces H = 0. Here "normalized on s" means the weights p are nonnegative with total 1 on s and the
density u has p-mean 1 on s. -/
theorem entropy_twelve {s : Finset Vertex} {p : Data} {u : Vertex → Pos}
    (h : Normalized s p u) {n : ℕ} (hs : ∀ i ∈ s, birth i ≤ n) :
    12*entropy s p u ≤ dissipation u n ∧
      (12*entropy s p u = dissipation u n → entropy s p u = 0) := by
  -- Entropy control: 2 H is at most A, any bound on the squared oscillation of sqrt u over s. By
  -- `sharp_osc` we may take A = (2/3) E, where E is the energy of sqrt u at level n.
  obtain ⟨he,hz⟩ := Discovery.Entropy.entropy_control h fun i hi j hj =>
    sharp_osc (fun v => √(u v).val) n (hs i hi) (hs j hj)
  -- Dissipation bound: 4 E(sqrt u) <= D.
  have d := gasket_dissipation u n
  constructor
  -- Combine: 12 H = 6 (2 H) <= 6 (2/3) E = 4 E <= D, a linear chain of the two bounds.
  · linarith only [he,d]
  -- Equality case: 12 H = D squeezes the chain, so 2 H equals A, and the equality clause of
  -- `entropy_control` then gives A = 0, hence H = 0 (the last linear step).
  intro t
  have r := hz (by linarith only [he,d,t])
  linarith only [he,d,t,r]

/-- Entropy decay on any finite support. If the density stays normalized on s (a set of vertices
of birth at most n) and satisfies the weak heat equation at every time in [a, b] (a <= b), then
H(u b) <= exp(-12 (b - a)) H(u a). -/
theorem decay_support {s : Finset Vertex} {p : Data} {u : ℝ → Vertex → Pos}
    {n : ℕ} (hs : ∀ i ∈ s, birth i ≤ n) {a b : ℝ} (hab : a ≤ b)
    (hm : ∀ t ∈ Set.Icc a b, Normalized s p (u t))
    (heat : ∀ t ∈ Set.Icc a b, ∃ v, HeatAt s p u v n t) :
    entropy s p (u b) ≤ exp (-12 * (b-a)) * entropy s p (u a) := by
  -- H(t) is the entropy at time t, and F(t) = exp(12 t) H(t) is the entropy with an integrating
  -- factor. The goal is F b <= F a, and then dividing by exp(12 b) gives the decay.
  let H := fun t => entropy s p (u t)
  let F := fun t => exp (12 * t) * H t
  -- Product rule: F has derivative exp(12 t) (12 H - D), because the heat flow gives dH/dt = -D.
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt F (exp (12 * t) * (12 * H t - dissipation (u t) n)) t := by
    obtain ⟨v,hv⟩ := heat t ht
    apply ((((hasDerivAt_id' t).const_mul 12).exp).mul hv.entropy_deriv).congr_deriv
    dsimp [H]
    ring
  -- F is nonincreasing on [a, b]: a continuous function whose derivative is nonpositive inside the
  -- interval (mean value theorem). The derivative is nonpositive since 12 H <= D (`entropy_twelve`).
  have hmono : AntitoneOn F (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (sub_nonpos.mpr (entropy_twelve (hm t (interior_subset ht)) hs).1)
  have he := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  -- Multiply the target by the positive number exp(12 b) and use exp(12 b) exp(-12 (b - a)) =
  -- exp(12 a); the target becomes exactly F b <= F a.
  apply le_of_mul_le_mul_left _ (exp_pos (12 * b))
  rw [← mul_assoc, ← exp_add, show 12*b + -12*(b-a) = 12*a by ring]
  exact he

/-- Entropy decay on the full level-n vertex set. Only the initial normalization is assumed: the
weak heat equation preserves normalization (`mass_conservation`), so `decay_support` applies. -/
theorem decay_twelve {p : Data} {u : ℝ → Vertex → Pos}
    {n : ℕ} {a b : ℝ} (hab : a ≤ b) (ha : Normalized (graphVertices n) p (u a))
    (heat : ∀ t ∈ Set.Icc a b, ∃ v, HeatAt (graphVertices n) p u v n t) :
    entropy (graphVertices n) p (u b) ≤
      exp (-12 * (b-a)) * entropy (graphVertices n) p (u a) :=
  decay_support (fun _ hi => mem_graphVertices.mp hi) hab (mass_conservation ha heat) heat

/-- Total variation is half the weighted sum of |u i - 1|. Its square at time b is at most the
entropy at time b (`variation_sq_le`), which `decay_twelve` bounds by exp(-12 (b - a)) times the
entropy at time a. -/
theorem variation_twelve {p : Data} {u : ℝ → Vertex → Pos}
    {n : ℕ} {a b : ℝ} (hab : a ≤ b) (ha : Normalized (graphVertices n) p (u a))
    (heat : ∀ t ∈ Set.Icc a b, ∃ v, HeatAt (graphVertices n) p u v n t) :
    (variation (graphVertices n) p (u b))^2 ≤
      exp (-12 * (b-a)) * entropy (graphVertices n) p (u a) :=
  (variation_sq_le (mass_conservation ha heat b (Set.right_mem_Icc.mpr hab))).trans
    (decay_twelve hab ha heat)

/-- In the physical clock the rate is 2/5^n. On the full level-n vertex set, assume a <= b,
normalization at time a, and the physical weak heat equation (`PhysicalAt`) throughout [a, b].
Then both the entropy and the squared total variation at b are at most exp(-2 (b - a) / 5^n) times
the entropy at a. -/
theorem physical_decay {p : Data} {u : ℝ → Vertex → Pos}
    {n : ℕ} {a b : ℝ} (hab : a ≤ b) (ha : Normalized (graphVertices n) p (u a))
    (heat : ∀ t ∈ Set.Icc a b, ∃ v, PhysicalAt p u v n t) :
    let bound := exp (-(2*(b-a))/5^n) * entropy (graphVertices n) p (u a)
    entropy (graphVertices n) p (u b) ≤ bound ∧
    (variation (graphVertices n) p (u b))^2 ≤ bound := by
  -- Write k = 6 * 5^n. A renormalized time r corresponds to physical time k r, so U r = u (k r)
  -- is the renormalized solution on [a/k, b/k].
  let k : ℝ := 6*5^n
  have hk : 0 < k := by unfold k; positivity
  let U := fun r => u (k*r)
  have hid (x : ℝ) : U (x/k) = u x := by unfold U; rw [mul_div_cancel₀ _ hk.ne']
  -- Rescaling time turns the physical weak equation into the renormalized one (`PhysicalAt.rescale`).
  have h' : ∀ t ∈ Set.Icc (a/k) (b/k), ∃ v, HeatAt (graphVertices n) p U v n t := by
    intro t ht
    obtain ⟨v,hv⟩ := heat (k*t) ⟨(div_le_iff₀' hk).mp ht.1, (le_div_iff₀' hk).mp ht.2⟩
    exact ⟨_, hv.rescale⟩
  have hab' := div_le_div_of_nonneg_right hab hk.le
  have ha' : Normalized (graphVertices n) p (U (a/k)) := by rw [hid]; exact ha
  have he := decay_twelve hab' ha' h'
  have ht := variation_twelve hab' ha' h'
  -- The exponent is -12 (b - a)/k = -12 (b - a) / (6 * 5^n) = -2 (b - a) / 5^n.
  have hrate : -(12:ℝ) * (b/k-a/k) = -(2*(b-a))/5^n := by
    unfold k
    field_simp
    ring
  rw [hrate,hid,hid] at he ht
  exact ⟨he,ht⟩

end Discovery.Gasket
