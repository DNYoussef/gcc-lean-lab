import Discovery.Resistance

/-!
# The sharp rate 8/R: exact infimum, never attained, already seen near equilibrium

Every positive contrast radius suffices, however small.

## What is proved, in plain words

Take a finite network with at least two vertices: edges e join a e to b e with conductance
w e >= 0, and any two vertices are joined by a path of positive-conductance edges. The energy of a
potential h (a real number h k at each vertex k) is the sum over edges of w e * (h a - h b)^2. The
effective-resistance diameter R is the supremum of (h k - h l)^2 / energy h over vertex pairs k, l
and potentials h of positive energy (`diameter`).

An "experiment" is a probability law p on the vertices and a positive density u of mean 1 under p.
Its entropy H is the sum of p k * u k * log (u k). Its dissipation D is the sum over edges of
w e * (u a - u b) * (log u a - log u b).

* `sharp_rate`: the quotients D/H over experiments with H > 0 have infimum exactly 8/R. Every
  quotient is strictly larger than 8/R, so the infimum is never attained.
* `sharp_infimum` allows all probability laws. `positive_infimum` restricts to laws with positive mass
  at every vertex. `local_infimum` imposes that and, for any rho > 0, the bound |u k - 1| <= rho at
  every vertex. All three infima (over experiments with H > 0) equal 8/R. The radius restriction
  alone gives the same value by inclusion (its quotient set lies between the other two).
* For distinct vertices i, j joined by a positive-conductance path, `pair_infimum` gives the
  infimum 8 / resistance(i, j) of D/H over densities with u i + u j = 2 and positive half-half
  entropy H of the pair. `pair_rate` gives the same infimum, with strict non-attainment, when only
  densities passing an extra test are allowed, provided the test admits every density within some
  radius rho > 0 of 1.

Scope: the uniform infimum ranges over all probability laws. For a prescribed law, every quotient
with H > 0 exceeds 8/R, so 8/R bounds its infimum from below whenever its quotient set is nonempty
(a point mass forces H = 0). The pair theorem gives an exact infimum for the half-half law on the
pair. The bounds 8 H <= R D (strict when H > 0) come from the imported files (`uniform_upper`,
`pair_upper`). This file proves the matching upper bound on the infimum: quotients D/H can be made
to approach 8/R arbitrarily closely.

## Idea of the argument

1. Dissipation versus energy (imported). For the potential f = sqrt u, the pointwise inequality
   (x - y)(log x - log y) >= 4 (sqrt x - sqrt y)^2 gives D >= 4 * energy f (`sqrt_bound`).
2. Entropy versus oscillation (imported, `gap_control` and `entropy_control`). Let a^2 and b^2 be
   the smallest and largest values of u. The graph of the convex function x log x lies below its
   chord over [a^2, b^2]. Averaging the chord bound shows that H is at most the entropy of a
   two-point law on the endpoints with the same mean. For a < b, `binary_strict` says twice that
   entropy is strictly less than (b - a)^2, whatever the weights. If a = b, normalization forces
   u = 1 and H = 0. So 2 H is at most the squared oscillation (b - a)^2 of sqrt u.
3. Resistance (imported). By definition of the diameter, the squared oscillation of sqrt u is at
   most R * energy (sqrt u), which is at most R D / 4. Together 8 H <= R D.
4. Sharpness (this file). Choose a potential h and a pair i, j with (h i - h j)^2 / energy h close
   to R. For a fixed law put u = 1 + t g with g = h - mean h, the mean taken under the law. The
   linear term of u log u averages to zero, so as t tends to 0, H / t^2 tends to Var(h) / 2, while
   D / t^2 tends to energy h (density and log-density differences both start at t (g a - g b)).
   Under the half-half law on i and j, Var(h) = (h i - h j)^2 / 4, so the limiting quotient is
   8 * energy h / (h i - h j)^2, close to 8/R for a near-extremal h, with u as close to 1 as we
   like. A small uniform component (`spread`) gives full support and changes the variance only by
   an amount that tends to 0 with it. The proofs use quantitative probes (`finite_probe`,
   `pair_probe`) to show any constant valid near equilibrium must control every potential and
   pair, hence is at least R.
5. Abstract lemma (`rate_lemma`): with R > 0 and D >= 0, "8 H < R D whenever H > 0, and no
   admissible constant is below R" gives "8/R is a strict infimum".

## Published ingredients and related results

Page numbers for [BobkovTetali2006] are from parts/discovery/REFERENCES.md; theorem and example
numbers are from the author's preprint of the paper. As far as we checked:

* Step 1 is known. The proof of Proposition 3.6 in [BobkovTetali2006] reduces to the same pointwise
  comparison, (a - b)^2 <= (1/2)(a^2 - b^2) log (a / b), which is step 1 with a = sqrt x and
  b = sqrt y; it is described there as observed by Diaconis and Saloff-Coste (p. 301).
* Step 2 is known in part. [BobkovTetali2006], Example 3.8, equation (3.11) (p. 303), gives the
  sharp log-Sobolev constant of the two-point space for each weight; they attribute it to Diaconis
  and Saloff-Coste (1996), whom we know only through them. Read in our normalization, for weights
  p, q the sharp coefficient of (b - a)^2 is pq / L(p, q), with L the logarithmic mean
  (p - q) / (log p - log q). Since L(p, q) >= sqrt(pq), the coefficient is at most sqrt(pq) <= 1/2,
  with 1/2 at p = q = 1/2. That weight-free bound, with strictness for a < b, is what step 2 uses;
  Example 3.9 treats general two-point Markov chains (pp. 304-305). We did not find "entropy is at
  most half the squared oscillation of sqrt u, for any law" in the sources consulted, nor the chord
  reduction from many values to two under a name of its own.
* Step 3 uses the variational characterization in `resistance_spec` and `diameter_spec`: the pair
  resistance is the least constant C with (h i - h j)^2 <= C * energy h for all potentials h, and
  the diameter is the least C valid for every pair. This is the Dirichlet principle (see also
  parts/discovery/REFERENCES.md).
* Step 4 is the linearisation technique. [BobkovTetali2006] Proposition 3.5 tests the inequality on
  1 + f/n and lets n grow, which bounds each log-Sobolev constant above by the spectral gap. In the
  proof of their Theorem 6.5 the leading entropy term is half the variance of the perturbation and
  the leading dissipation term is its energy. Their Section 6 studies attainment over densities for
  a prescribed law, which holds when the modified constant is strictly below the spectral-gap value.
  Here the infimum is joint over laws and densities, and every positive-entropy quotient is
  strictly above 8/R.
* [SchlichtingSlowik2017] give capacitary criteria for Poincare inequalities, which control
  variance, and for standard log-Sobolev inequalities, which control the entropy of f^2. The
  abstract reports asymptotically sharp constants for metastable chains. Capacity from a point to a
  disjoint target set is the least energy of a potential equal to 1 at the point and 0 on the set;
  its reciprocal is the effective resistance between them when the set is held at one potential.
  The material consulted contained no modified log-Sobolev statement and no 8/R statement.
* [CaputoDaiPraPosta2007], Lemma 2.1 and Proposition 2.5, derive a modified log-Sobolev inequality
  from a Bochner-type curvature lower bound. The proof here gets its constant from the variational
  characterization of the resistance diameter. The material consulted supplied no curvature proof
  of the uniform 8/R result.

What we did not find stated in the sources consulted: the exact infimum over all laws, 8/R, for a
general network; that the infimum is never attained; and that densities arbitrarily close to
equilibrium already approach it. A failed search does not show these are absent from the literature.

## References

* [BobkovTetali2006] S. G. Bobkov and P. Tetali, "Modified logarithmic Sobolev inequalities in
  discrete settings", J. Theoret. Probab. 19 (2006) 289-336, doi:10.1007/s10959-006-0016-3
  (page numbers from parts/discovery/REFERENCES.md).
* [CaputoDaiPraPosta2007] P. Caputo, P. Dai Pra and G. Posta, "Convex entropy decay via the
  Bochner-Bakry-Emery approach", arXiv:0712.2578 (2007).
* [SchlichtingSlowik2017] A. Schlichting and M. Slowik, "Poincare and logarithmic Sobolev constants
  for metastable Markov chains via capacitary inequalities", arXiv:1705.05135 (2017), Ann. Appl.
  Probab. 29 (2019) 3438-3488 (Definition 1.8 and abstract). -/
noncomputable section
namespace Discovery.Entropy
open Finset Real GK GK.EntropyMixing

/-- `StrictInf S v` says v is the greatest lower bound of S and is not attained: every element
of S is strictly above v, and for any r above v some element of S lies below r. -/
structure StrictInf (S : Set ℝ) (v : ℝ) : Prop where
  strict : ∀ r ∈ S, v < r
  approach : ∀ r, v < r → ∃ q ∈ S, q < r

/-- If `StrictInf S v` holds, then `sInf S = v`. -/
theorem StrictInf.infimum {S : Set ℝ} {v : ℝ} (h : StrictInf S v) : sInf S = v := by
  -- S is nonempty: take an element below v + 1, which exists by the approach property.
  have ne : S.Nonempty := by
    obtain ⟨r,m,_⟩ := h.approach (v+1) (by linarith)
    exact ⟨r,m⟩
  have low : v ∈ lowerBounds S := fun _ m => (h.strict _ m).le
  -- v <= sInf S because v is a lower bound; for the converse, suppose sInf S > v.
  refine le_antisymm ?_ (le_csInf ne low)
  by_contra! large
  -- Then some element r of S is below sInf S, contradicting that sInf S is a lower bound.
  obtain ⟨r,m,bad⟩ := h.approach _ large
  exact not_le.mpr bad (csInf_le ⟨v,low⟩ m)

/-- The set of quotients D x / H x over the "admissible" points x (those with `use x`) at which H x
is positive. The abstract setting of `rate_lemma`: x stands for an experiment, H for its entropy, D
for its dissipation. -/
def Quotients {X : Type*} (use : X → Prop) (H D : X → ℝ) : Set ℝ :=
  {q | ∃ x : X, use x ∧ 0 < H x ∧ q = D x / H x}

/-- Abstract sharpness lemma. Suppose R > 0, D is nonnegative, and 8 H < R D at each admissible
point with H > 0. Assume every nonnegative C satisfying 8 H <= C D on all admissible points also
satisfies R <= C. Then 8/R is the infimum of the admissible quotients D/H, and every such
quotient is strictly greater than it. -/
theorem rate_lemma {X : Type*} {use : X → Prop} {H D : X → ℝ} {R : ℝ}
    (rp : 0 < R) (dp : ∀ x, 0 ≤ D x)
    (lower : ∀ x, use x → 0 < H x → 8*H x < R*D x)
    (necessary : ∀ C, 0 ≤ C → (∀ x, use x → 8*H x ≤ C*D x) → R ≤ C) :
    StrictInf (Quotients use H D) (8 / R) := by
  constructor
  -- Clear the positive denominators in 8/R < D/H to get 8 H < R D, which is `lower`.
  · rintro _ ⟨x,h,p,rfl⟩
    rw [div_lt_div_iff₀ rp p,mul_comm (D x)]
    exact lower x h p
  -- Fix r > 8/R and suppose, for contradiction, that no quotient is below r, so every quotient is
  -- at least r.
  · intro r hr
    have rpos := (div_pos (by norm_num : (0:ℝ)<8) rp).trans hr
    by_contra! hn
    -- Claim: C = 8/r satisfies 8 H <= C D at every admissible x. Then `necessary` applies.
    have contradict := necessary (8/r) (by positivity) (by
      intro x hx
      by_cases p : 0 < H x
      -- H x > 0: x contributes the quotient D/H, which is >= r by assumption, so D >= r H.
      · have g := hn (D x / H x) (show D x / H x ∈ Quotients use H D from ⟨x,hx,p,rfl⟩)
        have ge := (le_div_iff₀ p).mp g
        rw [div_mul_eq_mul_div,le_div_iff₀ rpos]
        -- Multiplying D >= r H by 8 gives 8 H r <= 8 D, which is the claim after dividing by r.
        linarith only [mul_le_mul_of_nonneg_left ge (show (0:ℝ) ≤ 8 by norm_num)]
      -- H x <= 0: then 8 H <= 0 <= (8/r) D because D is nonnegative.
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt p))
          (mul_nonneg (by positivity) (dp x)))
    -- R <= 8/r contradicts r > 8/R.
    have a := (le_div_iff₀ rpos).mp contradict
    have b := (div_lt_iff₀ rp).mp hr
    linarith

variable {V E : Type*} [Fintype E] {a b : E → V} {w : E → ℝ} {i j : V} {ρ C : ℝ}

/-- `Near rho u` means |u k - 1| <= rho at every vertex k. -/
def Near (ρ : ℝ) (u : V → Pos) : Prop := ∀ k, |(u k).val-1| ≤ ρ

/-- Local equivalence between the entropy bound for a chosen pair of vertices and the energy
bound for the squared potential gap across that pair. Assume nonnegative conductances, distinct
vertices i and j, C >= 0 and rho > 0. The half-half entropy bound 8 H <= C D holds for every
positive density within rho of 1 whose values at i and j average to 1 if and only if
(h i - h j)^2 <= C * energy h for every potential h (D is the dissipation on the whole network).
The reverse direction is `pair_upper`. For the forward direction, `pair_probe` produces densities
with arbitrarily small contrast (that is, arbitrarily close to 1) which recover the potential
inequality. -/
theorem local_pair_iff (hw : ∀ e, 0 ≤ w e) (hc : 0 ≤ C) (ne : i ≠ j) (hp : 0 < ρ) :
    (∀ u, (u i : Pos).val+(u j).val=2 → Near ρ u →
      8*pairEntropy i j u ≤ C*prod a b w u) ↔ PairControl a b w i j C := by
  constructor
  · intro H f
    have z := mul_nonneg hc (energy_nonneg a b hw f)
    by_cases eq : f i = f j
    -- If f i = f j the left side (f i - f j)^2 is zero, and C * energy >= 0.
    · simpa [eq] using z
    -- Otherwise it suffices to prove (1-d) X <= (1+d) Y for all small d > 0, where
    -- X = (f i - f j)^2 and Y = C * energy f; letting d tend to 0 gives X <= Y
    -- (`close_order_small`).
    apply close_order_small hp (sq_nonneg _) z
    intro δ hd hd' limit
    -- The probe gives u i + u j = 2, H = pairEntropy i j u > 0, and |u k - 1| <= d <= rho at
    -- every vertex. Its estimate is (1-d) X D <= 8 (1+d) (energy f) H, where D is the dissipation
    -- of u.
    obtain ⟨u,m,q,p,t⟩ := pair_probe a b hw ne f eq hd hd'
    have g := H u m (fun k => (q k).trans limit)
    -- Since (1-d) X and C are nonnegative, the assumed bound 8 H <= C D and the probe estimate give
    -- 8 H (1-d) X <= C (1-d) X D <= 8 H (1+d) Y. Cancel 8 H, which is positive by the probe.
    apply le_of_mul_le_mul_left _ (show 0 < 8*pairEntropy i j u by positivity)
    have l := sub_pos.mpr hd'
    linarith only [mul_le_mul_of_nonneg_left t hc,
      mul_le_mul_of_nonneg_left g (show 0 ≤ (1-δ)*(f i-f j)^2 by positivity)]
  · exact fun ctrl _ m _ => (pair_upper hw hc ne ctrl m).1

/-- The set of D/H for positive densities u on the network with u i + u j = 2, `test u`, and
H > 0. Here H is the half-half entropy at i, j and D is the dissipation on the whole network. -/
def pairRates (a b : E → V) (w : E → ℝ) (i j : V) (test : (V → Pos) → Prop) : Set ℝ :=
  Quotients (fun u => (u i).val+(u j).val=2 ∧ test u) (pairEntropy i j) (prod a b w)

/-- Use all densities or any collection which includes a neighborhood of 1. Assume nonnegative
conductances and distinct vertices i and j joined by a positive-conductance path. If the test admits
every density within some radius rho > 0 of 1, the admissible pair experiments with H > 0 have
strict infimum 8 over the resistance of i and j. Apply `rate_lemma`, using `pair_upper` for
strictness and `local_pair_iff` for minimality. -/
theorem pair_rate (hw : ∀ e, 0 ≤ w e) (path : Linked a b w i j) (ne : i ≠ j)
    {test : (V → Pos) → Prop} (hp : 0 < ρ) (incl : ∀ u, Near ρ u → test u) :
    StrictInf (pairRates a b w i j test) (8 / resistance a b w i j) := by
  -- The resistance r is positive and is the least constant controlling the pair
  -- (`resistance_spec`).
  obtain ⟨rp,crit⟩ := resistance_spec hw path ne
  apply rate_lemma rp (prod_nonneg a b hw)
  -- Strict bound: 8 H <= r D by `pair_upper`, and equality would force H = 0, excluded by H > 0.
  · intro u m p
    obtain ⟨ub,eq⟩ := pair_upper hw rp.le ne ((crit _).mpr le_rfl) m.1
    exact ub.lt_of_ne fun e => p.ne' (eq e)
  -- The admission hypothesis puts every nearby pair-normalized density in the test class. If a
  -- nonnegative C satisfies 8 H <= C D throughout that class, `local_pair_iff` gives
  -- (f i - f j)^2 <= C * energy f for every f. Then `resistance_spec` gives r <= C.
  · intro d hd H
    exact (crit d).mp ((local_pair_iff hw hd ne hp).mp fun u m g => H u ⟨m,incl u g⟩)

/-- With nonnegative conductances and distinct vertices i and j joined by a positive-conductance
path, the infimum of D/H over all normalized half-half experiments with H > 0 is 8 over the pair
resistance. This is `pair_rate` with every density admitted. -/
theorem pair_infimum (hw : ∀ e, 0 ≤ w e) (path : Linked a b w i j) (ne : i ≠ j) :
    sInf (pairRates a b w i j (fun _ => True)) = 8 / resistance a b w i j :=
  (pair_rate hw path ne one_pos (fun _ _ => trivial)).infimum

variable [Fintype V]

/-- Local version of `positive_iff`. Assume nonnegative conductances, C >= 0 and rho > 0. The
bound 8 H <= C D holds for every full-support law and every normalized density within rho of 1
if and only if (h i - h j)^2 <= C * energy h for every potential h and pair i, j (`Controls`).
The reverse direction is `uniform_upper`. For the forward direction, `spread` builds a
full-support law as a mixture: weight 1 - delta on the half-half law on i, j, and weight delta on the
uniform law on all vertices. For any center, the half-half average squared distance is at least
(h i - h j)^2 / 4, since the midpoint minimizes it; this gives (1 - delta)(h i - h j)^2 <=
4 Var(h). The bound on nearby densities gives 4 Var(h) <= C * energy h by `variance_local`. Let
delta tend to 0. -/
theorem local_positive_iff (a b : E → V) (hw : ∀ e, 0 ≤ w e) (hc : 0 ≤ C) (hr : 0 < ρ) :
    (∀ (p : V → ℝ) (u : V → Pos), (∀ k, 0 < p k) → Normalized univ p u → Near ρ u →
      8*entropy univ p u ≤ C*prod a b w u) ↔ Controls a b w C := by
  constructor
  · intro H h i j
    have y := mul_nonneg hc (energy_nonneg a b hw h)
    -- As above, it is enough to show (1-d) (h i - h j)^2 <= (1+d) C energy h for all small d.
    apply close_order (sq_nonneg _) y
    intro δ hd hd'
    -- Take the law from `spread`: (1-d)(h i - h j)^2 <= 4 Var h.
    obtain ⟨p,hp,hs,v⟩ := spread i j hd hd'
    have bound := variance_local hr a b hw hc (fun k _ => (hp k).le) hs
      (fun u norm small => H p u hp norm small) h
    -- The variance bounds give (1-d) (h i - h j)^2 <= C * energy h. Since C * energy h >= 0 and
    -- d > 0, multiplying that right-hand side by 1+d can only increase it.
    exact ((v h).trans bound).trans (le_mul_of_one_le_left y (by linarith))
  · exact fun r _ _ _ h _ => (uniform_upper hw hc r h).1

/-- The set of D/H for experiments (p, u) with H > 0 that satisfy `test p u`. Here p is a
probability law, u is a positive density of mean 1 under p, H is its entropy, and D is its
network dissipation. -/
def rates (a b : E → V) (w : E → ℝ) (test : (V → ℝ) → (V → Pos) → Prop) : Set ℝ :=
  Quotients (X := (V → ℝ) × (V → Pos)) (fun x => Normalized univ x.1 x.2 ∧ test x.1 x.2)
    (fun x => entropy univ x.1 x.2) (fun x => prod a b w x.2)

variable [Nontrivial V]

/-- All experiments, full-support experiments, and every positive-radius neighborhood of equilibrium
have the same optimal uniform constant. Precisely: take nonnegative conductances on a connected
finite network with at least two vertices, and let rho > 0. If the admissible experiments include
every one with full-support law and density within rho of 1, then the quotients D/H over admissible
experiments with H > 0 have strict infimum 8/R, where R is the resistance diameter. So 8 H < R D
whenever H > 0, and no constant C < R satisfies 8 H <= C D even on the nearly constant full-support
densities. Proof: apply `rate_lemma` with the strict bound from `uniform_upper` and the minimality
of the diameter from `local_positive_iff`. -/
theorem sharp_rate (hw : ∀ e, 0 ≤ w e) (conn : Connected a b w)
    {test : (V → ℝ) → (V → Pos) → Prop} (hr : 0 < ρ)
    (incl : ∀ p u, (∀ k, 0 < p k) → Near ρ u → test p u) :
    StrictInf (rates a b w test) (8 / diameter a b w) := by
  -- The diameter R is positive and is the least C for which (h k - h l)^2 <= C * energy h for every
  -- potential h and every pair k, l.
  obtain ⟨rp,crit⟩ := diameter_spec hw conn
  unfold rates
  refine rate_lemma rp ?_ ?_ ?_
  · exact fun x => prod_nonneg a b hw x.2
  -- Strict bound: 8 H <= R D by `uniform_upper`; equality forces H = 0, excluded by H > 0.
  · intro x m p
    obtain ⟨ub,eq⟩ := uniform_upper hw rp.le ((crit _).mpr le_rfl) m.1
    exact ub.lt_of_ne fun e => p.ne' (eq e)
  -- A nonnegative d with 8 H <= d D on all admitted experiments has it on the full-support nearby
  -- experiments by `incl`. Then `local_positive_iff` gives pair control and `diameter_spec` gives
  -- R <= d.
  · intro d hd H
    exact (crit d).mp ((local_positive_iff a b hw hd hr).mp fun p u pos norm small =>
      H (p,u) ⟨norm,incl p u pos small⟩)

/-- Over all experiments with H > 0, the infimum of D/H is 8 divided by the resistance diameter.
This is `sharp_rate` with `test` always true. -/
theorem sharp_infimum (hw : ∀ e, 0 ≤ w e) (conn : Connected a b w) :
    sInf (rates a b w (fun _ _ => True)) = 8 / diameter a b w :=
  (sharp_rate hw conn one_pos (fun _ _ _ _ => trivial)).infimum

/-- Restricting to full-support laws p (with H > 0) does not change the infimum 8 over the
resistance diameter. -/
theorem positive_infimum (hw : ∀ e, 0 ≤ w e) (conn : Connected a b w) :
    sInf (rates a b w (fun p _ => ∀ k, 0 < p k)) = 8 / diameter a b w :=
  (sharp_rate hw conn one_pos (fun _ _ pos _ => pos)).infimum

/-- Restricting to full-support laws and to densities within any radius rho > 0 of 1 does not change
the infimum 8 over the resistance diameter: the sharp constant is already seen arbitrarily near
equilibrium. -/
theorem local_infimum (hw : ∀ e, 0 ≤ w e) (conn : Connected a b w) (hr : 0 < ρ) :
    sInf (rates a b w (fun p u => (∀ k, 0 < p k) ∧ Near ρ u)) = 8 / diameter a b w :=
  (sharp_rate hw conn hr (fun _ _ pos small => ⟨pos,small⟩)).infimum
end Discovery.Entropy
