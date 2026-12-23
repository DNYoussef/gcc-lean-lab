import GKResearchBridges
import GKRelatives.Gasket

/-!
# Entropy decay on all finite Sierpiński gasket graphs

For positive normalized densities, the renormalized dissipation dominates
3/2 times the relative entropy, independently of graph level or vertex
probability weights. The proof combines the scalar logarithmic mean estimate
with harmonic defect control at each refinement. It also gives a general
finite-network criterion using an oscillation inequality.

For the time-dependent bound, the input is a positive solution of the weak
graph heat equation, normalized initially. The proof derives conservation
of mass and the entropy identity, then gives decay estimates for entropy
and squared total variation. A level-n edge has conductance (5/3)^n in
renormalized time and 1/(6·3ⁿ) in the physical-time version.
Existence of solutions, optimality of the rate and passage to a continuum
limit are outside the scope of this module.

What is proved, in plain words. Write u for the density of a probability
law relative to a reference probability p on the vertices of the level-n
gasket graph, and Ent(u) = sum p u log u for its relative entropy. The
dissipation D(u) is the renormalized energy pairing of u with log u, which
is the rate at which a reversible diffusion loses entropy. The main
inequality is (3/2) Ent(u) <= D(u), with the constant 3/2 independent of
n and of p. For a positive weak solution normalized initially, both Ent(u_b)
and the squared total variation distance at b are at most exp(-(3/2)(b-a))
times the initial entropy Ent(u_a). In physical time the rate is 1/(4*5^n).

Idea of the argument.
1. Scalar step (`entropy_le_osc`). With a = min u and b = max u, the bound
   log u <= u - 1 and (u - a)(b - u) >= 0 give Ent(u) <= a + b - 1 - ab,
   and a + b - 1 - ab <= (sqrt b - sqrt a)^2 because (sqrt(ab) - 1)^2 >= 0.
   So entropy is at most the squared oscillation of sqrt u.
2. Network step (`network`, `gasket_dissipation`). If the squared
   difference of any two values is at most R times the energy (R is an
   upper bound for the effective resistance, by the dual form of
   Thomson's principle [DoyleSnell2000]), then Ent(u) <= R * E(sqrt u). On the other hand
   4 (sqrt b - sqrt a)^2 <= (b - a)(log b - log a) edge by edge, so
   4 E(sqrt u) <= D(u). Together 4 Ent(u) <= R D(u).
3. Gasket step (`gasket_osc`). Energy at level n+1 is energy at level n
   plus a defect term, and the new vertex values are the harmonic
   extension (weights 1/5, 2/5, 2/5) plus a correction controlled by that
   defect. Tracking the squared distance of all vertices from one centre c
   gives the radius bound, hence R = 8/3 and the rate 4/R = 3/2.
   This bound is a proof artefact: we do not claim 8/3 is the resistance
   diameter or that the rate 3/2 is optimal.
4. Dynamics (`HeatAt.entropy_deriv`, `heat_decay`). Testing the weak
   equation with log u + 1 gives d/dt Ent = -D. Then e^{3t/2} Ent(t) has
   non-positive derivative, so it is non-increasing. Testing with the
   constant 1 gives conservation of mass (`mass_conservation`).
5. Total variation (`variation_sq_le`). Cauchy-Schwarz applied to
   sqrt p |sqrt u - 1| times sqrt p (sqrt u + 1), plus the pointwise bound
   (sqrt x - 1)^2 <= x log x - x + 1, gives TV^2 <= Ent. This is a weaker
   constant than the usual Pinsker inequality, by a factor of two.
6. Physical time (`PhysicalAt.rescale`, `physical_mixing`). Multiplying
   time by 6*5^n turns conductance 1/(6*3^n) into (5/3)^n.

Comparison with the literature. That entropy decays exponentially under a
reversible Markov dynamics once a modified log-Sobolev inequality holds is
standard, and [BobkovTetali2006] define and study these constants for
finite chains (full text read). That the energy on the gasket graphs is
renormalized by (5/3)^n per level, so that energies increase to a limit,
is also standard: [CucuringuStrichartz2008] give 3/5 as the standard
renormalization factor and [ObergTsougkas2014] give r = 3/5 and note that
the level energies E_m are nondecreasing in m, so their limit exists in
[0, infinity] (sections read). We did not
find a modified log-Sobolev constant that is uniform over all gasket graph
levels, with an explicit value such as 3/2, stated in the sources
consulted (searches: entropy decay on the Sierpinski gasket; modified
log-Sobolev with resistance diameter; entropy bounded by oscillation of the
square root density; closest papers opened: [BobkovTetali2006],
[ObergTsougkas2014]). The proof of Proposition 3.6 of [BobkovTetali2006]
credits Diaconis and Saloff-Coste with an estimate that gives the scalar
edge inequality after inserting square roots and rewriting the logarithm.
The remaining steps here bound entropy by the squared oscillation of the square root
density and control that oscillation through gasket resistance. For total variation,
Pinsker's inequality
(TV^2 <= Ent/2 in the normalization used here) is stated in
[WikiPinsker2026]; our bound with constant 1 uses Hellinger-type
comparison and Cauchy-Schwarz, a route we did not see on that page, and it
is implied by Pinsker's inequality rather than extending it.

References
* [BobkovTetali2006] S. G. Bobkov and P. Tetali, "Modified Logarithmic Sobolev Inequalities in
  Discrete Settings", J. Theoret. Probab. 19 (2006), doi:10.1007/s10959-006-0016-3
  (author-hosted preprint, full text; page range not confirmed).
* [DoyleSnell2000] P. G. Doyle and J. L. Snell, "Random walks and electric networks",
  arXiv:math/0001057, 2000. Section 1.3.5, Exercise 1.3.11, dual form of Thomson's principle (section read).
* [CucuringuStrichartz2008] M. Cucuringu and R. S. Strichartz, "Infinitesimal resistance metrics
  on Sierpinski gasket type fractals", Analysis 28 (2008), doi:10.1524/anly.2008.0917.
  Introduction: resistance metric and renormalization factor 3/5 (section read).
* [ObergTsougkas2014] A. Oberg and K. Tsougkas, "The Kusuoka measure and the energy Laplacian
  on level-k Sierpinski gaskets", arXiv:1411.2371, 2014 (version 3). Section 1: r = 3/5 for the
  ordinary gasket and nondecreasing level energies with a limit (HTML version read).
* [WikiPinsker2026] Wikipedia contributors, "Pinsker's inequality", Wikipedia, page read
  2026-12-17 (no identifier). Statement with total variation in [0,1] and constant 1/2.
-/

noncomputable section
open Finset Real GK.Gasket
namespace GK.EntropyMixing

/-- Relative entropy `sum p u log u` when p is a probability and u a density relative to p
(that is, the entropy of the law with weights `p * u` against the law with weights `p`). -/
def entropy {ι : Type*} (s : Finset ι) (p : ι → ℝ) (u : ι → Pos) :=
  ∑ i ∈ s, p i * ((u i).val * log (u i).val)

/-- A probability weight and a density with unit mass on a finite set: the weights p are
nonnegative and sum to 1, and the weights `p * u` also sum to 1. -/
structure Normalized {ι : Type*} (s : Finset ι) (p : ι → ℝ) (u : ι → Pos) : Prop where
  nonneg : ∀ i ∈ s, 0 ≤ p i
  prob : ∑ i ∈ s, p i = 1
  mass : ∑ i ∈ s, p i * (u i).val = 1

/-- Let p be a probability on s and u a positive density with unit p-mass.
If every pair i, j in s satisfies `(sqrt u_i - sqrt u_j)^2 <= C`, then `entropy <= C`.
The proof is the scalar step of the header,
`log u <= u - 1`, then the quadratic `(u - min)(max - u) >= 0`, then a perfect square. -/
theorem entropy_le_osc {ι : Type*} {s : Finset ι} {p : ι → ℝ} {u : ι → Pos}
    (h : Normalized s p u) {C : ℝ}
    (hosc : ∀ i ∈ s, ∀ j ∈ s, (√(u i).val - √(u j).val)^2 ≤ C) :
    entropy s p u ≤ C := by
  -- The index set is nonempty, since the weights sum to 1 (they cannot sum over the empty set).
  have hs : s.Nonempty := by
    by_contra h'
    have he := h.prob
    rw [not_nonempty_iff_eq_empty.mp h', sum_empty] at he
    exact zero_ne_one he
  -- Pick the points where u is smallest (value a) and largest (value b). Both exist because s is finite.
  obtain ⟨m, hm, hmin⟩ := s.exists_min_image (fun i => (u i).val) hs
  obtain ⟨M, hM, hmax⟩ := s.exists_max_image (fun i => (u i).val) hs
  let a := (u m).val
  let b := (u M).val
  calc
    -- Step 1: termwise bound u log u <= u (u - 1) <= (a+b-1) u - ab. The first is log u <= u - 1
    -- times u > 0. The second is (u - a)(b - u) >= 0, which holds because a <= u <= b.
    _ ≤ ∑ i ∈ s, (p i * (u i).val * (a+b-1) - p i * (a*b)) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (u i).property)
        (u i).property.le
      have hq := mul_nonneg (sub_nonneg.mpr (hmin i hi)) (sub_nonneg.mpr (hmax i hi))
      rw [mul_assoc, ← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (h.nonneg i hi)
      dsimp [a,b]
      linarith
    -- Step 2: sum over s. The weights sum to 1 and the weights p*u also sum to 1, so the sum is
    -- (a+b-1) * 1 - ab * 1.
    _ = (a+b-1) - a*b := by
      rw [sum_sub_distrib, ← sum_mul, ← sum_mul, h.mass, h.prob, one_mul, one_mul]
    -- Step 3: a+b-1-ab <= a+b-2 sqrt(ab) = (sqrt b - sqrt a)^2, which is (sqrt(ab) - 1)^2 >= 0.
    -- nlinarith checks this with sqrt(a)^2 = a, sqrt(b)^2 = b, (sqrt a sqrt b)^2 = ab as inputs.
    _ ≤ (√b - √a)^2 := by
      have ha : (√a)^2 = a := sq_sqrt (u m).property.le
      have hb : (√b)^2 = b := sq_sqrt (u M).property.le
      have hab : (√a * √b)^2 = a * b := by rw [mul_pow, ha, hb]
      nlinarith only [ha, hb, hab, sq_nonneg (√a * √b - 1)]
    -- Step 4: apply the oscillation hypothesis to the points of maximum and minimum.
    _ ≤ C := hosc M hM m hm

/-- Let p be a probability on s and u a positive density with unit p-mass. Assume that for
any test function f and any two vertices in s the squared difference of the two values of f
is at most `R >= 0` times the energy of f with conductances `w >= 0` (a resistance
diameter bound, by the dual form of Thomson's principle). Then `4 * entropy <= R * (entropy production)`,
where the production is the sum over edges of conductance times log-mean times squared
log difference. Unequal edge conductances are allowed. -/
theorem network {ι κ : Type*} {s : Finset ι} {p : ι → ℝ} {u : ι → Pos}
    (h : Normalized s p u) (edges : Finset κ) (src dst : κ → ι) (w : κ → ℝ)
    (hw : ∀ e ∈ edges, 0 ≤ w e) {R : ℝ} (hR : 0 ≤ R)
    (hres : ∀ f : ι → ℝ, ∀ i ∈ s, ∀ j ∈ s,
      (f i - f j)^2 ≤ R * ∑ e ∈ edges, w e * (f (dst e) - f (src e))^2) :
    4 * entropy s p u ≤ R * ∑ e ∈ edges, w e * (Research.mobility (u (src e)) (u (dst e)) *
      (log (u (dst e)).val - log (u (src e)).val)^2) := by
  -- Apply the resistance bound to f = sqrt u: every squared difference of sqrt u is at most R
  -- times its energy, so the scalar step gives entropy <= R * energy(sqrt u).
  -- Then multiply the edgewise bound 4 (sqrt b - sqrt a)^2 <= (b-a)(log b - log a) by R >= 0;
  -- linarith combines the two (4 * entropy <= 4 R energy(sqrt u) <= R * production).
  have he := entropy_le_osc h (hres fun i => √(u i).val)
  have hd := Research.network_dissipation edges w (u ∘ src) (u ∘ dst) hw
  dsimp only [Function.comp_apply] at hd
  linarith only [he, mul_le_mul_of_nonneg_left hd hR]

/-- First graph level at which a shared vertex appears: the three outer corners are present
at level 0, and the junction of a cell at depth d first exists at level d + 1. The vertices of
the level-n graph are exactly those with `birth <= n` (`mem_graphVertices`). -/
def birth : Vertex → ℕ
  | .outer _ => 0
  | .junction w _ => depth w + 1

/-- The three corners of a cell at depth d were all born by level d. -/
private theorem boundary_birth (w : Cell) :
    birth (vertices w).a ≤ depth w ∧ birth (vertices w).b ≤ depth w ∧
    birth (vertices w).c ≤ depth w := by
  induction w with
  -- Induction on the address. The root has the three outer corners (born at 0). A child's
  -- corners are one old corner plus two junctions of the parent (born at depth + 1).
  | root => simp [vertices, birth, depth]
  | first w ih | second w ih | third w ih =>
    simp only [vertices, birth, depth] at *
    omega

/-- Two corner values of one triangle satisfy `(x_i - x_j)^2 <= (2/3) * energy`: with
x, y, z the three edge differences (x + y + z = 0) one has `x^2 <= 2 y^2 + 2 z^2`, i.e.
`3 x^2 <= 2 (x^2 + y^2 + z^2)`. -/
private theorem outer_pair (x : Values) (i j : Corner) :
    (atCorner x i - atCorner x j)^2 ≤ (2/3:ℝ) * energy x := by
  -- Check each of the nine pairs of corners; each is the inequality 3 x^2 <= 2 (x^2+y^2+z^2),
  -- a sum of squares that linarith finds from the listed squares.
  have hx := energy_nonneg x
  unfold energy at *
  cases i <;> cases j <;> simp only [atCorner] <;>
    linarith only [hx, sq_nonneg (x.a+x.b-2*x.c), sq_nonneg (x.b+x.c-2*x.a),
      sq_nonneg (x.c+x.a-2*x.b)]

/-- At level 0 all three corner values lie within `sqrt(energy/6)` of the midrange
`(min + max)/2`. The half-range squared is at most one quarter of `2/3 * energy` by
`outer_pair`. -/
private theorem initial (x : Values) :
    ∃ c : ℝ, ∀ i : Corner, (atCorner x i - c)^2 ≤ (1/6:ℝ) * energy x := by
  -- The three corners as a finite set, so that a minimum and a maximum exist.
  let s : Finset Corner := {.a,.b,.c}
  have hs (i : Corner) : i ∈ s := by cases i <;> simp [s]
  have hne : s.Nonempty := ⟨.a, hs _⟩
  obtain ⟨lo, _, ha⟩ := s.exists_min_image (atCorner x) hne
  obtain ⟨hi, _, hb⟩ := s.exists_max_image (atCorner x) hne
  -- Take the midrange as the centre c. Every value lies within half the range of c, and
  -- (half range)^2 = (hi - lo)^2/4 <= (2/3 energy)/4 = energy/6 by `outer_pair`.
  refine ⟨(atCorner x lo + atCorner x hi) / 2, fun i => ?_⟩
  refine (sq_le_sq' (b := (atCorner x hi - atCorner x lo) / 2)
    (by linarith [ha i (hs i)]) (by linarith [hb i (hs i)])).trans ?_
  linarith [outer_pair x hi lo]

/-- The harmonic extension values are convex combinations of the three corner values
(weights 1/5, 2/5, 2/5), so if the corners lie within r of c then so do they. -/
private theorem harmonic_bound {x : Values} {c r : ℝ}
    (ha : |x.a-c| ≤ r) (hb : |x.b-c| ≤ r) (hc : |x.c-c| ≤ r) (i : Corner) :
    |atCorner (Gasket.harmonic x) i - c| ≤ r := by
  -- Write each absolute value as two linear inequalities; each extension value is a weighted
  -- average of the corners, so linarith closes every case.
  rw [abs_le] at *
  cases i <;> dsimp [atCorner, Gasket.harmonic] <;> constructor <;> linarith

/-- Each coordinate of the difference d between prescribed junction values and the harmonic
extension satisfies `d_i^2 <= defect / 3`, where the defect is `energy d + 2 |d|^2`. -/
private theorem defect_bound (x y : Values) (i : Corner) :
    (atCorner y i - atCorner (Gasket.harmonic x) i)^2 ≤ (1/3:ℝ) * defect x y := by
  -- Name the difference d; its coordinates are the differences at the three junctions.
  let d := diff y (Gasket.harmonic x)
  have hd : ∀ j, atCorner y j - atCorner (Gasket.harmonic x) j = atCorner d j := by
    intro j
    cases j <;> rfl
  rw [hd]
  change (atCorner d i)^2 ≤ (1/3:ℝ) * (energy d + 2 * dot d d)
  -- Expand the defect: it equals 4 (a^2+b^2+c^2) - 2 (ab+bc+ca) in the coordinates a, b, c of d.
  -- Then 3 d_i^2 <= defect is a sum of squares; linarith finds it from the squares listed.
  unfold energy dot
  cases i <;> simp only [atCorner] <;>
    linarith only [sq_nonneg (d.a-2*d.b), sq_nonneg (d.a-2*d.c), sq_nonneg (d.b-2*d.a),
      sq_nonneg (d.b-2*d.c),sq_nonneg (d.c-2*d.a), sq_nonneg (d.c-2*d.b),
      sq_nonneg (d.a-d.b), sq_nonneg (d.b-d.c), sq_nonneg (d.c-d.a),
      sq_nonneg d.a, sq_nonneg d.b, sq_nonneg d.c]

/-- Weighted Cauchy-Schwarz: if `x^2 <= A E` and `y^2 <= B D` with `A, B > 0`, then
`(x+y)^2 <= (A+B)(E+D)`. -/
private theorem weighted_sq {x y A B E D : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hx : x^2 ≤ A*E) (hy : y^2 ≤ B*D) :
    (x+y)^2 ≤ (A+B)*(E+D) := by
  -- Multiply through by A B > 0. After clearing, the claim follows from the two hypotheses scaled
  -- by B(A+B) and A(A+B), and the square (B x - A y)^2 >= 0, which is the Cauchy-Schwarz cross term.
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ B * (A+B) by positivity),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ A * (A+B) by positivity), sq_nonneg (B*x - A*y)]

/-- The radius coefficient `2/3 - (1/2) (3/5)^n`; it equals 1/6 at level 0 and increases to 2/3. -/
private def coeff (n : ℕ) := 2/3 - (1/2:ℝ) * (3/5:ℝ)^n

/-- Step of the coefficient: `coeff (n+1) = coeff n + (1/3) (3/5)^(n+1)`. -/
private theorem coeff_next (n : ℕ) :
    coeff (n+1) = coeff n + (1/3:ℝ)*(3/5:ℝ)^(n+1) := by
  unfold coeff
  rw [pow_succ]
  ring

/-- The coefficient is positive, by induction from `coeff 0 = 1/6`. -/
private theorem coeff_pos (n : ℕ) : 0 < coeff n := by
  induction n with
  | zero => norm_num [coeff]
  | succ n ih => rw [coeff_next]; positivity

/-- Graph energy at every level is nonnegative (a positive constant times a sum of
nonnegative triangle energies). -/
private theorem energy_nonneg' (u : Data) (n : ℕ) : 0 ≤ graphEnergy u n :=
  mul_nonneg (by positivity) (levelSum_nonneg (fun v => energy_nonneg (boundary u v)) n .root)

/-- At each level n there is a centre c such that every vertex born by level n has squared
distance at most `coeff n * graphEnergy u n` from c. The induction keeps the same centre. Level 0
is `initial`; going from n to n+1 an old vertex is covered because the coefficient and the
energy both increase, and a new junction is the harmonic extension of its parent cell (within the
old radius, by `harmonic_bound`) plus a correction bounded by the level-n defect
(`defect_bound`). The two pieces combine by `weighted_sq`, and the coefficients add up by
`coeff_next` and `graphEnergy_next`. -/
private theorem radius_bound (u : Data) (n : ℕ) :
    ∃ c : ℝ, ∀ v : Vertex, birth v ≤ n →
      (u v - c)^2 ≤ coeff n * graphEnergy u n := by
  induction n with
  | zero =>
    -- Base case: level 0 has only the three outer corners; `initial` provides the centre c.
    obtain ⟨c,hc⟩ := initial (boundary u .root)
    refine ⟨c, ?_⟩
    intro v hv
    rw [graphEnergy_zero, show coeff 0 = 1 / 6 by norm_num [coeff]]
    cases v with
    | outer i => cases i <;> first | exact hc .a | exact hc .b | exact hc .c
    | junction w i => simp [birth] at hv
  | succ n ih =>
    -- Inductive step: keep the same centre c.
    obtain ⟨c,hc⟩ := ih
    refine ⟨c, ?_⟩
    intro v hv
    -- Case 1: v was already present at level n. Its distance bound at level n is at most the
    -- bound at level n+1, since coeff and graph energy both grow.
    by_cases h : birth v ≤ n
    · refine (hc v h).trans (mul_le_mul ?_ (graphEnergy_mono u (Nat.le_succ n))
        (energy_nonneg' _ _) (coeff_pos _).le)
      rw [coeff_next]
      exact le_add_of_nonneg_right (by positivity)
    cases v with
    | outer i => simp [birth] at h
    | junction w i =>
      -- Case 2: v is born exactly at level n+1, so it is a junction of a cell w of depth n.
      change ¬depth w + 1 ≤ n at h
      change depth w + 1 ≤ n+1 at hv
      have hw : depth w = n := by omega
      subst n
      obtain ⟨ha,hb,hd⟩ := boundary_birth w
      -- The harmonic extension H of the parent corners lies within radius sqrt(A) of c, where
      -- A = coeff n * graphEnergy n is the level-n bound.
      let A := coeff (depth w) * graphEnergy u (depth w)
      have hA : 0 ≤ A := mul_nonneg (coeff_pos _).le (energy_nonneg' _ _)
      let H := atCorner (Gasket.harmonic (boundary u w)) i
      have hh : |H-c| ≤ √A := harmonic_bound (x := boundary u w)
        (abs_le_sqrt (hc _ ha)) (abs_le_sqrt (hc _ hb)) (abs_le_sqrt (hc _ hd)) i
      have hx : (H-c)^2 ≤ A := by
        exact (sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2).trans_eq (sq_sqrt hA)
      -- One cell's defect is one nonnegative term of the level-n sum of defects.
      have hlocal : defect (boundary u w) (mid u w) ≤ levelDefect u (depth w) := by
        simpa only [levelSum, zero_add, levelDefect] using
          subtree_le (fun v => defect_nonneg (boundary u v) (mid u v)) w 0
      -- The correction: the new value differs from H by at most (1/3) (3/5)^(n+1) times
      -- (5/3)^(n+1) * levelDefect, in squared terms, using `defect_bound` and the single-cell bound.
      have hy : (u (.junction w i) - H)^2 ≤ (1/3:ℝ)*(3/5:ℝ)^(depth w + 1) *
          ((5/3:ℝ)^(depth w+1) * levelDefect u (depth w)) := by
        rw [show u (.junction w i) = atCorner (mid u w) i by cases i <;> rfl]
        rw [← mul_assoc, mul_assoc (1/3:ℝ), ← mul_pow]
        norm_num
        exact (defect_bound _ _ _).trans (mul_le_mul_of_nonneg_left hlocal (by norm_num))
      -- Split u - c = (H - c) + (u - H) and apply weighted Cauchy-Schwarz; the coefficients and
      -- energies on the right add up to those of level n+1.
      rw [coeff_next, graphEnergy_next,
        show u (.junction w i)-c = H-c + (u (.junction w i)-H) by ring]
      exact weighted_sq (coeff_pos _) (by positivity) hx hy

/-- Uniform oscillation bound at every finite graph level: any two vertices born by level n
satisfy `(u v - u w)^2 <= (8/3) * graphEnergy u n`. Equivalently the resistance between them in the
renormalized graph is at most 8/3 for every n. We do not claim 8/3 is the exact diameter. -/
theorem gasket_osc (u : Data) (n : ℕ) {v w : Vertex} (hv : birth v ≤ n) (hw : birth w ≤ n) :
    (u v - u w)^2 ≤ (8/3:ℝ) * graphEnergy u n := by
  obtain ⟨c,hc⟩ := radius_bound u n
  -- Both values lie within the radius bound of c, and (x - y)^2 <= 2 (x-c)^2 + 2 (y-c)^2
  -- because (x + y - 2c)^2 >= 0. So (u v - u w)^2 <= 4 coeff n * energy <= (8/3) energy, as
  -- coeff n <= 2/3 and energy >= 0.
  have he := energy_nonneg' u n
  have hK : coeff n ≤ 2/3 := sub_le_self _ (by positivity)
  linarith only [hc v hv, hc w hw, sq_nonneg (u v + u w - 2*c),
    mul_le_mul_of_nonneg_right hK he]

/-- Pairing of gradients on a single triangle, weighted by unit conductances: the sum over the
three edges of the product of the differences of f and g. -/
def cross (f g : Data) (w : Cell) : ℝ :=
  let x := boundary f w
  let y := boundary g w
  (x.a-x.b)*(y.a-y.b) + (x.b-x.c)*(y.b-y.c) + (x.c-x.a)*(y.c-y.a)

/-- Renormalized bilinear energy on graph level n: `(5/3)^n` times the sum of the pairings over
all cells of depth n. It agrees with `graphEnergy` on the diagonal. -/
def form (f g : Data) (n : ℕ) := (5/3:ℝ)^n * levelSum (cross f g) n .root

/-- Relative entropy production in reversible diffusion: the energy pairing of the density u
with `log u`, i.e. the sum over edges of `(u_i - u_j)(log u_i - log u_j)` times `(5/3)^n`. -/
def dissipation (u : Vertex → Pos) (n : ℕ) :=
  form (fun i => (u i).val) (fun i => log (u i).val) n

/-- A pointwise bound `4 f <= g` on the triangle terms passes to the level sums, by induction
on the depth (each sum is the sum over the three children). -/
private theorem level_lower {f g : Cell → ℝ} (h : ∀ w, 4 * f w ≤ g w) (n : ℕ) (w : Cell) :
    4 * levelSum f n w ≤ levelSum g n w := by
  induction n generalizing w with
  | zero => exact h w
  | succ n ih =>
    -- A level-(n+1) sum is the sum over three children, each covered by the induction hypothesis.
    simp only [levelSum, mul_add]
    exact add_le_add (add_le_add (ih _) (ih _)) (ih _)

/-- The edge estimate survives refinement and renormalization: `4 * E(sqrt u) <= D(u)` at every
level n. It is `sqrt_dissipation` applied to each of the three edges of every triangle. -/
theorem gasket_dissipation (u : Vertex → Pos) (n : ℕ) :
    4 * graphEnergy (fun v => √(u v).val) n ≤ dissipation u n := by
  -- Both sides carry the factor (5/3)^n; cancel it (it is positive) and compare the level sums.
  unfold dissipation form graphEnergy rawEnergy
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- Reduce to a single triangle by `level_lower`.
  apply level_lower
  intro w
  -- On one triangle, sum the three edge inequalities 4 (sqrt b - sqrt a)^2 <= (b-a)(log b - log a).
  dsimp [cross,energy,boundary]
  linarith only [
    Research.sqrt_dissipation (u (vertices w).b) (u (vertices w).a),
    Research.sqrt_dissipation (u (vertices w).c) (u (vertices w).b),
    Research.sqrt_dissipation (u (vertices w).a) (u (vertices w).c)]

/-- Uniform entropy production bound: `(3/2) * entropy <= dissipation` for every normalized
positive density, independently of n and p. The set s is the full level-n vertex set or
a subset of it, with both the probability and density normalized over s. -/
theorem gasket_entropy {s : Finset Vertex} {p : Data} {u : Vertex → Pos}
    (h : Normalized s p u) {n : ℕ} (hs : ∀ i ∈ s, birth i ≤ n) :
    (3/2:ℝ) * entropy s p u ≤ dissipation u n := by
  -- Entropy <= (8/3) E(sqrt u) by the scalar step and `gasket_osc`, and 4 E(sqrt u) <= D(u),
  -- so entropy <= (2/3) D(u).
  have he := entropy_le_osc h fun i hi j hj =>
    gasket_osc (fun v => √(u v).val) n (hs i hi) (hs j hj)
  linarith only [he, gasket_dissipation u n]

/-- Weak form of the graph heat equation at time t. The array v gives the
derivatives of the densities, and the test function g is arbitrary: the weighted
derivative `sum p v g` equals minus the renormalized energy pairing of the density with g. -/
structure HeatAt (s : Finset Vertex) (p : Data) (u : ℝ → Vertex → Pos)
    (v : Data) (n : ℕ) (t : ℝ) : Prop where
  deriv : ∀ i ∈ s, HasDerivAt (fun r => (u r i).val) (v i) t
  weak : ∀ g : Data, (∑ i ∈ s, p i * v i * g i) = -form (fun i => (u t i).val) g n

/-- Product rule for `u log u`: the derivative is `v (log u + 1)` where v is the derivative of u,
as u is positive. -/
private theorem logarithmic_derivative (u : ℝ → Pos) {v t : ℝ}
    (h : HasDerivAt (fun r => (u r).val) v t) :
    HasDerivAt (fun r => (u r).val * log (u r).val)
      (v * (log (u t).val + 1)) t := by
  -- Product rule: d(u log u) = v log u + u * (v / u) = v (log u + 1). The last step is the identity
  -- u * (v/u) = v, closed by field_simp (the `ring` after it is never executed).
  have hp := (u t).property.ne'
  apply (h.mul (h.log hp)).congr_deriv
  dsimp only
  field_simp <;> ring

/-- Adding a constant to the test function changes no gradient, so the form is unchanged. -/
private theorem form_add_one (f g : Data) (n : ℕ) :
    form f (fun i => g i + 1) n = form f g n := by
  have he : cross f (fun i => g i + 1) = cross f g := by
    funext w
    simp [cross, boundary]
  rw [form, form, he]

/-- The weak diffusion equation gives the exact entropy balance `d/dt entropy = - dissipation`:
test with `log u + 1`; the constant 1 is invisible to the form (`form_add_one`) and the rest is the
product rule for `u log u`. -/
theorem HeatAt.entropy_deriv {s : Finset Vertex} {p : Data} {u : ℝ → Vertex → Pos}
    {v : Data} {n : ℕ} {t : ℝ} (ht : HeatAt s p u v n t) :
    HasDerivAt (fun r => entropy s p (u r)) (-dissipation (u t) n) t := by
  -- Test function g + 1 with g = log u; the weak equation turns sum p v (g+1) into - dissipation.
  let g : Data := fun i => log (u t i).val
  have he := ht.weak (fun i => g i + 1)
  rw [form_add_one] at he
  unfold entropy
  rw [show -dissipation (u t) n = ∑ i ∈ s, p i * v i * (g i + 1) from he.symm]
  apply HasDerivAt.fun_sum
  intro i hi
  rw [mul_assoc]
  exact (logarithmic_derivative (fun r => u r i) (ht.deriv i hi)).const_mul (p i)

/-- Every positive normalized weak solution satisfies the same exponential
entropy-decay estimate on every finite level, in renormalized time. Normalization is assumed at
every time of the interval. All vertices of s must have birth level at most n. -/
theorem heat_decay {s : Finset Vertex} {p : Data} {u : ℝ → Vertex → Pos}
    {n : ℕ} (hs : ∀ i ∈ s, birth i ≤ n) {a b : ℝ} (hab : a ≤ b)
    (hm : ∀ t ∈ Set.Icc a b, Normalized s p (u t))
    (heat : ∀ t ∈ Set.Icc a b, ∃ v, HeatAt s p u v n t) :
    entropy s p (u b) ≤ exp (-(3/2) * (b-a)) * entropy s p (u a) := by
  -- Idea: F(t) = e^{3t/2} Ent(t) is non-increasing, so Ent(b) <= e^{-3(b-a)/2} Ent(a).
  -- Its derivative is e^{3t/2} ((3/2) Ent - D) <= 0 by `gasket_entropy`.
  let H := fun t => entropy s p (u t)
  let F := fun t => exp ((3/2) * t) * H t
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt F (exp ((3/2) * t) * ((3/2) * H t - dissipation (u t) n)) t := by
    -- Product rule for the exponential times the entropy, using `HeatAt.entropy_deriv`.
    obtain ⟨v,hv⟩ := heat t ht
    apply ((((hasDerivAt_id' t).const_mul (3/2)).exp).mul hv.entropy_deriv).congr_deriv
    dsimp [H]
    ring
  -- A differentiable function with non-positive derivative on an interval is non-increasing
  -- (mean value theorem); the sign comes from `gasket_entropy` at each interior time.
  have hmono : AntitoneOn F (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (sub_nonpos.mpr (gasket_entropy (hm t (interior_subset ht)) hs))
  -- Compare F(b) <= F(a), then divide by e^{3b/2} > 0.
  have he := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  apply le_of_mul_le_mul_left _ (exp_pos ((3/2) * b))
  rw [← mul_assoc, ← exp_add, show (3/2)*b + -(3/2)*(b-a) = (3/2)*a by ring]
  exact he

/-- A level sum of zeros is zero. -/
private theorem level_zero (n : ℕ) (w : Cell) : levelSum (fun _ => 0) n w = 0 := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp [levelSum, ih]

/-- The constant test function in the weak equation forces mass conservation: the derivative of
`sum p u` is 0, since a constant has no gradient, so the form with it vanishes. -/
theorem HeatAt.mass_deriv {s : Finset Vertex} {p : Data} {u : ℝ → Vertex → Pos}
    {v : Data} {n : ℕ} {t : ℝ} (ht : HeatAt s p u v n t) :
    HasDerivAt (fun r => ∑ i ∈ s, p i * (u r i).val) 0 t := by
  -- With g = 1 every triangle pairing is 0, so the right side of the weak equation is 0.
  have he := ht.weak (fun _ => 1)
  have hc : cross (fun i => (u t i).val) (fun _ => 1) = fun _ => 0 := by
    funext w
    simp [cross, boundary]
  simp only [mul_one, form, hc, level_zero, mul_zero, neg_zero] at he
  apply HasDerivAt.congr_deriv _ he
  exact HasDerivAt.fun_sum fun i hi => (ht.deriv i hi).const_mul (p i)

/-- Normalization at the initial time propagates through the interval: the total mass `sum p u`
has derivative 0 on [a, t], so by the mean value theorem it is constant. The weights p do not
depend on time, so nonnegativity and total weight 1 carry over. -/
theorem mass_conservation {s : Finset Vertex} {p : Data} {u : ℝ → Vertex → Pos}
    {n : ℕ} {a b : ℝ} (ha : Normalized s p (u a))
    (heat : ∀ t ∈ Set.Icc a b, ∃ v, HeatAt s p u v n t) :
    ∀ t ∈ Set.Icc a b, Normalized s p (u t) := by
  intro t ht
  -- Case t = a is the hypothesis. For t > a use the mean value theorem on [a, t]: derivative 0
  -- means the slope is 0, hence the mass at t equals the mass at a.
  rcases ht.1.eq_or_lt with he|hlt
  · rwa [← he]
  let M := fun r => ∑ i ∈ s, p i * (u r i).val
  have hd (r : ℝ) (hr : r ∈ Set.Icc a t) : HasDerivAt M 0 r := by
    obtain ⟨_, hv⟩ := heat r ⟨hr.1,hr.2.trans ht.2⟩
    exact hv.mass_deriv
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope M (fun _ => 0) hlt
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => hd r (Set.Ioo_subset_Icc_self hr))
  have heq := sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))
  exact ⟨ha.nonneg, ha.prob, heq.trans ha.mass⟩

/-- Cells with a prescribed address length: the `3^n` cells of depth n, built from the root by
taking children. -/
def cells : ℕ → Finset Cell
  | 0 => {.root}
  | n+1 => (cells n).image Cell.first ∪ (cells n).image Cell.second ∪ (cells n).image Cell.third

/-- Membership in `cells n` is the same as having depth n. -/
theorem mem_cells {w : Cell} {n : ℕ} : w ∈ cells n ↔ depth w = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [cells, depth]
  | succ n ih => cases w <;> simp [cells, depth, ih]

/-- The complete finite vertex set at resolution n: the three outer corners together with the
three junctions of every cell of depth less than n. -/
def graphVertices : ℕ → Finset Vertex
  | 0 => {.outer .a,.outer .b,.outer .c}
  | n+1 => graphVertices n ∪
    (cells n).biUnion fun w => {.junction w .a,.junction w .b,.junction w .c}

/-- A vertex is in the level-n vertex set exactly when it was born by level n. -/
theorem mem_graphVertices {v : Vertex} {n : ℕ} :
    v ∈ graphVertices n ↔ birth v ≤ n := by
  induction n generalizing v with
  | zero =>
    cases v with
    | outer i => cases i <;> simp [graphVertices,birth]
    | junction w i => simp [graphVertices,birth]
  | succ n ih =>
    cases v with
    | outer i => simp [graphVertices,ih,birth]
    | junction w i =>
      cases i <;> simp [graphVertices,ih,mem_cells,birth] <;> omega

/-- Full graph version. Only initial normalization is required: the entropy of any positive
weak solution on the whole level-n vertex set decays with rate 3/2 in renormalized time, and
mass conservation supplies normalization at later times. -/
theorem gasket_heat_decay {p : Data} {u : ℝ → Vertex → Pos}
    {n : ℕ} {a b : ℝ} (hab : a ≤ b) (ha : Normalized (graphVertices n) p (u a))
    (heat : ∀ t ∈ Set.Icc a b, ∃ v, HeatAt (graphVertices n) p u v n t) :
    entropy (graphVertices n) p (u b) ≤
      exp (-(3/2) * (b-a)) * entropy (graphVertices n) p (u a) :=
  heat_decay (fun _ hi => mem_graphVertices.mp hi) hab (mass_conservation ha heat) heat

/-- Half of `sum p |u - 1|`. For a reference probability p and a positive density u with
unit p-mass this is the total variation distance between p and the law with weights p * u. -/
def variation {ι : Type*} (s : Finset ι) (p : ι → ℝ) (u : ι → Pos) :=
  (∑ i ∈ s, p i * |(u i).val - 1|) / 2

/-- Pointwise Hellinger-type bound `(sqrt x - 1)^2 <= x log x - x + 1` for x > 0. From
`log(1/sqrt x) <= 1/sqrt x - 1` (that is `log t <= t - 1`), multiplied by x. -/
private theorem hellinger_point (x : ℝ) (hx : 0 < x) :
    (√x - 1)^2 ≤ x * log x - x + 1 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (sqrt_pos.mpr hx))
  rw [Real.log_inv, Real.log_sqrt hx.le] at h
  have he : x * (√x)⁻¹ = √x := by
    rw [← div_eq_mul_inv, div_eq_iff (sqrt_pos.mpr hx).ne', Real.mul_self_sqrt hx.le]
  linarith only [Real.sq_sqrt hx.le, mul_le_mul_of_nonneg_left h hx.le, he]

/-- A convenient (nonsharp) bound converting entropy to total variation: `TV^2 <= entropy`.
Pinsker's inequality gives the stronger `TV^2 <= entropy / 2`; this one has an elementary proof by
Cauchy-Schwarz and `hellinger_point`. -/
theorem variation_sq_le {ι : Type*} {s : Finset ι} {p : ι → ℝ} {u : ι → Pos}
    (h : Normalized s p u) : (variation s p u)^2 ≤ entropy s p u := by
  -- Write sum p |u - 1| as sum f g with f = sqrt p |sqrt u - 1| and g = sqrt p (sqrt u + 1), since
  -- (sqrt u - 1)(sqrt u + 1) = u - 1. Then Cauchy-Schwarz gives (sum f g)^2 <= (sum f^2)(sum g^2).
  let f := fun i => √(p i) * |√(u i).val - 1|
  let g := fun i => √(p i) * (√(u i).val + 1)
  have hfg : ∑ i ∈ s, f i * g i = ∑ i ∈ s, p i * |(u i).val-1| := by
    refine sum_congr rfl fun i hi => ?_
    have he : |√(u i).val - 1| * (√(u i).val + 1) = |(u i).val - 1| := by
      calc
        _ = |√(u i).val - 1| * |√(u i).val + 1| := by rw [abs_of_pos (by positivity : 0 < √(u i).val + 1)]
        _ = _ := by
          rw [← abs_mul, mul_comm, ← sq_sub_sq, sq_sqrt (u i).property.le, one_pow]
    dsimp [f,g]
    rw [mul_mul_mul_comm, mul_self_sqrt (h.nonneg i hi), he]
  -- sum f^2 <= entropy: termwise `hellinger_point` times p >= 0, then sum p (u log u - u + 1) is
  -- entropy - 1 + 1, using that p*u and p both sum to 1.
  have hf : ∑ i ∈ s, f i ^ 2 ≤ entropy s p u := by
    calc
      _ ≤ ∑ i ∈ s, (p i * ((u i).val * log (u i).val) - p i * (u i).val + p i) := by
        refine sum_le_sum fun i hi => ?_
        dsimp only [f]
        rw [mul_pow,sq_sqrt (h.nonneg i hi), sq_abs]
        linarith only [mul_le_mul_of_nonneg_left (hellinger_point _ (u i).property) (h.nonneg i hi)]
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib,h.mass,h.prob,sub_add_cancel]; rfl
  -- sum g^2 <= 4: (sqrt u + 1)^2 <= 2u + 2 since (sqrt u - 1)^2 >= 0, and sum p (2u + 2) = 4.
  have hg : ∑ i ∈ s, g i ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ i ∈ s, (2 * (p i * (u i).val) + 2 * p i) := by
        refine sum_le_sum fun i hi => ?_
        dsimp only [g]
        rw [mul_pow,sq_sqrt (h.nonneg i hi)]
        have hl : (√(u i).val + 1)^2 ≤ 2 * (u i).val + 2 := by
          linarith [sq_sqrt (u i).property.le, sq_nonneg (√(u i).val - 1)]
        linarith only [mul_le_mul_of_nonneg_left hl (h.nonneg i hi)]
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, h.mass,h.prob]; norm_num
  -- Cauchy-Schwarz gives (sum p |u-1|)^2 <= (sum f^2)(sum g^2) <= 4 * entropy.
  -- Divide by four since variation is half the original sum.
  have hc := sum_mul_sq_le_sq_mul_sq s f g
  rw [hfg] at hc
  have h₀ : 0 ≤ ∑ i ∈ s, f i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  unfold variation
  linarith only [hc, mul_le_mul_of_nonneg_left hg h₀, hf]

/-- The same certificate bounds the discrepancy of the evolving probability
from equilibrium in squared total variation: `TV(u_b)^2 <= exp(-(3/2)(b-a)) * entropy(u_a)`.
Mass conservation gives normalization at time b, `variation_sq_le` turns entropy into TV, and
`gasket_heat_decay` gives the decay. -/
theorem gasket_mixing {p : Data} {u : ℝ → Vertex → Pos}
    {n : ℕ} {a b : ℝ} (hab : a ≤ b) (ha : Normalized (graphVertices n) p (u a))
    (heat : ∀ t ∈ Set.Icc a b, ∃ v, HeatAt (graphVertices n) p u v n t) :
    (variation (graphVertices n) p (u b))^2 ≤
      exp (-(3/2) * (b-a)) * entropy (graphVertices n) p (u a) :=
  (variation_sq_le (mass_conservation ha heat b (Set.right_mem_Icc.mpr hab))).trans
    (gasket_heat_decay hab ha heat)

/-- The physical-time weak equation with conductance 1/(6·3ⁿ) on every edge.
For the degree-proportional reference law this corresponds to the unit-rate walk.
A vertex's incident conductance is its degree divided by 6 * 3^n, equal to its probability
weight in that law. This interpretation is outside the formal statement. -/
structure PhysicalAt (p : Data) (u : ℝ → Vertex → Pos)
    (v : Data) (n : ℕ) (t : ℝ) : Prop where
  deriv : ∀ i ∈ graphVertices n, HasDerivAt (fun r => (u r i).val) (v i) t
  weak : ∀ g : Data, (∑ i ∈ graphVertices n, p i * v i * g i) =
    -((2*3*3^n : ℝ)⁻¹ * levelSum (cross (fun i => (u t i).val) g) n .root)

/-- Rescale a physical-time solution to the renormalized clock: speeding time up by `6*5^n`
multiplies the derivatives by `6*5^n` (chain rule) and the conductance `1/(6*3^n)` by the same
factor, giving `(5/3)^n`. -/
theorem PhysicalAt.rescale {p : Data} {u : ℝ → Vertex → Pos}
    {v : Data} {n : ℕ} {t : ℝ} (h : PhysicalAt p u v n ((6*5^n)*t)) :
    HeatAt (graphVertices n) p (fun r => u ((6*5^n)*r)) (fun i => v i * (6*5^n)) n t := by
  constructor
  · intro i hi
    simpa only [Function.comp_def, mul_one] using
      (h.deriv i hi).comp t ((hasDerivAt_id' t).const_mul (6*5^n))
  intro g
  -- The factor 6*5^n pulls out of the sum, since it is the same for every vertex.
  have hs : ∑ i ∈ graphVertices n, p i * (v i * (6*5^n)) * g i =
      (6*5^n) * ∑ i ∈ graphVertices n, p i * v i * g i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  -- Substitute the physical equation; what remains is the arithmetic identity
  -- 6*5^n / (6*3^n) = (5/3)^n, which field_simp and ring check.
  rw [hs, h.weak, form, div_pow]
  field_simp <;> ring

/-- Physical-time entropy and squared total variation decay with rate
1/(4*5^n). The statement only assumes normalization at the initial time. It is
`gasket_heat_decay` and `gasket_mixing` after the time change t -> (6*5^n) t, under which the
rate 3/2 becomes 3/(2*6*5^n) = 1/(4*5^n). -/
theorem physical_mixing {p : Data} {u : ℝ → Vertex → Pos}
    {n : ℕ} {a b : ℝ} (hab : a ≤ b) (ha : Normalized (graphVertices n) p (u a))
    (heat : ∀ t ∈ Set.Icc a b, ∃ v, PhysicalAt p u v n t) :
    let bound := exp (-(b-a)/(4*5^n)) * entropy (graphVertices n) p (u a)
    entropy (graphVertices n) p (u b) ≤ bound ∧
    (variation (graphVertices n) p (u b))^2 ≤ bound := by
  -- Let k = 6*5^n and U(r) = u(k r), the rescaled solution in renormalized time.
  let k : ℝ := 6*5^n
  have hk : 0 < k := by unfold k; positivity
  let U := fun r => u (k*r)
  have hid (x : ℝ) : U (x/k) = u x := by unfold U; rw [mul_div_cancel₀ _ hk.ne']
  -- The rescaled solution solves the renormalized weak equation on [a/k, b/k] by `rescale`.
  have h' : ∀ t ∈ Set.Icc (a/k) (b/k), ∃ v, HeatAt (graphVertices n) p U v n t := by
    intro t ht
    obtain ⟨v,hv⟩ := heat (k*t) ⟨(div_le_iff₀' hk).mp ht.1, (le_div_iff₀' hk).mp ht.2⟩
    exact ⟨_, hv.rescale⟩
  have hab' := div_le_div_of_nonneg_right hab hk.le
  have ha' : Normalized (graphVertices n) p (U (a/k)) := by rw [hid]; exact ha
  -- Apply the two renormalized-time theorems on [a/k, b/k].
  have he := gasket_heat_decay hab' ha' h'
  have ht := gasket_mixing hab' ha' h'
  -- The rate converts: -(3/2) (b-a)/k = -(b-a)/(4*5^n) since k = 6*5^n.
  have hrate : -(3/2:ℝ) * (b/k-a/k) = -(b-a)/(4*5^n) := by
    unfold k
    field_simp <;> ring
  rw [hrate,hid,hid] at he ht
  exact ⟨he,ht⟩

end GK.EntropyMixing
