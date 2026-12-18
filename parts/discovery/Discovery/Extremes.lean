import Discovery.SharpRate

/-! Sharpness of the scalar coefficient, and the disconnected case.

What is proved, in plain words. Write phi(x) = x log x.
* `scalar_constant`: for c >= 0, the two-point inequality (phi x + phi y)/2 <= c (sqrt x - sqrt y)^2
  holds for all positive x, y with x + y = 2 iff c >= 1/2. That is, 1/2 is the best constant in
  the sharp entropy bound for a fair coin. The "if" direction uses `entropy_le_half_osc`. The
  "only if" direction transports the inequality to a network with a single edge between two
  vertices and uses the equivalence `pair_equiv` between an entropy bound and an energy bound,
  testing with the 0/1 potential.
* `disconnected_zero`, `disconnected_minimum`: take a finite network with nonnegative conductances
  whose positive-conductance edges do not connect all vertices. Then, for any radius rho > 0,
  there is a full-support law and a positive density within rho of 1 with strictly positive
  entropy and exactly zero dissipation, so the infimum of dissipation divided by entropy over
  such experiments is 0 and is attained.

Idea of the argument. Disconnected case: two vertices i, j with no path of positive-conductance
edges give a 0/1 potential f (1 on everything reachable from i) with zero energy (`cut`). A
full-support law gives positive mass to both values of f, so the variance of f is positive; the
law from `spread` gives the explicit lower bound 1/8. Choose a positive t small enough that the
density u = 1 + t (f - mean) stays within delta of 1, where delta = min(rho, 1/2); then u is
positive and has mean 1 (`finite_probe`). The probe bounds give positive entropy (of order t^2
variance) and dissipation at most of order t^2 energy = 0. Dissipation is nonnegative, so it is
exactly 0.

Comparison with the literature. The two-point statement is the optimal log-Sobolev constant for
a fair coin. [BobkovTetali2006] give the sharp Bernoulli log-Sobolev coefficient in Example 3.8
(Section 3), crediting Diaconis and Saloff-Coste, and two-sided bounds for a general two-point
kernel with transition probabilities a and b in Example 3.9. Their main setting is an ergodic
reversible chain on a finite set
(Section 1), and Section 6 sets aside the block-diagonal (reducible) case, where the spectral
gap is 0; the disconnected networks of `disconnected_zero` are of that kind.
[ChafaiMalrieu2010] (Lemma 4.1,
Section 4) states the optimal log-Sobolev inequality for Bernoulli measures; its coefficient
tends to 1/2 at equal weights p = q = 1/2, the fair coin: the coefficient pq (log q - log p)/(q - p)
in front of (f(0) - f(1))^2 has the continuous extension (1/4) * 2 = 1/2 there. We did not find
the disconnected statement written out (an infimum of exactly 0 attained at full support and
arbitrarily small amplitude) in the sources consulted. No published proof of the sharp two-point
constant was read ([ChafaiMalrieu2010] give none, and [BobkovTetali2006] credit Diaconis and
Saloff-Coste for the Bernoulli result), so no route comparison is made.

References
[BobkovTetali2006] S. G. Bobkov, P. Tetali, "Modified Logarithmic Sobolev Inequalities in Discrete
  Settings", J. Theoret. Probab. 19 (2006) 289-336, doi:10.1007/s10959-006-0016-3.
[ChafaiMalrieu2010] D. Chafai, F. Malrieu, "On fine properties of mixtures with respect to
  concentration of measure and Sobolev type inequalities", Ann. Inst. Henri Poincare
  Probab. Stat. 46 (2010) 72-96, arXiv:0805.0987. -/
noncomputable section
namespace Discovery.Entropy
open Finset Real GK GK.EntropyMixing

/-- Already a fixed fair coin forces the optimal scalar constant. Statement: for c >= 0, the
inequality (phi x + phi y)/2 <= c (sqrt x - sqrt y)^2 holds for all positive reals x, y with
x + y = 2 iff 1/2 <= c. -/
theorem scalar_constant (c : ℝ) (hc : 0 ≤ c) :
    (∀ x y : Pos, x.val+y.val=2 →
      (phi x.val+phi y.val)/2 ≤ c*(√x.val-√y.val)^2) ↔ 1/2 ≤ c := by
  constructor
  · intro H
    -- One edge of conductance 1 between the vertices true and false of Bool.
    let a : Unit → Bool := fun _ => true
    let b : Unit → Bool := fun _ => false
    let w : Unit → ℝ := fun _ => 1
    have ne : true ≠ false := by decide
    -- Claim: for every potential h, (h true - h false)^2 <= 2c * energy h, where energy h is
    -- (h true - h false)^2. By `pair_equiv` it is enough to show that eight times the entropy
    -- is at most 2c times the dissipation for each fair-coin density of mean 1; use the assumed
    -- scalar inequality for its two values.
    have ctrl : PairControl a b w true false (2*c) := by
      apply (pair_equiv (fun _ => zero_le_one) (by positivity) ne).mp
      intro u hu
      -- The hypothesis at the pair of values (u true, u false), whose sum is 2.
      have g := H _ _ hu
      -- The entropy-dissipation bound for one edge: 4 (sqrt a - sqrt b)^2 <= (a - b)(log a - log b).
      have v := mul_le_mul_of_nonneg_left (GK.Research.sqrt_dissipation (u false) (u true)) hc
      -- Let H be the average of phi (u true) and phi (u false), A the squared difference of their
      -- square roots and D the one-edge dissipation. The scalar hypothesis gives 8 H <= 8 c A and
      -- the edge inequality gives 4 A <= D, so 8 c A <= 2 c D since c >= 0.
      simp only [pairEntropy,prod,a,b,w,Fintype.sum_unique,one_mul]
      linarith only [g,v]
    -- Test with the potential 1 at true and 0 at false: energy 1 gives 1 <= 2c.
    have t := ctrl (fun i => if i then 1 else 0)
    norm_num [energy,a,b,w] at t
    linarith
  · intro h x y m
    -- A fair coin with values x and y of mean 1: the law (1/2, 1/2) on the two points.
    let u : Bool → Pos := fun i => if i then x else y
    have norm : Normalized ({true,false} : Finset Bool) (fun _ => 1/2) u := by
      refine ⟨fun _ _ => by norm_num,by norm_num,?_⟩
      simp [u]
      linarith
    -- Apply `entropy_le_half_osc` with A = (sqrt x - sqrt y)^2: each off-diagonal pair has
    -- squared difference A, and each diagonal pair has squared difference 0 <= A.
    have l := entropy_le_half_osc norm (A := (√x.val-√y.val)^2) (by
      intro i _ j _
      cases i <;> cases j <;> simp only [u,if_true,Bool.false_eq_true,if_false] <;>
        linarith only [sq_nonneg (√x.val-√y.val)])
    simp [u,entropy] at l
    unfold phi
    -- entropy <= (1/2)(sqrt x - sqrt y)^2 <= c (sqrt x - sqrt y)^2 since 1/2 <= c.
    linarith only [l,mul_le_mul_of_nonneg_right h (sq_nonneg (√x.val-√y.val))]

variable {V E : Type*} [Fintype V] [Fintype E] {a b : E → V} {w : E → ℝ}

/-- If the positive-conductance graph is disconnected, even full support and
small amplitude permit positive entropy with exactly zero dissipation. Statement: for nonnegative
conductances w that do not connect all vertices, and any radius rho > 0, there are a law p with
every p k > 0 and a positive density u, normalized (p-weighted mean 1) and within rho of 1, with
strictly positive entropy and zero dissipation `prod a b w u`. -/
theorem disconnected_zero (hw : ∀ e, 0 ≤ w e) (hn : ¬Connected a b w)
    {ρ : ℝ} (hr : 0 < ρ) :
    ∃ (p : V → ℝ) (u : V → Pos), Normalized univ p u ∧ (∀ k, 0 < p k) ∧
      Near ρ u ∧ 0 < entropy univ p u ∧ prod a b w u = 0 := by
  unfold Connected at hn
  push_neg at hn
  -- Two vertices i, j with no positive-conductance path between them.
  obtain ⟨i,j,no⟩ := hn
  -- A 0/1 potential f, equal to 1 at i and 0 at j, with zero energy.
  obtain ⟨f,fi,fj,ef⟩ := cut hw no
  -- A full-support law whose variance of f is at least (1 - 1/2)/4 (f i - f j)^2 > 0.
  obtain ⟨p,hp,hs,v⟩ := spread i j (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  have pos : 0 < variance univ p f := by
    have g := v f
    rw [fi,fj] at g
    linarith
  -- The allowed deviation delta = min rho (1/2), strictly between 0 and 1; the probe lemma
  -- chooses the coefficient t.
  let δ := min ρ (1/2)
  have d : 0 < δ := lt_min hr (by norm_num)
  have lt : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  -- The probe u = 1 + t (f - mean): normalized, within delta of 1, with entropy bound `H` and
  -- dissipation bound `D`.
  obtain ⟨t,u,tp,norm,_,small,H,D⟩ :=
    finite_probe a b hw (fun k _ => (hp k).le) hs f d lt
  -- Positive entropy: t^2 variance > 0 and t^2 variance <= 2 (1 + delta) entropy.
  have ep := pos_of_mul_pos_right
    ((mul_pos (pow_pos tp _) pos).trans_le H) (show 0 ≤ 2*(1+δ) by positivity)
  have zp := prod_nonneg a b hw u
  -- Zero dissipation: (1 - delta) prod <= t^2 energy f = 0, and prod >= 0.
  rw [ef,mul_zero] at D
  have eq : prod a b w u = 0 := by
    exact le_antisymm (nonpos_of_mul_nonpos_right D (sub_pos.mpr lt)) zp
  exact ⟨p,u,norm,hp,fun k => (small k).trans (min_le_left _ _),ep,eq⟩

/-- For nonnegative conductances with a disconnected positive-conductance graph, and any rho > 0,
the least value of dissipation divided by entropy is 0 among normalized positive densities within
rho of 1 with full-support law and strictly positive entropy, and it is attained. The experiment
of `disconnected_zero` gives the value 0; every quotient is nonnegative since dissipation is
nonnegative and entropy positive. -/
theorem disconnected_minimum (hw : ∀ e, 0 ≤ w e) (hn : ¬Connected a b w)
    {ρ : ℝ} (hr : 0 < ρ) :
    IsLeast (rates a b w (fun p u => (∀ k, 0 < p k) ∧ Near ρ u)) 0 := by
  obtain ⟨p,u,m,hp,h,ent,d⟩ := disconnected_zero hw hn hr
  constructor
  · exact ⟨(p,u),⟨m,hp,h⟩,ent,by simp only [d,zero_div]⟩
  · rintro _ ⟨x,_,pos,rfl⟩
    exact div_nonneg (prod_nonneg a b hw x.2) pos.le
end Discovery.Entropy
