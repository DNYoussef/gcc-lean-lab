import Discovery.SharpRate

/-! Corollaries of the sharp entropy rate: the standard log-Sobolev form with
constant R/2 (sharp over laws), robustness of the rate under conductance
perturbation, and the single-edge Bobkov-Tetali lower bound, sharp at the
half-half law. This file is ASCII only.

What is proved, in plain words. The setting is a finite network with at least two
vertices, conductances w e >= 0 and a path of positive conductances between any two
vertices. E(f) = sum_e w e (f (a e) - f (b e))^2 is the energy, R = `diameter` is the
resistance diameter (the least C with (f i - f j)^2 <= C E(f) for all potentials f and
vertices i, j), Ent_p(g) = `gap` is the entropy of g under a law p, and H, D are the
entropy and the dissipation of an experiment as in `Discovery.SharpRate`.
* `square_control`: for any law p, any real f and any A with (f i - f j)^2 <= A for all
  i, j, we have 2 Ent_p(f^2) <= A. This is the two-point log-Sobolev inequality in
  oscillation form, extended to any number of points.
* `log_sobolev_of`, `log_sobolev`: Ent_p(f^2) <= (R/2) E(f) for every law p and every real
  f (any C that controls all pairs may replace R).
* `log_sobolev_iff`: for C >= 0, Ent_p(f^2) <= (C/2) E(f) holds for all full-support laws
  p and all f exactly when R <= C. So R/2 is the best constant that serves every law.
* `robust_pointwise`, `robust_rate`: assume the nominal conductances w0 are nonnegative and
  form a connected network, and w e >= t w0 e for every edge, with t > 0. Then t 8 H <= R0 D
  for every experiment, t R <= R0, and the uniform rate (the infimum of D/H over experiments
  with H > 0) is at least t 8/R0.
* `edge_scalar`, `single_edge`, `single_edge_half`: for one edge of conductance c >= 0 and a
  law with p, q > 0, D >= c (1/sqrt p + 1/sqrt q)^2 H for every positive density of mean 1.
  If c > 0 and p = q = 1/2, the infimum of D/H over densities with H > 0 is 8 c.

Idea of the argument. (1) The classical two-point inequality has the entropy of f^2
bounded by half the squared oscillation of f. The scalar lemma `gap_control` proves the
analogue for a positive function and any law; applying it to f^2 + e and letting e tend to
0 removes the positivity. (2) Pair control (every (f i - f j)^2 is at most C E(f)) bounds
the squared oscillation of f by C E(f), giving the log-Sobolev inequality. (3) For the converse,
a log-Sobolev inequality applied to f = sqrt u, together with 4 E(sqrt u) <= D
(`sqrt_bound`), gives the entropy bound 8 H <= C D for all experiments, and the existing
characterization `positive_iff` converts that to pair control. (4) Robustness is an edge by
edge comparison: both E and D are sums over edges of w e times a nonnegative quantity.
(5) For a single edge, the inequality reduces to a one-variable function (`bt` below), that
is convex and has its minimum 0 at t = 1.

Comparison with the literature. The sharp two-point log-Sobolev inequality for a
Bernoulli law is Lemma 4.1 of [ChafaiMalrieu2010], who credit Diaconis and Saloff-Coste and,
independently, Higuchi and Yoshida; [BobkovTetali2006] (Example 3.8, formula (3.11))
attributes the non-symmetric case to Diaconis and Saloff-Coste, and in the discrete cube
example just before it the symmetric constant to Gross. See Diaconis and Saloff-Coste
(1996), Theorem A.2, p. 743, https://pi.math.cornell.edu/~lsc/papers/log-aoap.pdf#page=49.
The other historical credits are secondhand. For distinct masses p and q with p + q = 1
the sharp coefficient is
p q (log q - log p)/(q - p); at p = q = 1/2 its continuous value is 1/2, and it is at most
1/2 everywhere. Indeed, for p != q the logarithmic mean L = (q - p)/(log q - log p) is the
integral from 0 to 1 of p^t q^(1 - t), and the integrands at t and 1 - t have geometric mean
sqrt(p q), so L >= sqrt(p q); thus p q/L <= sqrt(p q) <= 1/2. So the sharp inequality implies
the oscillation bound 2 Ent <= osc^2 for two points. Our `square_control` is the
multi-point version, which we proved from `gap_control` rather than from the two-point
case. Compare Binette (2019), Corollary 2, eq. (7), https://arxiv.org/pdf/1805.05135.
For a density of mean one, take the vertex law as reference, weight it by that
density and use the convex function x log x. This gives the endpoint entropy
bound. The convex endpoint step is also called the Edmundson-Madansky inequality.
See Egozcue et al., proof of Theorem 1.2, https://caminos.udc.es/gmni/pdf/2012/The%20smallest%20upper%20bound.pdf#page=6.
The oscillation estimate still requires the scalar inequality.
Lenz, Schmidt and Stollmann, https://arxiv.org/pdf/1801.09279v2#page=12,
Proposition 3.4 and Theorem 3.6, identify the oscillation constant with the
resistance diameter R and give the infimum Neumann gap 4/R over full-support
laws. That is the variance comparison. Here `log_sobolev_iff` identifies R/2
as the optimal constant uniform over laws for the stated entropy inequality.
The converse direction uses the same substitution f = sqrt u and the same estimate 4 E(sqrt u) <= E(u, log u)
as the step of Proposition 3.6 in [BobkovTetali2006] that derives the modified inequality
from the standard one; here `positive_iff` then converts the bound into pair control. So
`log_sobolev` (standard inequality) and `sharp_infimum`
(modified inequality) are consistent with the ordering rho <= rho_0 of Proposition 3.6 there.
Robustness is the comparison method of Dirichlet forms (see Lemma 12
of [GrettaHePelecanos2024], and their remark that it extends to log-Sobolev constants for
chains on one state space with one stationary law) in the simplest case: the edgewise
inequality w e >= t w0 e gives E_w(h) >= t E_w0(h) for every potential h. The diameter
comparison in `robust_rate` is a consequence of scaled Rayleigh monotonicity; [DoyleSnell2000]
(Section 1.4.1) prove the pairwise law with unit flows, whereas here R0/t is shown to control
every pair by comparing the energies of potentials. The resulting lower bound t 8/R0 on the uniform rate we
did not find stated. A uniform-in-law bound of the same order with a weaker constant can be
derived from the capacitary criteria of [SchlichtingSlowik2017] (Corollaries 2.9 and 2.11 of
its arXiv version, which are criteria for the standard log-Sobolev inequality); the library
records that derivation in parts/discovery/REFERENCES.md, item 3, and it is ours, not the
paper's. For one edge,
`single_edge` is Example 3.9
of [BobkovTetali2006] (the bound rho_0 >= (a+b)/2 + sqrt(ab) for a two-point kernel with
jump probabilities a and b, with equality when a = b); the paper omits the derivation as an
exercise, so we compared our convexity proof with no published proof. For jump probabilities
a, b > 0 the stationary law is p = b/(a+b), q = a/(a+b); set c = p a = q b. Then
c (1/sqrt p + 1/sqrt q)^2 = a + b + 2 sqrt(ab). In the paper's normalization
rho_0 H <= D/2, so for H > 0 the lower bound on D/H is twice the stated lower bound on rho_0.

References
[BobkovTetali2006] S. G. Bobkov and P. Tetali, "Modified Logarithmic Sobolev Inequalities
  in Discrete Settings", J. Theoret. Probab. 19 (2006) 289-336,
  doi:10.1007/s10959-006-0016-3 (pages as in the publisher's Crossref record). Read in
  full as an author-hosted preprint: Propositions 3.5 and 3.6 with proofs, Examples 3.8 and 3.9;
  the numbers cited here are those of the preprint.
[ChafaiMalrieu2010] D. Chafai and F. Malrieu, "On fine properties of mixtures with respect
  to concentration of measure and Sobolev type inequalities", Ann. Inst. Henri Poincare
  Probab. Stat. 46 (2010), arXiv:0805.0987. Section 4, Lemma 4.1 (stated, no proof given).
[DoyleSnell2000] P. G. Doyle and J. L. Snell, "Random Walks and Electric Networks",
  arXiv:math/0001057 (2000). Thomson's principle (Section 1.3) obtains effective resistance as
  the minimal energy of a unit flow; the Dirichlet principle (Exercise 1.3.11) minimizes the
  energy of a potential with a unit voltage drop, which gives the reciprocal, the effective
  conductance. Section 1.4.1 states Rayleigh's monotonicity law.
[GrettaHePelecanos2024] L. Gretta, W. He and A. Pelecanos, "More Efficient k-wise
  Independent Permutations from Random Reversible Circuits via log-Sobolev Inequalities",
  arXiv:2406.08499 (2024). Section 2.2 (comparison method), Lemma 12.
[SchlichtingSlowik2017] A. Schlichting and M. Slowik, "Poincare and logarithmic Sobolev
  constants for metastable Markov chains via capacitary inequalities", Ann. Appl. Probab.
  29 (2019) 3438-3488, doi:10.1214/19-AAP1484, arXiv:1705.05135 (abstract and
  introduction read here; Corollaries 2.9 and 2.11 as recorded in the library's
  REFERENCES.md).
-/
noncomputable section
namespace Discovery.Entropy
open Finset Real Filter GK GK.EntropyMixing

/-- For e > 0 the map t -> sqrt(t^2+e) is 1-Lipschitz:
(sqrt(x^2+e) - sqrt(y^2+e))^2 <= (x-y)^2. This is the smoothing that lets `square_control` replace
f^2 by the strictly positive f^2 + e: the square roots of the values f(i)^2 + e have no larger
pairwise differences than f itself. -/
private theorem smooth_abs (x y : Real) {e : Real} (he : 0 < e) :
    (Real.sqrt (x^2+e) - Real.sqrt (y^2+e))^2 <= (x-y)^2 := by
  have x0 : 0 <= x^2+e := by positivity
  have y0 : 0 <= y^2+e := by positivity
  have hA := sq_sqrt x0
  have hB := sq_sqrt y0
  -- Write A = sqrt(x^2+e), B = sqrt(y^2+e). Expanding, (A-B)^2 = x^2 + y^2 + 2e - 2AB, so the claim
  -- is the same as AB >= xy + e. For this it suffices to bound |xy+e| by AB, i.e. to show
  -- (xy+e)^2 <= (x^2+e)(y^2+e): the difference of the two sides is e (x-y)^2 >= 0, which
  -- nlinarith finds from the hint sq_nonneg (x-y) and e > 0.
  have s : (x*y+e)^2 <= (x^2+e)*(y^2+e) := by nlinarith [sq_nonneg (x-y)]
  -- Taking nonnegative square roots, |xy+e| <= sqrt((x^2+e)(y^2+e)) = AB, and xy+e <= |xy+e|.
  have key : x*y+e <= Real.sqrt (x^2+e) * Real.sqrt (y^2+e) := by
    rw [<- sqrt_mul x0]
    exact (le_abs_self _).trans (Real.abs_le_sqrt s)
  -- Now (A-B)^2 = A^2 + B^2 - 2AB = (x^2+e) + (y^2+e) - 2AB <= (x-y)^2 by AB >= xy+e; the three
  -- facts are linear in A^2, B^2 and AB, so nlinarith only has to add them up.
  nlinarith [key, hA, hB]

variable {V E : Type*} [Fintype V] [Fintype E] {a b : E -> V} {w : E -> Real}
  {p : V -> Real} {u : V -> Pos} {C : Real}

omit [Fintype E] in
/-- Oscillation form of the two-point log-Sobolev inequality, for any finite
probability law p and any real f (zeros allowed): if (f i - f j)^2 <= A for all i, j
then 2 Ent_p(f^2) <= A. Here gap univ p g = sum p phi(g) - phi(sum p g) is the entropy
Ent_p(g), phi(x) = x log x for x > 0 and phi(0) = 0 (the continuous extension, which is what
Mathlib's x log x gives at 0). For two points it is implied by the sharp Bernoulli
log-Sobolev inequality (see the header); here it holds for any number of points and any law.
Proof: for a positive function g, convexity puts x log x below its chord between the least and
the greatest value of g; averaging bounds the entropy by that of a law on the two endpoints with
the same mean, and `gap_control` bounds twice that entropy by the squared difference of the
square roots of the endpoints. Apply it to g = f^2 + e for e > 0: `smooth_abs` bounds those
squared differences by A. Then let e decrease to 0, using that the entropy of f^2 + e is
continuous in e. -/
theorem square_control {f : V -> Real} (hp : forall i, 0 <= p i)
    (hs : Finset.univ.sum p = 1) {A : Real}
    (osc : forall i j, (f i - f j)^2 <= A) :
    2 * gap univ p (fun i => f i^2) <= A := by
  -- G e is twice the entropy of f^2 + e. We show G 0 <= A as a limit of G e <= A for e > 0.
  let G : Real -> Real := fun e => 2 * gap univ p (fun i => f i^2 + e)
  have c := Real.continuous_mul_log
  have inner (i : V) : Continuous fun e : Real => f i^2 + e :=
    continuous_const.add continuous_id
  -- G is continuous in e: a finite sum of continuous x log x terms, minus x log x of a finite sum.
  have cont : Continuous G :=
    continuous_const.mul ((continuous_finset_sum _ fun i _ =>
      continuous_const.mul (c.comp (inner i))).sub
      (c.comp (continuous_finset_sum _ fun i _ => continuous_const.mul (inner i))))
  -- For e > 0 the function f^2 + e is positive, its square roots differ by at most |f i - f j|
  -- (`smooth_abs`), so `gap_control` gives G e <= A.
  have bound (e : Real) (he : 0 < e) : G e <= A :=
    (gap_control (f := fun i => f i^2 + e) (fun i _ => hp i) hs
      (fun i _ => add_pos_of_nonneg_of_pos (sq_nonneg _) he)
      (fun i _ j _ => (smooth_abs (f i) (f j) he).trans (osc i j))).1
  -- Let e decrease to 0: a continuous function bounded by A on (0, oo) is bounded by A at 0.
  have lim := le_of_tendsto ((cont.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0:Real)) bound)
  simpa [G] using lim

/-- Log-Sobolev from pair control: if (h i - h j)^2 <= C E(h) for all h, i, j,
then Ent_p(f^2) <= (C/2) E(f) for every law p and every real f. Take h = f in the pair
control: f oscillates by at most sqrt(C E(f)), and `square_control` turns an oscillation
bound A = C E(f) into 2 Ent_p(f^2) <= A. -/
theorem log_sobolev_of (ctrl : Controls a b w C) (hp : forall i, 0 <= p i)
    (hs : Finset.univ.sum p = 1) (f : V -> Real) :
    2 * gap univ p (fun i => f i^2) <= C * energy a b w f :=
  square_control hp hs (fun i j => ctrl f i j)

variable [Nontrivial V]

/-- Standard log-Sobolev inequality with the resistance diameter R: on a
connected conductance network, for every law p and every real f,
Ent_p(f^2) <= (R/2) E(f), with E the conductance Dirichlet form
E(f) = sum_e w_e (f(a e) - f(b e))^2. Equivalently the log-Sobolev constant, in the
form Ent <= E/alpha, is at least 2/R for every law. Here R = `diameter` satisfies pair
control (`diameter_spec`), so this is `log_sobolev_of` with C = R. -/
theorem log_sobolev (hw : forall e, 0 <= w e) (conn : Connected a b w)
    (hp : forall i, 0 <= p i) (hs : Finset.univ.sum p = 1) (f : V -> Real) :
    2 * gap univ p (fun i => f i^2) <= diameter a b w * energy a b w f :=
  log_sobolev_of (((diameter_spec hw conn).2 _).mpr le_rfl) hp hs f

/-- Sharpness over laws: a constant C >= 0 gives Ent_p(f^2) <= (C/2) E(f) for
every full-support law p and every real f exactly when R <= C. So R/2 is the
best log-Sobolev constant uniform in the law (inf over p of alpha_LSI is 2/R).
The converse direction goes through 4 E(sqrt u) <= E(u, log u) (`sqrt_bound`)
and the existing sharpness theorem `positive_iff`: apply the inequality to f = sqrt u
for a density u of mean 1; then Ent_p(f^2) = H(u), so 2 H <= C E(sqrt u) <= (C/4) D, that
is 8 H <= C D, and `positive_iff` turns that into pair control, i.e. R <= C. The substitution
f = sqrt u and the comparison 4 E(sqrt u) <= D are the standard-to-modified step of
Proposition 3.6 in [BobkovTetali2006]; the inference from 8 H <= C D to pair control uses
the library's `positive_iff`. -/
theorem log_sobolev_iff (hw : forall e, 0 <= w e) (conn : Connected a b w) (hc : 0 <= C) :
    (forall p : V -> Real, (forall k, 0 < p k) -> Finset.univ.sum p = 1 ->
      forall f : V -> Real, 2 * gap univ p (fun i => f i^2) <= C * energy a b w f) <->
    diameter a b w <= C := by
  -- R <= C is the same as pair control with constant C (`diameter_spec`).
  rw [<- (diameter_spec hw conn).2 C]
  -- Backward: pair control gives log-Sobolev for every law, `log_sobolev_of`.
  refine Iff.intro (fun H => ?_)
    (fun ctrl p pos hs f => log_sobolev_of ctrl (fun k => (pos k).le) hs f)
  -- Forward: by `positive_iff` it suffices to show 8 H <= C D for every full-support law p and
  -- every density u of mean 1.
  apply (positive_iff a b hw hc).mp
  intro p u pos norm
  -- Apply the hypothesis to f = sqrt u, so that f^2 = u.
  have l := H p pos norm.prob (fun i => Real.sqrt (u i).val)
  have sq : (fun i => (Real.sqrt (u i).val)^2) = fun i => (u i).val :=
    funext fun i => sq_sqrt (u i).property.le
  -- For a density of mean 1 the Jensen gap is the entropy: the subtracted term is phi(1) = 0.
  have e : gap univ p (fun i => (u i).val) = entropy univ p u := by
    simp only [gap,phi,norm.mass,log_one,mul_zero,sub_zero,entropy]
  rw [sq,e] at l
  -- l says 2 H <= C E(sqrt u), and `sqrt_bound` says 4 E(sqrt u) <= D (times C >= 0): so
  -- 8 H <= 4 C E(sqrt u) <= C D, a linear combination.
  linarith [mul_le_mul_of_nonneg_left (sqrt_bound a b hw u) hc]

section Robust
variable {w0 : E -> Real} {t : Real}

omit [Fintype V] [Nontrivial V] in
/-- Domination of conductances passes to energies: if t w0 e <= w e for every edge then
t E_{w0}(h) <= E_w(h), since each term w e (h(a e) - h(b e))^2 has a nonnegative square factor. -/
private theorem energy_dom (dom : forall e, t * w0 e <= w e) (h : V -> Real) :
    t * energy a b w0 h <= energy a b w h := by
  unfold energy
  rw [mul_sum]
  -- Compare edge by edge: multiply the edge inequality by the square (h (a e) - h (b e))^2 >= 0.
  refine sum_le_sum fun e _ => ?_
  linarith [mul_le_mul_of_nonneg_right (dom e) (sq_nonneg (h (a e) - h (b e)))]

omit [Fintype V] [Nontrivial V] in
/-- The same domination for the dissipation: t D_{w0}(u) <= D_w(u). Each edge term is the
conductance times (u(a e) - u(b e))(log u(a e) - log u(b e)), and that product is nonnegative
because log is increasing. -/
private theorem prod_dom (dom : forall e, t * w0 e <= w e) (u : V -> Pos) :
    t * prod a b w0 u <= prod a b w u := by
  unfold prod
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  -- If x and y are the positive densities at the two ends of the edge, `sqrt_dissipation` bounds
  -- (x - y)(log x - log y) below by 4 (sqrt x - sqrt y)^2 >= 0.
  have d := GK.Research.sqrt_dissipation (u (b e)) (u (a e))
  have n : 0 <= ((u (a e)).val - (u (b e)).val) * (log (u (a e)).val - log (u (b e)).val) :=
    le_trans (by positivity) d
  linarith [mul_le_mul_of_nonneg_right (dom e) n]

omit [Fintype V] [Fintype E] [Nontrivial V] in
/-- If t > 0 and t w0 e <= w e, an edge with positive conductance in w0 has positive conductance
in w, so any path of positive edges for w0 is also a path for w: connectivity is inherited. -/
theorem connected_dom (ht : 0 < t) (dom : forall e, t * w0 e <= w e)
    (conn : Connected a b w0) : Connected a b w := fun i j =>
  Relation.ReflTransGen.mono
    (fun _ _ h => Exists.elim h fun e hl =>
      Exists.intro e (And.intro ((mul_pos ht hl.1).trans_le (dom e)) hl.2))
    (conn i j)

/-- Conductance robustness, pointwise: assume the nominal conductances w0 are nonnegative and
form a connected network, and w e >= t w0 e for every edge, with t > 0 (t may exceed 1). Then
for every law and density t * 8 Ent <= R0 * D, where R0 is the nominal resistance diameter
and D the entropy production of the perturbed network w (on the same edge list). So
D/H >= t * 8/R0 whenever H > 0. Proof: `uniform_upper` for the nominal network gives 8 H <= R0 D0, and
`prod_dom` gives t D0 <= D, so t 8 H <= t R0 D0 <= R0 D. -/
theorem robust_pointwise (hw0 : forall e, 0 <= w0 e) (ht : 0 < t)
    (dom : forall e, t * w0 e <= w e) (conn : Connected a b w0)
    (h : Normalized univ p u) :
    t * (8 * entropy univ p u) <= diameter a b w0 * prod a b w u := by
  -- `diameter_spec` gives R0 > 0; the next step uses its characterization of pair control.
  have rp := (diameter_spec hw0 conn).1
  -- The nominal bound 8 H <= R0 D0 (`uniform_upper`), where D0 is the nominal dissipation.
  have u0 := (uniform_upper hw0 rp.le (((diameter_spec hw0 conn).2 _).mpr le_rfl) h).1
  -- Multiply the nominal bound by t and the dissipation comparison t D0 <= D by R0 >= 0, then
  -- add: t 8 H <= t R0 D0 <= R0 D.
  linarith [mul_le_mul_of_nonneg_left u0 ht.le,
    mul_le_mul_of_nonneg_left (prod_dom (a := a) (b := b) dom u) rp.le]

/-- Conductance robustness, infimum form: under the same
hypotheses the resistance diameter R of the perturbed network w satisfies
t * R <= R0, and its optimal uniform rate (the infimum of D/H over
all laws and densities with H > 0, equal to 8/R by `sharp_infimum`) is at least
t * (8 / R0). Proof step (not part of the statement): w is connected, since
every positive nominal edge stays positive. The first inequality is Rayleigh's
monotonicity law for a scaled conductance (compare [DoyleSnell2000], Section 1.4.1):
raising conductances cannot raise the effective resistance. It is proved here through
pair control, by showing R0/t is a valid control constant for w. The second inequality
follows from the first and `sharp_infimum`, which says the infimum is exactly 8/R. -/
theorem robust_rate (hw0 : forall e, 0 <= w0 e) (ht : 0 < t)
    (dom : forall e, t * w0 e <= w e) (conn : Connected a b w0) :
    t * diameter a b w <= diameter a b w0 /\
      t * (8 / diameter a b w0) <= sInf (rates a b w (fun _ _ => True)) := by
  -- w is nonnegative, hence (with `connected_dom`) a connected network, so R = diameter w is
  -- defined and positive; R0 > 0 likewise.
  have hw : forall e, 0 <= w e := fun e => (mul_nonneg ht.le (hw0 e)).trans (dom e)
  have conn' := connected_dom ht dom conn
  have rp0 := (diameter_spec hw0 conn).1
  have rp := (diameter_spec hw conn').1
  have inv : t * (1/t) = 1 := mul_one_div_cancel (ne_of_gt ht)
  -- First claim t R <= R0. Show R0/t controls every pair for w; then R <= R0/t, by minimality of R.
  have le : t * diameter a b w <= diameter a b w0 := by
    have c : Controls a b w (diameter a b w0 * (1/t)) := fun h i j => by
      -- (h i - h j)^2 <= R0 E0(h) = (R0/t) (t E0(h)) <= (R0/t) E(h), using `energy_dom`.
      have r := ((diameter_spec hw0 conn).2 _).mpr le_rfl h i j
      have k : 0 <= diameter a b w0 * (1/t) := by positivity
      have m := mul_le_mul_of_nonneg_left (energy_dom (a := a) (b := b) dom h) k
      have q : diameter a b w0 * (1/t) * (t * energy a b w0 h) =
          diameter a b w0 * energy a b w0 h := by
        linear_combination (diameter a b w0 * energy a b w0 h) * inv
      linarith
    -- Minimality of the diameter gives R <= R0/t; multiply by t > 0 (t * (R0/t) = R0).
    have d := ((diameter_spec hw conn').2 _).mp c
    have m := mul_le_mul_of_nonneg_left d ht.le
    have q : t * (diameter a b w0 * (1/t)) = diameter a b w0 := by
      linear_combination (diameter a b w0) * inv
    linarith
  -- Second claim: the infimum for w is 8/R (`sharp_infimum`), and 8/R - t 8/R0 =
  -- 8 (R0 - t R)/(R R0) >= 0 by the first claim.
  refine And.intro le ?_
  rw [sharp_infimum hw conn']
  have diff : 8 / diameter a b w - t * (8 / diameter a b w0) =
      8 * (diameter a b w0 - t * diameter a b w) / (diameter a b w * diameter a b w0) := by
    field_simp
  have z : 0 <= 8 * (diameter a b w0 - t * diameter a b w) /
      (diameter a b w * diameter a b w0) :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr le)) (mul_pos rp rp0).le
  linarith
end Robust

section Edge
/-! Single edge: Bobkov-Tetali lower bound, sharp at the half-half law (Example 3.9 of
[BobkovTetali2006], where the derivation is left as an exercise). Two vertices carry the law
(P, Q) with P + Q = 1, joined by one edge of conductance c. Take masses P, Q > 0 and density
values x, y > 0 with P x + Q y = 1. The claim is that the entropy P x log x + Q y log y is at
most 1/K times the edge factor (x - y)(log x - log y), with K = (1/r + 1/s)^2. The network
dissipation of the edge is c times that factor.
Write P = r^2 and Q = s^2 with r, s > 0 for the two masses and K = (1/r + 1/s)^2. With
t = x/y the claim reduces to bt r s t >= 0, where bt is convex because
t^2 (r^2 t + s^2) bt''(t) = (r t - s)^2, and bt(1) = bt'(1) = 0. A convex function
whose derivative vanishes at 1 has its minimum there, and bt(1) = 0, so bt >= 0. -/

/-- The one-variable reduction of the single-edge inequality. With t = x/y and the mass
relation r^2 x + s^2 y = 1 (so r^2 t + s^2 = 1/y), y times `bt r s t` equals the edge factor
(x - y)(log x - log y) minus K times the entropy; since y > 0, the single-edge inequality is
equivalent to `bt r s t >= 0`. -/
private def bt (r s t : Real) : Real :=
  (t-1)*log t - (1/r+1/s)^2*(r^2*phi t - phi (r^2*t+s^2))

/-- For r, s > 0, the derivative of `bt` on t > 0 (checked by `bt_deriv`). It vanishes at t = 1
when r^2 + s^2 = 1, and it is nondecreasing there by `bt1_deriv`. -/
private def bt1 (r s t : Real) : Real :=
  log t + 1 - 1/t - (1/r+1/s)^2*r^2*(log t - log (r^2*t+s^2))

/-- The second derivative of `bt`: for r > 0, s > 0 and t > 0, bt1 has derivative
(r t - s)^2 / (t^2 (r^2 t + s^2)). The denominator is positive, so this is nonnegative and `bt`
is convex on (0, oo). -/
private theorem bt1_deriv {r s t : Real} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (bt1 r s) ((r*t-s)^2/(t^2*(r^2*t+s^2))) t := by
  have q : 0 < r^2*t+s^2 := by positivity
  have t0 := ht.ne'
  have q0 := q.ne'
  have r0 := hr.ne'
  have s0 := hs.ne'
  have h1 := Real.hasDerivAt_log t0
  have h2 := (hasDerivAt_const t (1:Real)).div (hasDerivAt_id' t) t0
  have h3 := (((hasDerivAt_id' t).const_mul (r^2)).add_const (s^2)).log q0
  -- Differentiate log t + 1 - 1/t - K r^2 (log t - log (r^2 t + s^2)) term by term (sum, quotient,
  -- and chain rules); h1, h2, h3 are the derivatives of log t, 1/t and log (r^2 t + s^2).
  have h : HasDerivAt (bt1 r s) _ t :=
    ((h1.add_const 1).sub h2).sub ((h1.sub h3).const_mul ((1/r+1/s)^2*r^2))
  -- The resulting rational function equals (r t - s)^2 / (t^2 (r^2 t + s^2)): clear denominators
  -- (t, r, s, r^2 t + s^2 are nonzero) and compare the two polynomials.
  refine h.congr_deriv ?_
  field_simp
  ring

/-- For r, s, t > 0, `bt1` is the derivative of `bt` with respect to t. Use the product rule on
(t - 1) log t and `dphi` for the derivative of x log x at the positive inputs t and
r^2 t + s^2. -/
private theorem bt_deriv {r s t : Real} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (bt r s) (bt1 r s t) t := by
  have q : 0 < r^2*t+s^2 := by positivity
  have t0 := ht.ne'
  have r0 := hr.ne'
  have s0 := hs.ne'
  have h1 := ((hasDerivAt_id' t).sub_const 1).mul (Real.hasDerivAt_log t0)
  have h2 := dphi (hasDerivAt_id' t) ht
  have h3 := dphi (((hasDerivAt_id' t).const_mul (r^2)).add_const (s^2)) q
  -- h1: derivative of (t - 1) log t. h2, h3: derivatives of phi t and phi (r^2 t + s^2).
  have h : HasDerivAt (bt r s) _ t :=
    h1.sub (((h2.const_mul (r^2)).sub h3).const_mul ((1/r+1/s)^2))
  -- Match the sum of these derivatives with the closed form `bt1`: a rational identity.
  refine h.congr_deriv ?_
  unfold bt1
  field_simp
  ring

/-- For r, s > 0 with r^2 + s^2 = 1, `bt` is nonnegative on t > 0. Both bt(1) and the derivative bt1(1)
vanish there. The derivative is nondecreasing (`bt1_deriv`), so it is <= 0 on (0, 1] and >= 0
on [1, oo): bt decreases down to t = 1 and increases after it, so bt(t) >= bt(1) = 0. -/
private theorem bt_nonneg {r s t : Real} (hr : 0 < r) (hs : 0 < s) (hrs : r^2+s^2 = 1)
    (ht : 0 < t) : 0 <= bt r s t := by
  -- bt1(1) = 0 and bt(1) = 0: with t = 1 the arguments are 1 and r^2 + s^2 = 1, and log 1 = 0.
  have b1 : bt1 r s 1 = 0 := by simp [bt1, hrs]
  have b0 : bt r s 1 = 0 := by simp [bt, phi, hrs]
  -- bt1 is monotone on (0, oo): its derivative is a square over a positive number (mean value
  -- theorem for functions with nonnegative derivative).
  have mono : MonotoneOn (bt1 r s) (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (bt1_deriv hr hs (Set.mem_Ioi.mp hx)).continuousAt.continuousWithinAt)
      (fun x hx => (bt1_deriv hr hs (Set.mem_Ioi.mp (interior_subset hx))).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have x0 := Set.mem_Ioi.mp (interior_subset hx)
        rw [(bt1_deriv hr hs x0).deriv]
        exact div_nonneg (sq_nonneg _)
          (mul_pos (pow_pos x0 2) (add_pos (mul_pos (pow_pos hr 2) x0) (pow_pos hs 2))).le)
  have one : (0:Real) < 1 := one_pos
  match le_total t 1 with
  | Or.inl h =>
    -- t <= 1: bt' = bt1 <= bt1(1) = 0 on [t, 1], so bt is nonincreasing there and bt t >= bt 1.
    have anti : AntitoneOn (bt r s) (Set.Icc t 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc t 1)
        (fun x hx => (bt_deriv hr hs (ht.trans_le (Set.mem_Icc.mp hx).1)).continuousAt.continuousWithinAt)
        (fun x hx => (bt_deriv hr hs (ht.trans_le (Set.mem_Icc.mp (interior_subset hx)).1)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have m := Set.mem_Icc.mp (interior_subset hx)
          have x0 := ht.trans_le m.1
          rw [(bt_deriv hr hs x0).deriv, <- b1]
          exact mono x0 one m.2)
    have k := anti (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
    linarith
  | Or.inr h =>
    -- t >= 1: bt' = bt1 >= bt1(1) = 0 on [1, t], so bt is nondecreasing there and bt t >= bt 1.
    have up : MonotoneOn (bt r s) (Set.Icc 1 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 1 t)
        (fun x hx => (bt_deriv hr hs (one.trans_le (Set.mem_Icc.mp hx).1)).continuousAt.continuousWithinAt)
        (fun x hx => (bt_deriv hr hs (one.trans_le (Set.mem_Icc.mp (interior_subset hx)).1)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have m := Set.mem_Icc.mp (interior_subset hx)
          have x0 := one.trans_le m.1
          rw [(bt_deriv hr hs x0).deriv, <- b1]
          exact mono one x0 m.1)
    have k := up (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
    linarith

/-- Scalar single-edge inequality (Bobkov-Tetali 2006, Example 3.9): for r, s, x, y > 0, put
P = r^2 and Q = s^2; assume P + Q = 1 and P x + Q y = 1. Then
(1/r + 1/s)^2 (P x log x + Q y log y) <= (x - y)(log x - log y). The proof applies
`bt_nonneg` at t = x/y and multiplies by y > 0. Normalization gives r^2 t + s^2 = 1/y and
1 - r^2 x = s^2 y; with log (x/y) = log x - log y, the logarithmic terms combine to
r^2 x log x + s^2 y log y. -/
theorem edge_scalar {r s x y : Real} (hr : 0 < r) (hs : 0 < s) (hrs : r^2+s^2 = 1)
    (hx : 0 < x) (hy : 0 < y) (m : r^2*x + s^2*y = 1) :
    (1/r+1/s)^2 * (r^2*(x*log x) + s^2*(y*log y)) <= (x-y)*(log x - log y) := by
  have g := bt_nonneg hr hs hrs (div_pos hx hy)
  have y0 := hy.ne'
  have r0 := hr.ne'
  have s0 := hs.ne'
  -- Three logarithm facts: log (x/y) = log x - log y; r^2 (x/y) + s^2 = 1/y by the mass
  -- relation; log (1/y) = - log y.
  have l1 : log (x/y) = log x - log y := Real.log_div hx.ne' y0
  have l2 : r^2*(x/y)+s^2 = 1/y := by
    field_simp
    linarith
  have l3 : log (1/y) = - log y := by rw [one_div, Real.log_inv]
  -- Multiplying bt(x/y) by y gives the dissipation minus K (r^2 x (log x - log y) + log y),
  -- by the three facts and clearing the denominator y.
  have eq : y * bt r s (x/y) = (x-y)*(log x - log y) -
      (1/r+1/s)^2*(r^2*x*(log x - log y) + log y) := by
    unfold bt phi
    rw [l2, l1, l3]
    field_simp
    ring
  have g' := mul_nonneg hy.le g
  rw [eq] at g'
  -- Use 1 - r^2 x = s^2 y to replace K (r^2 x (log x - log y) + log y) by
  -- K (r^2 x log x + s^2 y log y).
  have mm := congrArg (fun q => q * ((1/r+1/s)^2 * log y)) m
  simp only at mm
  linarith

/-- Single edge of conductance c >= 0 between `true` and `false`, any
full-support law p: the entropy production dominates
c (1/sqrt(p true) + 1/sqrt(p false))^2 times the entropy, so the best rate
for the law p is at least c (1/sqrt p + 1/sqrt q)^2 (at p = 1/2 the
bound is 8c). This is Example 3.9 of [BobkovTetali2006] in conductance form
(see the header for the dictionary). Proof: put r = sqrt(p true), s = sqrt(p false)
in `edge_scalar` and multiply by c >= 0. -/
theorem single_edge {c : Real} (hc : 0 <= c) {p : Bool -> Real} {u : Bool -> Pos}
    (hp : forall k, 0 < p k) (h : Normalized univ p u) :
    c * (1/Real.sqrt (p true) + 1/Real.sqrt (p false))^2 * entropy univ p u <=
      prod (fun _ : Unit => true) (fun _ => false) (fun _ => c) u := by
  have rt := sq_sqrt (hp true).le
  have rf := sq_sqrt (hp false).le
  -- The two masses add to 1 and the density has mean 1; both read off the two-point sums.
  have hrs : Real.sqrt (p true)^2 + Real.sqrt (p false)^2 = 1 := by
    rw [rt, rf]
    have pr := h.prob
    rw [Fintype.sum_bool] at pr
    exact pr
  have m : Real.sqrt (p true)^2 * (u true).val + Real.sqrt (p false)^2 * (u false).val = 1 := by
    rw [rt, rf]
    have ms := h.mass
    rw [Fintype.sum_bool] at ms
    exact ms
  -- The scalar inequality, with r, s the square roots of the masses.
  have k := edge_scalar (sqrt_pos.mpr (hp true)) (sqrt_pos.mpr (hp false)) hrs
    (u true).property (u false).property m
  rw [rt, rf] at k
  -- Evaluate the entropy and the one-edge dissipation on the two vertices.
  have ep : entropy univ p u = p true * ((u true).val * log (u true).val) +
      p false * ((u false).val * log (u false).val) := Fintype.sum_bool _
  have pp : prod (fun _ : Unit => true) (fun _ => false) (fun _ => c) u =
      c * ((u true).val - (u false).val) * (log (u true).val - log (u false).val) := by
    simp only [prod, Finset.univ_unique, Finset.sum_singleton]
  rw [ep, pp, mul_assoc c, mul_assoc c]
  exact mul_le_mul_of_nonneg_left k hc

/-- Single edge of conductance c > 0, half-half law: the Bobkov-Tetali lower
bound is sharp there, attained in the limit: the infimum of D/H over all densities with positive
entropy at p = (1/2, 1/2) is exactly 8c, the value of c (1/sqrt p + 1/sqrt q)^2 at p = 1/2.
Proved from the existing `pair_infimum` (the infimum is 8 over the pair resistance)
and the single-edge resistance 1/c. This matches the equality case a = b of
Example 3.9 in [BobkovTetali2006]. -/
theorem single_edge_half {c : Real} (hc : 0 < c) :
    sInf (pairRates (fun _ : Unit => true) (fun _ => false) (fun _ => c) true false
      (fun _ => True)) = 8 * c := by
  -- The edge is its own positive-conductance path between the two vertices.
  have hw : forall e : Unit, 0 <= (fun _ : Unit => c) e := fun _ => hc.le
  have path : Linked (fun _ : Unit => true) (fun _ => false) (fun _ => c) true false :=
    Relation.ReflTransGen.single (Exists.intro () (And.intro hc (Or.inl (And.intro rfl rfl))))
  have ne : Not (true = false) := by decide
  -- `pair_infimum` gives 8 / resistance. It remains to compute the single-edge resistance as 1/c.
  rw [pair_infimum hw path ne]
  have spec := resistance_spec hw path ne
  have en (f : Bool -> Real) :
      energy (fun _ : Unit => true) (fun _ => false) (fun _ => c) f = c * (f true - f false)^2 := by
    simp only [energy, Finset.univ_unique, Finset.sum_singleton]
  -- Upper bound: for every f, (f true - f false)^2 = (1/c) c (f true - f false)^2 = (1/c) E(f),
  -- so 1/c controls the pair and the resistance is at most 1/c.
  have upper : resistance (fun _ : Unit => true) (fun _ => false) (fun _ => c) true false <= 1/c := by
    apply (spec.2 _).mp
    intro f
    rw [en, <- mul_assoc, one_div_mul_cancel hc.ne', one_mul]
  -- Lower bound: test the control inequality on the indicator f = 1 at `true`, 0 at `false`:
  -- 1 <= resistance * c, so resistance >= 1/c.
  have lower : 1/c <= resistance (fun _ : Unit => true) (fun _ => false) (fun _ => c) true false := by
    have ctrl := (spec.2 _).mpr le_rfl (fun k => if k then 1 else 0)
    rw [en] at ctrl
    norm_num at ctrl
    have inv : c * (1/c) = 1 := mul_one_div_cancel hc.ne'
    have k0 : 0 <= 1/c := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ctrl k0,
      congrArg (fun z => resistance (fun _ : Unit => true) (fun _ => false) (fun _ => c) true false * z) inv]
  -- resistance = 1/c, so 8 / (1/c) = 8 c.
  rw [le_antisymm upper lower]
  field_simp
end Edge
end Discovery.Entropy
