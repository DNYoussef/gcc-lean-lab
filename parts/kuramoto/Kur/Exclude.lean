import Kur.Stability
import Kur.Population
import Kur.Checks
import Kur.Tail
import Kur.Apply
import GKLogMetric

/-!
Kur.Exclude: an upper bound on the total edge weight of a Hessian-stable state whose phases
cluster near an equally spaced q-point grid. At a local minimum it also bounds the minimum row
density, since the minimum row sum is at most the average.

What is proved. Take `n > 0`, weights `A i j` in `[0,1]` (`UnitBox`), a phase vector `theta` whose
Hessian form is nonnegative (`Stable`, which holds at every local minimum, `second`), a
labelling `z i` of each oscillator by one of q grid points, and a rotation `o`, with q >= 2
and q != 4. `screen`: the total weight `W A` is below `0.683877*n^2 + imbalance z^2 +
24*n*cost`, where `imbalance` measures how unequally the q grid points are populated and
`cost` how far the phases are from the rotated grid (chord distance, `displacement`).
`exclusion`: at a local minimum with every row sum at least `mu*n` (`Dense`), `mu` is below
`0.683877 + (imbalance/n)^2 + 24*cost/n`. `original`: the same with the cost replaced by an
angular error `eps` per oscillator, bound `0.6839 + (imbalance/n)^2 + 24*eps`.

Idea: a Lagrange multiplier. Stability gives `traceB >= 0` (Kur.Stability), i.e. the sum of
`A i j*b(cos(theta i - theta j))` is nonnegative, so `W <= sum A i j*(1 + l*b(cos ...))` for
every `l >= 0`. For the actual phase difference `d`, the weighted term `a*(1 + l*b(cos d))`
is at most `F l d` since the maximum over `a` in `[0,1]` occurs at an endpoint.
For the multiplier `0 <= l <= 4` supplied by `cert`, replacing actual angles by grid
centers costs at most 12 times the sum of their chord errors (`pair`). The factor 12
uses both `l <= 4` and the Lipschitz constant 3 for `b` on `[-1,1]`. Summing over pairs
reduces the estimate to `grid q l` and the population imbalance (`population`,
Kur.Population). For `q >= 2` and `q != 4`, `cert` gives `grid q l < 0.683877*q` by finite
certificates for `q <= 60` and the integral estimate of Kur.Tail for larger grids.

Comparison with the published route. Yoneda, Tatsukawa and Teramae [YonedaTatsukawaTeramae2021]
study twisted states on circulant networks with 0/1 couplings. Their Jacobian is circulant, so
its eigenvalues are Fourier sums, linear in the binary coupling choices; for a fixed size and
twist, Theorem 1 (Section IV) solves the integer program for the densest circulant that
stabilizes that twisted state. Their connectivity is minimum degree divided by `n-1` (p. 1).
For a simple regular graph of degree `d` on `n >= 2` vertices, the largest `mu` satisfying
`Dense A mu` is `d/n` with zero diagonal or `(d+1)/n` after adding a unit diagonal. The
diagonal leaves phase differences on distinct pairs unchanged and contributes zero to the
energy and Hessian. Both density conventions differ from `d/(n-1)` by at most `1/n`.
The comparison of constants below is therefore a limiting one.
Their Theorem 2 (Section VI, p. 6, eqs. (43)-(44)) gives the supremum 0.683875... for
nonsynchronous twists on simple circulants under strict linear stability modulo rotation.
The Jacobian has one zero eigenvalue from common rotation and all other eigenvalues must be
negative (Section II.B, p. 2, and Section IV, p. 3). The supremum is approached along
`N = 19m`, `p = m` and is not attained at finite `N`. It gives a lower bound for critical
connectivity. Here `Stable` requires a nonnegative Hessian and allows additional zero modes.

Here `screen` applies for `n > 0` to Hessian-stable states of weighted matrices with entries
in `[0,1]` and any labelling on a grid of `q >= 2` points with `q != 4`. It uses the Hessian
in the directions `cos theta` and `sin theta`, the real and imaginary parts of a Fourier mode
for a uniform twist. The multiplier bounds the total weight with population and displacement
errors. Its constant 0.683877 is slightly above the limiting value in (44). At a local
minimum, `exclusion` gives a density bound below one whenever
`(imbalance/n)^2 + 24*cost/n < 0.316123`. The labelling and rotation are inputs. The paper
optimizes over binary circulant couplings (Section IV, Theorem 1).

References.
[YonedaTatsukawaTeramae2021] R. Yoneda, T. Tatsukawa and J.-n. Teramae, "The lower bound of the
network connectivity guaranteeing in-phase synchronization", arXiv:2104.05954 v2, 2021.

Scope note: the published value is in doi:10.1063/5.0054271 (arXiv:2104.05954). It is for stable
nonsynchronous twisted states on circulants with strict linear stability modulo rotation.
-/

noncomputable section
namespace Kur
open Real Finset
variable {n q : ℕ}
/-- Total weight `sum_i sum_j A i j` over all ordered pairs, diagonal included; for a symmetric 0/1
matrix with zero diagonal it is twice the undirected edge weight. -/
def W (A : Mat n) := ∑ i, ∑ j, A i j
/-- Edge weights lie in `[0,1]`. -/
def UnitBox (A : Mat n) := ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1
/-- Every row sum of `A` (diagonal included) is at least `mu*n`. -/
def Dense (A : Mat n) (μ : ℝ) := ∀ i, μ*n ≤ ∑ j, A i j
/-- Chord length `2*|sin(x/2)|` of an angle `x`: the distance between two points of the unit
circle at angular separation `x`. It is at most `|x|` and does not change when `x` moves by `2*pi`. -/
def displacement (x : ℝ) := 2*|sin (x/2)|
/-- Cosines of two angles differ by at most the chord length of the angle difference:
`cos x - cos y = -2 sin((x+y)/2) sin((x-y)/2)`, and `|sin((x+y)/2)| <= 1`. -/
theorem cosdiff (x y : ℝ) : |cos x - cos y| ≤ displacement (x-y) := by
  rw [cos_sub_cos,abs_mul,abs_mul,abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _)) (abs_nonneg _)
/-- Triangle inequality for chord length: `displacement (x-y) <= displacement x + displacement y`.
From `sin((x-y)/2) = sin(x/2)cos(y/2) - cos(x/2)sin(y/2)` and `|cos| <= 1`. -/
theorem move (x y : ℝ) : displacement (x-y) ≤ displacement x + displacement y := by
  unfold displacement
  -- split (x-y)/2 as x/2 - y/2 and expand sin of a difference
  rw [sub_div,sin_sub]
  -- triangle inequality for the two products
  have u := abs_sub (sin (x/2)*cos (y/2)) (cos (x/2)*sin (y/2))
  rw [abs_mul,abs_mul] at u
  -- |sin(x/2)*cos(y/2)| <= |sin(x/2)| and |cos(x/2)*sin(y/2)| <= |sin(y/2)|, as |cos| <= 1
  linarith [mul_le_of_le_one_right (abs_nonneg (sin (x/2))) (abs_cos_le_one (y/2)),
    mul_le_of_le_one_left (abs_nonneg (sin (y/2))) (abs_cos_le_one (x/2))]
/-- Pairwise estimate. For `0 <= l <= 4`, a weight `a` in `[0,1]`, actual phases `x, y`, grid
centres `c, d` and rotation `o`:
`a + l*a*b(cos(x-y)) <= F l (c-d) + 12*displacement(x-o-c) + 12*displacement(y-o-d)`.
Reason: `a*(1 + l*b(cos(x-y))) <= max 0 (1 + l*b(cos(x-y)))` for `a` in `[0,1]`; the cosine
moves by at most the two chord errors (`cosdiff`, `move`). The values `cos (x-y)` and `cos (c-d)`
lie in `[-1,1]`, where `b` is 3-Lipschitz (`bLip`). The bound `l <= 4` gives the factor 12. -/
theorem pair {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 4) {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1)
    (x y c d o : ℝ) :
    a + l*(a*b (cos (x-y))) ≤ F l (c-d) +
      (12*displacement (x-o-c)+12*displacement (y-o-d)) := by
  -- the cosine of the actual difference is within the two chord errors of the grid cosine
  have H : |cos (x-y)-cos (c-d)| ≤ displacement (x-o-c)+displacement (y-o-d) := by
    apply (cosdiff _ _).trans
    rw [show x-y-(c-d)=x-o-c-(y-o-d) by ring]
    exact move _ _
  -- b changes by at most 3 times that
  have p := (bLip (abs_cos_le_one (x-y)) (abs_cos_le_one (c-d))).trans
    (mul_le_mul_of_nonneg_left H (by norm_num))
  -- l*(difference of b) <= l*|difference| <= 4*|difference|
  have f := mul_le_mul_of_nonneg_left (le_abs_self (b (cos (x-y))-b (cos (c-d)))) hl
  have g := mul_le_mul_of_nonneg_right hu (abs_nonneg (b (cos (x-y))-b (cos (c-d))))
  -- with v = 1 + l*b(cos(x-y)): k and j give a*v <= a*max(0,v) <= max(0,v); U and r say the grid
  -- maximum is at least its bracket and at least 0
  have k := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (1+l*b (cos (x-y)))) ha.1
  have j := mul_le_of_le_one_left (le_max_left (0:ℝ) (1+l*b (cos (x-y)))) ha.2
  have U := le_max_right (0:ℝ) (1+l*b (cos (c-d)))
  have r := le_max_left (0:ℝ) (1+l*b (cos (c-d)))
  unfold F
  have nn : 0 ≤ displacement (x-o-c)+displacement (y-o-d) := by unfold displacement; positivity
  -- two cases for max 0 (1 + l*b(cos(x-y))): if the bracket is positive the left side is at most
  -- the bracket, which p, f, g compare with F l (c-d); if not, the left side is at most 0, while
  -- F and the displacement terms are nonnegative
  rcases max_choice (0:ℝ) (1+l*b (cos (x-y))) with h|h <;> linarith

/-- For every grid size `q >= 2` with `q != 4` there is a multiplier `l` in `[0,4]` with
`grid q l < 0.683877*q`: a finite integer certificate for `q <= 60` (`checked` and
`valid_grid`) and the integral estimate `tail` with `l = 4/3` for `q >= 61`. -/
theorem cert (hq : 2 ≤ q) (ne : q ≠ 4) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 4 ∧ grid q l < 0.683877*q := by
  by_cases u : q ≤ 60
  · obtain ⟨l,v⟩ := checked q hq u ne
    exact valid_grid v
  exact ⟨4/3,by norm_num,by norm_num,tail q (by omega)⟩

/-- Total chord distance of the phases from the rotated grid: oscillator `i` is labelled by
the grid point `z i`, and its phase is compared with `o + center (z i)`. -/
def cost (θ : Vec n) (z : Fin n → Fin q) (o : ℝ) :=
  ∑ i, displacement (θ i-o-center (z i))

/-- Weight bound. Under `UnitBox A` and Hessian stability of `theta`, for `n > 0`, `q >= 2`,
`q != 4`, labelling `z` and rotation `o`: `W A < 0.683877*n^2 + imbalance z^2 + 24*n*cost`.
Each oscillator's chord error carries coefficient 12 in each endpoint position of the pair
estimate, and there are `n` ordered pairs per position, giving `12*n + 12*n = 24*n` times the
total chord cost. -/
theorem screen {A : Mat n} {θ : Vec n} (hn : 0 < n) (ha : UnitBox A)
    (h : Stable A θ) (z : Fin n → Fin q) (o : ℝ) (hq : 2 ≤ q) (ne : q ≠ 4) :
    W A < 0.683877*(n:ℝ)^2 + imbalance z^2 + 24*n*cost θ z o := by
  -- pick the multiplier l with grid q l < 0.683877*q
  obtain ⟨l,hl,hu,v⟩ := cert hq ne
  -- stability gives traceB >= 0; since l >= 0, W <= W + l*traceB (the Lagrange-multiplier step)
  have t := mul_nonneg hl (trace h)
  -- sum the pair estimate over all pairs (i, j)
  have p := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ =>
    pair hl hu (ha i j) (θ i) (θ j) (center (z i)) (center (z j)) o))
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at p
  have q' : 0 < q := by omega
  -- write each grid count as n/q + e_a with sum e_a = 0: constant row and column sums cancel the
  -- linear terms, and in the quadratic term F may be replaced by F-1 (as sum e_a = 0), with
  -- |F-1| <= 1, leaving at most (sum |e_a|)^2 = imbalance^2
  have pop := population z q' hl hu
  unfold K at pop
  -- n*(n/q)*(0.683877*q) = 0.683877*n^2
  have a := mul_lt_mul_of_pos_left v (show 0 < (n:ℝ)*(n/(q:ℝ)) by positivity)
  rw [show (n:ℝ)*(n/(q:ℝ))*(0.683877*q) = 0.683877*(n:ℝ)^2 by field_simp] at a
  unfold traceB at t
  unfold W cost
  -- combine: W <= W + l*traceB <= (sum of pair estimates) < the stated bound
  linarith

/-- Row-density bound at a local minimum. Under the hypotheses of `screen` (`n > 0`, `UnitBox A`,
`q >= 2`, `q != 4`), let `theta` be a local minimum and every row sum at least `mu*n`
(`Dense A mu`). Adding the row bounds gives `W A >= mu*n^2`; dividing `screen` by `n^2` gives
`mu < 0.683877 + (imbalance z/n)^2 + 24*(cost/n)`. -/
theorem exclusion {A : Mat n} {θ : Vec n} {μ : ℝ} (hn : 0 < n) (ha : UnitBox A)
    (hd : Dense A μ) (h : IsLocalMin (energy A) θ) (z : Fin n → Fin q)
    (o : ℝ) (hq : 2 ≤ q) (ne : q ≠ 4) :
    μ < 0.683877 + (imbalance z / n)^2 + 24*(cost θ z o / n) := by
  -- a local minimum is Hessian-stable, so `screen` applies
  have p := screen hn ha (second h) z o hq ne
  -- adding the n row bounds gives W A >= mu*n*n
  have d := sum_le_sum (s:=univ) (fun i _ => hd i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at d
  unfold W at p
  -- multiply the target by n^2 > 0 and clear denominators
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n:ℝ)^2 by positivity)
  rw [mul_add,mul_add,div_pow,← mul_assoc _ (24:ℝ),mul_comm _ (24:ℝ),mul_assoc (24:ℝ)]
  have np : (n:ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 np),show (n:ℝ)^2*(cost θ z o / n) = n*cost θ z o by field_simp]
  linarith

/-- Angular-error form. Under the hypotheses of `exclusion`, suppose each phase is within `eps` of
its rotated grid point modulo `2*pi`. Then the chord cost is at most `n*eps` (using
`displacement x <= |x|` and `2*pi`-periodicity of `displacement`), and substituting into
`exclusion` gives `mu < 0.6839 + (imbalance z/n)^2 + 24*eps` (as `0.683877 <= 0.6839`). -/
theorem original {A : Mat n} {θ : Vec n} {μ ε : ℝ} (hn : 0 < n) (ha : UnitBox A)
    (hd : Dense A μ) (h : IsLocalMin (energy A) θ) (z : Fin n → Fin q)
    (o : ℝ) (hq : 2 ≤ q) (ne : q ≠ 4)
    (e : ∀ i, ∃ k : ℤ, |θ i-o-center (z i) - k*(2*π)| ≤ ε) :
    μ < 0.6839 + (imbalance z / n)^2 + 24*ε := by
  -- pointwise: the chord distance is at most eps, since it is periodic and below |angle|
  have point (i : Fin n) : displacement (θ i-o-center (z i)) ≤ ε := by
    obtain ⟨k,hk⟩ := e i
    generalize θ i-o-center (z i) = x at *
    -- displacement x = displacement (x - k*2pi): compare squares, (2 sin(x/2))^2 = 2(1 - cos x)
    -- and cosine has period 2*pi
    have H : displacement x = displacement (x-k*(2*π)) := by
      apply (sq_eq_sq₀ (by unfold displacement; positivity) (by unfold displacement; positivity)).mp
      simp only [displacement,mul_pow,sq_abs,sin_sq_eq_half_sub,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      rw [cos_sub_int_mul_two_pi]
    rw [H,displacement]
    -- 2|sin(u/2)| <= |u| for u = x - k*2pi, and |u| <= eps
    have u := abs_sin_le_abs (x:=(x-k*(2*π))/2)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at u
    linarith
  -- each of the n chord distances is at most eps, so cost <= n*eps; dividing by n > 0 gives cost/n <= eps
  have r := sum_le_sum (s:=univ) (fun i _ => point i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at r
  have cp : cost θ z o / n ≤ ε := (div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr (by unfold cost; linarith)
  linarith [exclusion hn ha hd h z o hq ne]
end Kur
