import Kur.Transport

/-!
Kur.Row: what a local minimum says about one oscillator's row, and the cap on one cluster
(coarse version).

What is proved.
- `rows`: let the weights lie in [0,1] and be symmetric, and let `theta` be a local minimum of
  `energy A`. Then for every oscillator `j`, `sum_l A j l * cos (theta j - theta l) >= 0` and
  `sum_l A j l * sin (theta j - theta l) = 0`.
- `big`: let the weights be symmetric in [0,1] and `a + u` a local minimum, with `a` a quarter-turn
  configuration, `|u i| <= 0.005` and every row sum at least 0.712 n. If some oscillator `j` lies
  outside the cluster of `k`, then `sameMass a k <= 0.65 * n`.

Idea of `rows`. A local minimum is a critical point whose Hessian form is nonnegative
(`stationary` in Kur.Shear and `second` in Kur.Stability). Test both conditions on the vector that
is 1 at `j` and 0 elsewhere: moving only `j` gives a first derivative equal to twice the sine row
sum, which must vanish. The second derivative is twice the off-diagonal cosine row sum, which must
be nonnegative. Adding the diagonal weight `A j j >= 0` (its cosine is 1) gives the stated bound
for the full row. Symmetry makes the weights of the edges
`(i, j)` and `(j, i)` equal; exchanging the endpoints keeps the cosine and the squared direction
difference of the second derivative, and in the first derivative it reverses both the sine and the
direction difference, keeping their product.

Idea of `big`. Let `p` be the size of the cluster of `k`. Tilt the row of `j` by the angle from the
cluster of `k` to the cluster of `j`; `rows` makes the tilted sum nonnegative. Its term for a
member of the cluster of `k` is at most 0.01 - A j l, and its term for every other oscillator is
at most 2 - A j l. Summing over the whole row gives 1.99 p <= 2 n - (row sum of j) <= 1.288 n.
The finer version, with offsets up to 0.00005 and density 0.708, is `Kur.Fine.big` in Kur.FineFlow.

Comparison with the published route. The one-vertex test is known. [LepsveridzeZhang2026] (Section
2) give the first- and second-order conditions in equations (2) and (3), and the proof of Lemma 3
tests equation (3) on the indicator of a single vertex; [OKeeffe2026] (Appendix A.1, proof of
Lemma 2) gets the corresponding condition on each class of equal phases by averaging the
nonnegative diagonal entries of the positive semidefinite Hessian over the class. Our route is the
same idea, for one vertex at a time, with real weights in [0,1] in place of simple graphs, and
with the sine identity taken from the same test vector. For `big`: for an unsynchronized
equilibrium exactly at the corners of a square, on a simple graph with augmented minimum degree
(delta + 1)/n > 0.7 and positive semidefinite Hessian, [OKeeffe2026b] (Appendix B, Steps 1 and 2)
shows that all four corners are occupied and that opposite groups share no edges. Counting the
missing neighbours of a vertex in the opposite group gives the cap n - (delta + 1) on each group,
equation (B1). Our `big` gives the looser cap 0.65 n, for symmetric weights in [0,1], offsets up
to 0.005 and row sums at least 0.712 n, from the first- and second-order conditions at one
oscillator outside the cluster.

References.
[LepsveridzeZhang2026] S. Lepsveridze and S. Zhang, "Graphs with connectivity 3/4 - epsilon are
globally synchronizing", arXiv:2608.20010, 2026 (arXiv preprint).
[OKeeffe2026] K. P. O'Keeffe, "Below 3/4: the critical connectivity of Kuramoto networks is at
most 0.717", arXiv:2611.40684, 2026 (arXiv preprint).
[OKeeffe2026b] K. P. O'Keeffe, "Below 3/4: Kuramoto networks with connectivity 0.717 are globally
synchronizing", arXiv:2612.02130, 2026 (arXiv preprint; Appendix B, Steps 1 and 2 read).
-/
noncomputable section
namespace Kur
open Real Finset
variable {n : ℕ}
/-- Row conditions at a local minimum. For symmetric weights in [0,1] and a local minimum `theta`
of `energy A`, every oscillator `j` has a nonnegative cosine sum and a zero sine sum:
`0 <= sum_l A j l * cos (theta j - theta l)` and `sum_l A j l * sin (theta j - theta l) = 0`.
The derivative in the direction that moves only `j` is twice the sine row sum. Half the second
derivative is the off-diagonal cosine sum; adding the nonnegative diagonal weight gives the full
cosine row sum. Used by `big` and by
Kur.FineFlow. -/
theorem rows {A : Mat n} {θ : Vec n} (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) θ) (j : Fin n) :
    0 ≤ ∑ l, A j l*cos (θ j-θ l) ∧ ∑ l, A j l*sin (θ j-θ l)=0 := by
  -- the test direction: 1 at j and 0 elsewhere
  let v : Vec n := fun i => if i=j then 1 else 0
  have t := second h v
  have w := stationary h v
  -- for g = cos or sin, the double sum of the two ordered terms of each edge, weighted by v i and
  -- v l, collapses to twice the row sum at j (symmetry of the sum over (i, l) and v = indicator)
  have f (g : ℝ → ℝ) : (∑ i, ∑ l, (A i l*g (θ i-θ l)*v i+A l i*g (θ l-θ i)*v l)) =
      2*(∑ l, A j l*g (θ j-θ l)) := by
    simp only [sum_add_distrib]
    rw [sum_comm (f:=fun i l => A l i*g (θ l-θ i)*v l)]
    simp [v,mul_ite,← two_mul]
  constructor
  -- cosine: the Hessian form at v is at most twice the cosine row sum, term by term (edges
  -- with both ends or neither end at j contribute 0 to the form; the loop at j contributes
  -- 2 A j j >= 0 to the right side), and the form is nonnegative
  · have r : 0 ≤ 2*(∑ l, A j l*cos (θ j-θ l)) := by
      rw [← f]
      apply t.trans
      refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
      rw [hs l i,← neg_sub (θ l),cos_neg]
      by_cases e : i=j <;> by_cases g : l=j <;> simp [v,e,g] <;> try linarith [(ha j j).1]
    linarith
  -- sine: the first-order condition at v is the double sum of A i l sin (theta i - theta l) (v i - v l);
  -- by symmetry of A and oddness of sine it equals the sum `f` of the two ordered terms of each
  -- edge, hence twice the sine row sum at j, and it is 0
  · have r : (0:ℝ) = 2*(∑ l, A j l*sin (θ j-θ l)) := by
      rw [← f,← w]
      refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
      rw [hs l i,← neg_sub (θ l),sin_neg];ring
    linarith

/-- Cap on one cluster (coarse version). For symmetric weights in [0,1], a local minimum `a + u`
with `a` a quarter-turn configuration (`Quarters a`), offsets `|u i| <= 0.005` and row density at
least 0.712, if some oscillator `j` is outside the cluster of `k` (`cos (a j - a k) /= 1`) then
`sameMass a k <= 0.65 * n`: no cluster holds more than 65 percent of the oscillators once there
are two clusters. See `rows` and the header for the idea. -/
theorem big {A : Mat n} {a u : Vec n} (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) (a+u)) (hc : Quarters a)
    (hx : ∀ i, |u i| ≤ 0.005) (hd : Dense A 0.712)
    (k j : Fin n) (diff : cos (a j-a k) ≠ 1) : sameMass a k ≤ 0.65*n := by
  -- d is the angle from the cluster of k to the cluster of j; L t = - cos (t - d) written out
  let d := a j-a k
  let L := fun t => -cos d*cos t - sin d*sin t
  -- first and second order conditions on the row of j: cosine sum >= 0, sine sum = 0
  have rr := rows ha hs h j
  -- the tilted row sum is -cos d times the cosine sum (the sine part vanishes); it is
  -- nonnegative because cos d is 0 or -1 for an oscillator outside the cluster of k
  have lo : 0 ≤ ∑ l, A j l * L ((a+u) j-(a+u) l) := by
    have e : (∑ l, A j l * L ((a+u) j-(a+u) l)) =
        -cos d * (∑ l, A j l*cos ((a+u) j-(a+u) l)) -
         sin d * (∑ l, A j l*sin ((a+u) j-(a+u) l)) := by
      simp only [mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by unfold L;ring
    rw [e,rr.2,mul_zero,sub_zero]
    apply mul_nonneg _ rr.1
    unfold d
    rcases hc j k with e|e|e
    · exact (diff e).elim
    · linarith
    · linarith
  -- termwise upper bound for every row index l, zero weights included:
  -- 2 - 1.99 P (a k - a l) - A j l
  have p (l : Fin n) : A j l * L ((a+u) j-(a+u) l) ≤
      2 - 1.99*P (a k-a l) - A j l := by
    -- L t = - cos (t - d), by the cosine of a difference
    have id (t : ℝ) : L t = -cos (t-d) := by unfold L;rw [cos_sub t d];ring
    rw [id]
    have lp := ha j l
    -- three cases for l relative to k: same cluster, adjacent, opposite
    rcases hc k l with e|e|e
    -- same cluster as k: the angle is u j - u l (up to a multiple of 2 pi), a small angle with
    -- cos >= 0.99, so A j l * L <= -0.99 A j l <= 0.01 - A j l, because 0 <= A j l <= 1
    · obtain ⟨b,hb⟩ := (cos_eq_one_iff _).mp e
      rw [show (a+u) j-(a+u) l-d = (u j-u l)+b*(2*π) by unfold d; simp only [Pi.add_apply]; linarith,
        cos_add_int_mul_two_pi,P,e]
      have z : |u j-u l| ≤ 0.01 := (abs_sub _ _).trans (by linarith [hx j,hx l])
      have m : 0.99 ≤ cos (u j-u l) := by
        nlinarith [sq_abs (u j-u l),abs_nonneg (u j-u l),one_sub_sq_div_two_le_cos (x:=u j-u l)]
      linarith [mul_le_mul_of_nonneg_left m lp.1]
    -- any other cluster: P = 0 and -cos <= 1, so A j l * L <= A j l <= 2 - A j l
    all_goals
      rw [P,e]
      linarith [mul_le_mul_of_nonneg_left (neg_one_le_cos ((a+u) j-(a+u) l-d)) lp.1]
  -- sum the termwise bounds over l and use 0 <= the tilted sum
  have g := lo.trans (sum_le_sum (s:=univ) (fun i _ => p i))
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at g
  change (∑ l, P (a k-a l)) ≤ _
  -- 0 <= 2 n - 1.99 p - (row sum of j) <= 1.288 n - 1.99 p, so p <= 0.6473 n <= 0.65 n
  linarith [hd j, show (0:ℝ) ≤ n by positivity]
