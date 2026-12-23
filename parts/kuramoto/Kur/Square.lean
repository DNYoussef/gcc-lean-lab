import Kur.Edges

/-!
Kur.Square: conditions under which a local minimum `a + u` near a quarter-turn configuration `a`
has zero centered offsets `u`.

What is proved. `Quarters a`: every difference `a i - a j` has cosine 1, 0 or -1. `budget`: for
weights in `[0,1]` (`UnitBox`), symmetric, a local minimum `a + u` of `energy A`, `Quarters a`, offsets
summing to 0 and `|u i| <= 0.005`, we get `0 <= sum_i score A a i * (u i)^2`. `collapse`: if
moreover every row `score` is negative, all `u i` are 0. `score_eq` writes `score` through
`sameMass` and `oppMass`; under `Quarters a` these count the oscillators in the same and in the
opposite phase class as `i`.
`nearSquare`: under the hypotheses of `budget` and `n > 0`, if each `sameMass` is at most `0.255 n`,
each `oppMass` at least `0.245 n` and every row sum at least `0.692 n` (`Dense A 0.692`), then
`u = 0`.

Idea. Kur.Shear gives `0 <= sum A J`. Kur.Edges bounds each edge by
`R (A i j) (cos d) * (u_i^2 + u_j^2) + correction (cos d) u_i u_j`. Summing, the diagonal part is
`2 * sum_i score_i u_i^2` (symmetry of `A`, evenness of `cos`), and the cross terms `correction`
have nonpositive total when `sum u = 0` (`corr`): by `cos^2 = (1 + cos 2x)/2` they become
`0.39 (sum u)^2 - 1.98 S1 - 2.37 S2` with `S1 = sum cos(a_i - a_j) u_i u_j` and
`S2 = sum cos(2 a_i - 2 a_j) u_i u_j`, and each of `S1`, `S2` is a squared modulus (`mode`), hence
nonnegative. So `0 <= sum score_i u_i^2`; negative scores make this impossible unless `u = 0`.

Comparison with the preprint. The test vector adapts [LepsveridzeZhang2026], Section 4,
eq. (14), p. 9. Their bulk vector is `i^j (1 + i t_v)`. In Kur.Shear the real and imaginary
parts `X`, `Y` use `exp(i a) (1 + 1.4 i u)`, changing the linear coefficient from 1 to 1.4.
Both arguments use centered offsets. In the
four-cluster notation T_j (sum of the offsets in cluster `j`, Lemma 7), `S1 = (T_0 - T_2)^2 +
(T_1 - T_3)^2` and, when `sum_j T_j = 0`, `S2 = 4 (T_0 + T_2)^2`. Their cyclic sum
`sum_j T_j T_{j+1} = -(T_0 + T_2)^2` is `-S2/4`, so both arguments use the nonpositivity of a
multiple of the same square. Their Lemma 5 uses the equilibrium equation to cancel the
adjacent-cluster terms linear in the offsets. Their bulk proof treats exceptional vertices and
works asymptotically (small `h`, `eta`, constants `C` left unspecified); the Lean estimate has no
exceptional vertices, real weights and explicit constants. The recorded search did not find the
explicit hypotheses and conclusion of `nearSquare` in the sections consulted. Route verdict:
variant of their method with different hypotheses; confidence low (we read Lemmas 5 to 7 and Proposition 2,
not every step). Kur.FineEdge repeats this file with finer constants.

References.
[LepsveridzeZhang2026] S. Lepsveridze and S. Zhang, "Graphs with connectivity 3/4 - epsilon are
globally synchronizing", arXiv:2608.20010 v1, 2026 (arXiv preprint).
-/
noncomputable section
namespace Kur
open Real Finset
set_option maxHeartbeats 1000000
variable {n : ℕ}
/-- For all `a` and `u`, `sum_i sum_j cos(a i - a j) u i u j` is nonnegative: with
`cos(a i - a j) = cos a_i cos a_j + sin a_i sin a_j` the sum equals
`(sum_i cos a_i u_i)^2 + (sum_i sin a_i u_i)^2`, the squared modulus of `sum_i exp(i a_i) u_i`. -/
theorem mode (a u : Vec n) :
    0 ≤ ∑ i, ∑ j, cos (a i-a j)*u i*u j := by
  -- sum of two squares is nonnegative; expanding the squares as double sums gives the claim
  have h := add_nonneg (sq_nonneg (∑ i, cos (a i)*u i)) (sq_nonneg (∑ i, sin (a i)*u i))
  simp only [sq,sum_mul_sum,← sum_add_distrib] at h
  apply h.trans
  exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [cos_sub]; ring)

/-- If the offsets sum to 0 then the cross terms of the edge bound have nonpositive total:
`sum_i sum_j correction (cos (a i - a j)) (u i) (u j) <= 0`. Proof in the header (`cos^2` identity
and `mode` at the angles `a` and `2a`). -/
theorem corr {a u : Vec n} (hu : ∑ i, u i = 0) :
    ∑ i, ∑ j, correction (cos (a i-a j)) (u i) (u j) ≤ 0 := by
  -- closed form: correction = 2.76 x y - 1.98 c x y - 4.74 c^2 x y, and c^2 = 1/2 + cos(2d)/2 with
  -- d = a i - a j, so the total is 0.39 (sum u)^2 - 1.98 S1 - 2.37 S2, as stated
  have e : ∑ i, ∑ j, correction (cos (a i-a j)) (u i) (u j) =
      0.39*(∑ i, u i)^2 - 1.98*(∑ i, ∑ j, cos (a i-a j)*u i*u j) -
      2.37*(∑ i, ∑ j, cos (2*a i-2*a j)*u i*u j) := by
    rw [sq,sum_mul_sum]
    simp only [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      unfold correction; rw [cos_sq, mul_sub]; ring
  -- sum u = 0 kills the first term; S1 >= 0 and S2 >= 0 by `mode` (at a, and at 2a)
  rw [e,hu]
  linarith [mode a u,mode (fun i => 2*a i) u]

/-- The phases `a i` differ pairwise by multiples of a quarter turn: every `cos(a i - a j)` is
1 (same cluster), 0 (adjacent clusters) or -1 (opposite clusters). -/
def Quarters (a : Vec n) := ∀ i j, cos (a i-a j) = 1 ∨ cos (a i-a j) = 0 ∨ cos (a i-a j) = -1
/-- Row score of oscillator `i`: `sum_j R (A i j) (cos(a i - a j))`. It collects the coefficients
of the first square `(u i)^2` in the edge bounds of its row; the second square `(u j)^2` gives an
equal total after summing over all ordered pairs, when `A` is symmetric and cosine is even (see
`budget`). -/
def score (A : Mat n) (a : Vec n) (i : Fin n) := ∑ j, R (A i j) (cos (a i-a j))

/-- Test budget: for symmetric `A` with weights in `[0,1]`, a local minimum `a + u` of `energy A`,
`Quarters a`, `sum u = 0` and `|u i| <= 0.005`, `0 <= sum_i score A a i * (u i)^2`. -/
theorem budget {A : Mat n} {a u : Vec n} (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) (a+u)) (hc : Quarters a)
    (hu : ∑ i, u i=0) (hx : ∀ i, |u i| ≤ 0.005) :
    0 ≤ ∑ i, score A a i*(u i)^2 := by
  -- Hessian test (`shear`) then the edge bound (`edge`, Kur.Edges) on every pair
  have e := (shear h).trans (sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    edge (ha i j) (hc i j) (hx i) (hx j))
  simp only [mul_add,sum_add_distrib] at e
  -- the u_i^2 part of the edge bounds sums, row by row, to the score-weighted total
  have l : (∑ i, ∑ j, R (A i j) (cos (a i-a j))*u i^2) = ∑ i, score A a i*u i^2 := by
    simp only [score,sum_mul]
  -- the u_j^2 part gives the same total after swapping i and j: A is symmetric and cos is even
  have r : (∑ i, ∑ j, R (A i j) (cos (a i-a j))*u j^2) = ∑ i, score A a i*u i^2 := by
    rw [sum_comm]
    simp only [score,sum_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [hs j i,← neg_sub (a j),cos_neg]
  -- 0 <= 2 * total + cross terms, and the cross terms are nonpositive, so 0 <= 2 * total
  linarith [corr (a:=a) hu]

/-- Collapse: under the hypotheses of `budget` and with every `score A a i < 0`, all offsets are
0. A nonzero offset would make `sum score * u^2` strictly negative, against `budget`. -/
theorem collapse {A : Mat n} {a u : Vec n} (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) (a+u)) (hc : Quarters a)
    (hu : ∑ i, u i=0) (hx : ∀ i, |u i| ≤ 0.005)
    (hrow : ∀ i, score A a i < 0) : ∀ i, u i=0 := by
  have g := budget ha hs h hc hu hx
  intro k
  by_contra hk
  -- each term -(score * u^2) is nonnegative, and the k-th is positive since u k != 0 and the
  -- score is negative; so the sum of the negatives is positive, contradicting `budget`
  have t := sum_pos' (s:=univ) (f:=fun i => -(score A a i*u i^2))
    (fun i _ => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hrow i).le (sq_nonneg _)))
    ⟨k,mem_univ _,neg_pos.mpr (mul_neg_of_neg_of_pos (hrow k) (sq_pos_of_ne_zero hk))⟩
  rw [sum_neg_distrib] at t; linarith

/-- Mass of oscillators in the same cluster as `i`: for quarter-turn differences
`(cos^2 + cos)/2` is 1 at `cos = 1` and 0 at `cos = 0` or `-1`, so the sum counts them. -/
def sameMass (a : Vec n) (i : Fin n) := ∑ j, ((cos (a i-a j))^2+cos (a i-a j))/2
/-- Mass in the opposite cluster: for quarter-turn differences `(cos^2 - cos)/2` is 1 at `cos = -1`
and 0 at `cos = 0` or `1`, so the sum counts the oscillators in the opposite cluster. -/
def oppMass (a : Vec n) (i : Fin n) := ∑ j, ((cos (a i-a j))^2-cos (a i-a j))/2
/-- The score through cluster masses: `1.39 n + 3.36 sameMass - 1.38 oppMass - 2.76 (row sum)`.
Pure algebra for any `a`: `R` is quadratic in `c = cos`, and
`0.99 c^2 + 2.37 c = 3.36 (c^2 + c)/2 - 1.38 (c^2 - c)/2`. -/
theorem score_eq (A : Mat n) (a : Vec n) (i : Fin n) :
    score A a i = 1.39*n + 3.36*sameMass a i - 1.38*oppMass a i - 2.76*∑ j, A i j := by
  -- write the constant 1.39 * n as a sum of n copies of 1.39, then compare term by term
  have e : (1.39:ℝ)*n = ∑ _ : Fin n, (1.39:ℝ) := by simp [mul_comm]
  rw [e]
  simp only [score,sameMass,oppMass,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by unfold R; ring

/-- Near-square collapse. Assume `n > 0` and the hypotheses of `budget`. If every `sameMass` is at
most `0.255 n`, every `oppMass` at least `0.245 n` and every row sum at least `0.692 n`, then
every offset is 0. By `score_eq` each score is at most
`(1.39 + 3.36*0.255 - 1.38*0.245 - 2.76*0.692) n`, about `-0.0012 n`, negative since `n > 0`;
apply `collapse`. -/
theorem nearSquare {A : Mat n} {a u : Vec n} (hn : 0 < n) (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) (a+u)) (hc : Quarters a)
    (hu : ∑ i, u i=0) (hx : ∀ i, |u i| ≤ 0.005)
    (upper : ∀ i, sameMass a i ≤ 0.255*n) (lower : ∀ i, 0.245*n ≤ oppMass a i)
    (hd : Dense A 0.692) : ∀ i, u i=0 := by
  -- every row score is negative: rewrite with `score_eq`; the three row bounds give
  -- score <= -0.00122 n < 0, and linarith finishes since n > 0
  apply collapse ha hs h hc hu hx
  intro i
  rw [score_eq]
  linarith [upper i,lower i,hd i,(show (0:ℝ)<n by positivity)]
