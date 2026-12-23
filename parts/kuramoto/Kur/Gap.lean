import Kur.Flow
import Kur.Row

/-!
Kur.Gap: from the cluster-flux inequality to "the phases on every positive-weight edge agree",
at row density 0.712 and centered offsets up to 0.005, and the same edge conclusion at density
0.692 under population balance.

What is proved.
- `eliminate`: a real-variable inequality. If `N > 0`, `p <= 0.65 N` and
  `p (0.712 N - p) - o (N - p - o) <= 0.0002 N^2`, then
  `1.39 N + 3.36 p - 1.38 o < 2.76 * (0.712 N)`.
- `globalRow` assumes the weight, local-minimum, quarter-turn, offset and density conditions
  of `narrow`. If `a` has at least two occupied clusters, `score A a k < 0` for every `k`.
  The offsets need no centering for this step.
- `narrow`: at a local minimum `a + u` (symmetric weights in [0,1], `a` a quarter-turn
  configuration, offsets with sum 0 and `|u i| <= 0.005`, row density at least 0.712) every edge
  of positive weight joins two oscillators with equal phase: `cos ((a+u) i - (a+u) j) = 1`.
- `balanced`: the same conclusion (with `n > 0`) at density 0.692, if instead every cluster holds at
  most 0.255 n oscillators (`upper`) and every opposite cluster at least 0.245 n (`lower`).

Idea. The row score `score A a k = 1.39 n + 3.36 p - 1.38 o - 2.76 * (row sum of k)` bounds
the Hessian test used by `collapse` (Kur.Square): under its centered, small-offset hypotheses, if
every score is negative then a nonzero offset would make the test negative, so all offsets `u`
are zero. The row sum is at least 0.712 n, so the score is negative as
soon as `eliminate` applies, and its two hypotheses are `big` (Kur.Row: `p <= 0.65 n` once there
are two clusters) and `flux` (Kur.Flow). With `u = 0` the state is exactly a quarter-turn
configuration, and `exactSquare` (Kur.Exact) says that positive weight can only join equal
phases. If there is only one cluster, the offsets are small and the sine condition
`sum A * sin (theta i - theta j) * (u i - u j) = 0` has all terms nonnegative (`t sin t >= 0.999 t^2`
for small `t`, `smallSin` in Kur.Shear), so `u i = u j` along every positive edge. For `balanced`,
`nearSquare` (Kur.Square) uses both population bounds together with `Dense A 0.692` to get
a score at most `-0.00122 n`. This bypasses `eliminate`.

Proof of `eliminate`. Assume the conclusion fails; then `3.36 p - 1.38 o >= 0.57512 N`, so
`o <= d` with `d = 56 p / 23 - 7189 N / 17250`. The function `o -> o (N - p - o)` increases up to
`o = (N - p)/2`, and `d` lies below that point when `p <= 0.3 N`, so
`o (N - p - o) <= d (N - p - d)` (the product `c` in the proof is `(d - o)(N - p - d - o) >= 0`).
The hypothesis then gives `0 <= d (N - p - d) - p (0.712 N - p) + 0.0002 N^2`, a quadratic in `p`
with negative leading coefficient. Completing the square about `p = 551343 N / 1947500` shows its
maximum is strictly negative for `N > 0` (numerically about `-0.0001 N^2`), a contradiction. If
`p > 0.3 N`, the hypothesis alone fails: using `o (N - p - o) <= (N - p)^2 / 4` (the square
`(o - (N-p)/2)^2`), it would need `-1.25 p^2 + 1.212 p N - 0.2502 N^2 <= 0`. This concave quadratic
is positive throughout `[0.3 N, 0.65 N]`: its endpoint values are `0.0009 N^2` and `0.009475 N^2`,
and concavity puts its graph above the line joining them. The product `w` of the two interval
conditions, `(p - 0.3 N)(0.65 N - p) >= 0`, certifies that comparison.

Comparison with the preprints. [LepsveridzeZhang2026], Section 4, p. 9, (14), uses the
vector `i^j (1 + i t)` on the bulk vertices. [OKeeffe2026], Section V, pp. 7-8, Theorem 3
and (11), uses `i^j (1 + l t^2 + i k t)` with `k = 1.377` and describes a check over 6486
boxes. Here `big`, `flux` and `eliminate` give negative row scores for `narrow` in the case
with more than one occupied cluster, and `collapse` uses those scores. This comparison covers
the trial vectors and these proof steps. See Kur.Row, Kur.Shear, Kur.Square and Kur.Sync for
the other comparisons.

References.
[LepsveridzeZhang2026] S. Lepsveridze and S. Zhang, "Graphs with connectivity 3/4 - epsilon are
globally synchronizing", arXiv:2608.20010 v1, 2026 (arXiv preprint).
[OKeeffe2026] K. P. O'Keeffe, "Below 3/4: the critical connectivity of Kuramoto networks is at
most 0.717", arXiv:2611.40684 v1, 2026 (arXiv preprint).
-/
open Real Finset
namespace Kur
set_option maxHeartbeats 1100000
variable {n : ℕ}

/-- Elimination of the cluster sizes. For `N > 0`, a cluster size `p <= 0.65 N`, an opposite-cluster
size `o`, and the flux inequality `p (0.712 N - p) - o (N - p - o) <= 0.0002 N^2`, we have
`1.39 N + 3.36 p - 1.38 o < 2.76 * (0.712 N)`. This says the row score is negative when the row
sum is at least 0.712 N. Why true: for `p <= 0.3 N`, failure of the conclusion gives `o <= d`, and
substituting `d (N - p - d)` for `o (N - p - o)` forces a quadratic in `p` to be nonnegative,
but completing the square makes it strictly negative. For `0.3 N < p <= 0.65 N` the flux
inequality itself is impossible. See the header for the numbers. -/
theorem eliminate {p o N : ℝ} (hn : 0 < N) (hp : p ≤ 0.65*N)
    (ht : p*(0.712*N-p)-o*(N-p-o) ≤ 0.0002*N^2) :
    1.39*N+3.36*p-1.38*o < 2.76*(0.712*N) := by
  -- suppose not: 2.76 * 0.712 N <= 1.39 N + 3.36 p - 1.38 o
  by_contra! h
  have nn := sq_pos_of_pos hn
  by_cases m : p ≤ 0.30*N
  -- case p <= 0.3 N. d is the line forced on o by h; a says o <= d; b says d + o <= N - p, so
  -- both factors of c are nonnegative
  · let d := 56*p/23-7189*N/17250
    have a : o ≤ d := by unfold d; linarith
    have b : 0 ≤ N-p-d-o := by unfold d;linarith
    -- c: (d - o)(N - p - d - o) >= 0, i.e. o (N - p - o) <= d (N - p - d)
    have c := mul_nonneg (sub_nonneg.mpr a) b
    unfold d at c
    -- the flux inequality and c force a quadratic in p to be nonnegative; completing the square
    -- about p = 551343 N / 1947500 (the square below) shows its maximum is strictly negative, which
    -- contradicts N^2 > 0
    linarith [sq_nonneg (p-551343*N/1947500)]
  -- case 0.3 N < p <= 0.65 N: use o (N - p - o) <= (N - p)^2 / 4 (the square (o - (N-p)/2)^2);
  -- the flux inequality then fails for p in this interval, certified by w, the product of
  -- (p - 0.3 N) >= 0 and (0.65 N - p) >= 0, and the two products with N
  · have w := mul_nonneg (sub_nonneg.mpr (le_of_not_ge m)) (sub_nonneg.mpr hp)
    linarith [sq_nonneg (o-(N-p)/2),
      mul_nonneg hn.le (sub_nonneg.mpr (le_of_not_ge m)),
      mul_nonneg hn.le (sub_nonneg.mpr hp)]

/-- Negative row scores. Suppose `a` is a quarter-turn configuration with two oscillators `i`, `j` in
different clusters (`cos (a i - a j) /= 1`), and `a + u` is a local minimum with symmetric weights
in [0,1], `|u i| <= 0.005` and `Dense A 0.712`. Then `score A a k < 0` for every `k`. Why: the
cluster of `k` is not everything, so `big` caps it at 0.65 n; `flux` and `eliminate` then make
`1.39 n + 3.36 p - 1.38 o` strictly smaller than `2.76 * 0.712 n`; since the row sum of `k` is at
least `0.712 n`, subtracting 2.76 times it makes the score negative. This is the hypothesis `hrow` of
`collapse`. -/
theorem globalRow {A : Mat n} {a u : Vec n} (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) (a+u)) (hc : Quarters a)
    (hx : ∀ i, |u i| ≤ 0.005) (hd : Dense A 0.712)
    (nontriv : ∃ i j, cos (a i-a j) ≠ 1) : ∀ k, score A a k < 0 := by
  obtain ⟨i,j,v⟩ := nontriv
  intro k
  -- some oscillator l is outside the cluster of k: if every oscillator were in it, then i and j
  -- would be in the same cluster (their phases differ from a k by multiples of 2 pi), contradiction
  have w : ∃ l, cos (a l-a k) ≠ 1 := by
    by_contra! bad
    obtain ⟨r,hr⟩ := (cos_eq_one_iff _).mp (bad i)
    obtain ⟨s,hs'⟩ := (cos_eq_one_iff _).mp (bad j)
    apply v
    rw [cos_eq_one_iff]
    exact ⟨r-s,by push_cast; linarith⟩
  obtain ⟨l,g⟩ := w
  -- cap on the cluster of k, then the flux inequality, then the elimination
  have p := big ha hs h hc hx hd k l g
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  have z := eliminate (by positivity) p (flux ha hs h hc hx hd k)
  -- the score is that expression minus 2.76 times the row sum, and the row sum is >= 0.712 n
  rw [score_eq]
  linarith [hd k]

/-- Every edge joins equal phases (offsets up to 0.005, density 0.712). Let the weights be symmetric
in [0,1], `a` a quarter-turn configuration, `a + u` a local minimum with `sum u = 0`,
`|u i| <= 0.005` and `Dense A 0.712`. Then `0 < A i j` implies `cos ((a+u) i - (a+u) j) = 1`.
If at least two clusters are occupied, the scores are negative (`globalRow`), so `collapse` gives
`u = 0` and `exactSquare` applies. Otherwise every reference phase difference has cosine 1, and
stationarity in the direction `u` forces `u i = u j` along every positive edge. -/
theorem narrow {A : Mat n} {a u : Vec n} (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) (a+u)) (hc : Quarters a)
    (hu : ∑ i, u i=0) (hx : ∀ i, |u i| ≤ 0.005)
    (hd : Dense A 0.712) : ∀ i j, 0 < A i j → cos ((a+u) i-(a+u) j)=1 := by
  by_cases v : ∃ i j, cos (a i-a j) ≠ 1
  -- at least two occupied clusters: all scores are negative, so all offsets vanish and the state is exactly
  -- a quarter-turn configuration; then no weight joins different clusters (`exactSquare`)
  · have z := collapse ha hs h hc hu hx (globalRow ha hs h hc hx hd v)
    apply exactSquare ha h
    simpa only [Quarters,Pi.add_apply,z,add_zero] using hc
  -- in this branch every reference phase difference has cosine 1
  push_neg at v
  -- so sin ((a+u) i - (a+u) j) = sin (u i - u j), by 2 pi periodicity
  have e (i j : Fin n) : sin ((a+u) i-(a+u) j) = sin (u i-u j) := by
    obtain ⟨r,hr⟩ := (cos_eq_one_iff _).mp (v i j)
    rw [show (a+u) i-(a+u) j = u i-u j+r*(2*π) by simp only [Pi.add_apply];linarith,
        sin_add_int_mul_two_pi]
  -- stationarity in the direction u: sum A i j * sin (u i - u j) * (u i - u j) = 0
  have s := stationary h u
  simp_rw [e] at s
  -- for |t| <= 0.01, t sin t >= 0.999 t^2 >= 0 (small-angle bound)
  have pp (i j : Fin n) := (smallSin (show |u i-u j| ≤ 0.01 by
    linarith [abs_sub (u i) (u j),hx i,hx j])).2.2.1
  -- each summand is nonnegative: A i j >= 0 and t sin t >= 0.999 t^2 >= 0 for t = u i - u j
  have f (i j : Fin n) : 0 ≤ A i j*(sin (u i-u j)*(u i-u j)) := by
    apply mul_nonneg (ha i j).1; linarith [pp i j,sq_nonneg (u i-u j)]
  intro i j hij
  -- a sum of nonnegative terms that is 0 has every term 0
  have s' := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ => f i j))).mp s i (mem_univ _)
  have w := (sum_eq_zero_iff_of_nonneg (fun j _ => f i j)).mp s' j (mem_univ _)
  -- the weight is positive, so sin (u i - u j) * (u i - u j) = 0, and then t^2 <= 0, u i = u j
  have y := (mul_eq_zero.mp w).resolve_left hij.ne'
  have l : u i=u j := by nlinarith [pp i j]
  -- the offsets cancel in the phase difference, which is that of a, with cosine 1
  simp only [Pi.add_apply,l,add_sub_add_right_eq_sub,v]

/-- Every edge joins equal phases, under population balance. Assume `n > 0`, symmetric weights in
[0,1], and a local minimum `a + u` with `a` a quarter-turn configuration, `sum u = 0` and
`|u i| <= 0.005`. For every oscillator assume its own cluster has size at most `0.255 n`
(`upper`) and its opposite cluster size at least `0.245 n` (`lower`), with `Dense A 0.692`.
Then `0 < A i j` implies `cos ((a+u) i - (a+u) j) = 1`. The two population bounds and the
row-density bound make every score negative (`nearSquare`), so `u = 0` and `exactSquare` applies.
Informally, every two rows must share a positive neighbor by density. All phases would then
agree, contradicting `upper` for `n > 0`. This rules out such a minimum. -/
theorem balanced {A : Mat n} {a u : Vec n} (hn : 0 < n) (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) (a+u)) (hc : Quarters a)
    (hu : ∑ i, u i=0) (hx : ∀ i, |u i| ≤ 0.005)
    (upper : ∀ i, sameMass a i ≤ 0.255*n) (lower : ∀ i, 0.245*n ≤ oppMass a i)
    (hd : Dense A 0.692) : ∀ i j, 0 < A i j → cos ((a+u) i-(a+u) j)=1 := by
  -- all offsets vanish
  have z := nearSquare hn ha hs h hc hu hx upper lower hd
  -- so the state is exactly a quarter-turn configuration, and `exactSquare` applies
  apply exactSquare ha h
  simpa only [Quarters,Pi.add_apply,z,add_zero] using hc
