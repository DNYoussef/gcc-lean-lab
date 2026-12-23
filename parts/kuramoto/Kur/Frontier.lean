import Kur.Sync
import Kur.Fine
import Kur.Log

/-!
Kur.Frontier: three conditional synchronization theorems and a summary of what they leave open.

What is proved. `sync708`, `sync692` and `sync686` say that a local minimum of the energy is
synchronized (`Sync`: all phase differences are multiples of `2 pi`), under conditions on the
weights and on how close the state is to a quarter-turn configuration `a`, that is, a phase vector
all of whose differences have cosine 1, 0 or -1. `remaining` combines `sync708` with `sync712`
(Kur.Sync). Throughout, `A` has symmetric weights in [0,1] (`UnitBox`) and `Dense A mu` means every
row sum is at least `mu * n`.
- `sync708`: density 0.708 and `Around theta 0.00005`: there are quarter-turn reference phases `a`
  and offsets `u` with `theta = a + u`, `sum_i u i = 0` and `|u i| <= 0.00005`.
- `sync692`: `n > 0`, `theta = a + u`, `sum_i u i = 0`, `|u i| <= 0.005`, row density at least
  0.692, and for every oscillator its own cluster has size at most 0.255 n (`upper`) and its
  opposite cluster has size at least 0.245 n (`lower`). Informally this excludes such minima.
  Synchrony in the box forces `sameMass = n`, contradicting `upper` for `n > 0`.
- `sync686` has the same hypotheses with offset bound 0.00005 and row density at least 0.686.
  The same contradiction with `upper` excludes these balanced local minima too.
- `remaining`: what is still possible for a local minimum that is not synchronized at density
  at least 0.708: it is outside the 0.00005 box (and outside the 0.005 box when the density is at
  least 0.712), and for every grid labelling with `q >= 2`, `q /= 4` the density is bounded as in
  `exclusion` (Kur.Exclude).
- `dense_mono`: a graph with row sums at least `mu * n` also has them at least `r * n` for `r <= mu`.

Idea. In each theorem, an earlier file shows that every edge of positive weight joins oscillators
with equal phase (`Fine.narrow` for `sync708`, `balanced` for `sync692`, `Fine.balanced` for
`sync686`; the first is the 0.00005-box version of Kur.Gap's `narrow`). Then `common` (Kur.Sync)
finishes: each row has more than n/2 positive entries (its sum exceeds n/2 and each entry is at
most 1), so any two row supports share an index, possibly one of the two oscillators, through
which their phases agree modulo `2 pi`.

Comparison with the preprints. Theorem 1 of [OKeeffe2026] gives the global static bound
at augmented connectivity 0.717 for simple graphs. Its Theorem 3 (p. 7) treats a near-square
region defined by the fourth harmonic. The weighted theorems here assume explicit offset
bounds. The two lower density cutoffs also require population balance.

[OKeeffeBeyond2026], Theorem 1 and (3)-(5), p. 2, reports the interval
0.6929077... <= mu_c <= 0.717 for simple graphs. The lower bound comes from strictly stable
nonsynchronous states on arbitrarily large graphs. The following population comparison is
informal. In the small-splitting limit of S7(s) (Section III.A, pp. 4-5, Table II), the two
halves Am and Ap of corner A each have mass fraction `a = 1/(7+q)`. The same holds for B
and C. At `q` approaching `q* = 0.6505691669...`, one split corner therefore has fraction
`2a = 0.261418...` and W has `1 - 6a = 0.215744...`.

For sufficiently small splitting the phases of Am and Ap are separated by `2s`, tending
to zero. Any assignment to distinct reference corners would require a circular distance of
at least `pi/2 - 0.01`, even in the wider box. Thus they must share a reference corner in
either admissible box. Their combined fraction already exceeds 0.255 near the limit, so
`upper` fails. This comparison concerns the limiting family. The Lean statements leave the
reported interval unchanged.

References.
[OKeeffeBeyond2026] K. P. O'Keeffe, "Beyond 11/16: dense Kuramoto networks that resist synchrony",
arXiv:2610.21271, 2026 (arXiv preprint).
[OKeeffe2026] K. P. O'Keeffe, "Below 3/4: the critical connectivity of Kuramoto networks is at
most 0.717", arXiv:2611.40684, 2026 (arXiv preprint).
-/
namespace Kur
open Real Finset
variable {n q : ℕ}
/-- Synchronization at density 0.708. For symmetric weights in [0,1], a local minimum `theta` of the
energy, row sums at least `0.708 n`, and `Around theta 0.00005` (a decomposition `theta = a + u` into a
quarter-turn configuration and
centered offsets of size at most 0.00005), `theta` is synchronized. Proof: unpack the
decomposition `theta = a + u`, apply `Fine.narrow` (every positive edge joins equal phases) and then
`common`, which needs density above 1/2. -/
theorem sync708 {A : Mat n} {θ : Vec n} (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) θ) (hc : Around θ 0.00005) (hd : Dense A 0.708) : Sync θ := by
  obtain ⟨a,u,rfl,c,z,w⟩ := hc
  exact common ha hd (by norm_num) (Fine.narrow ha hs h c z w hd)

/-- Synchronization at density 0.692 under population balance. Symmetric weights in [0,1], a local
minimum `a + u` with `a` a quarter-turn configuration, `sum u = 0`, `|u i| <= 0.005`, every cluster
of size at most `0.255 n` (`upper`), every opposite cluster of size at least `0.245 n` (`lower`),
`n > 0` and `Dense A 0.692` imply `Sync (a+u)` by `balanced` and `common`. Informally this rules
out such a minimum. Under synchrony each reference difference is within 0.01 of a full-turn
multiple. Its cosine is positive, hence 1 by `Quarters`. Then `sameMass` is `n`, contradicting
`upper` for `n > 0`. -/
theorem sync692 {A : Mat n} {a u : Vec n} (hn : 0 < n) (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) (a+u)) (hc : Quarters a)
    (hu : ∑ i, u i=0) (hx : ∀ i, |u i| ≤ 0.005)
    (upper : ∀ i, sameMass a i ≤ 0.255*n) (lower : ∀ i, 0.245*n ≤ oppMass a i)
    (hd : Dense A 0.692) : Sync (a+u) :=
  common ha hd (by norm_num) (balanced hn ha hs h hc hu hx upper lower hd)

/-- Synchronization at density 0.686 under population balance, with smaller offsets. As `sync692`,
but `|u i| <= 0.00005` and `Dense A 0.686`. The conclusion is again `Sync (a+u)`, now by
`Fine.balanced` and `common`. Informally, reference differences would be within 0.0001 of
full-turn multiples. Again `Quarters` forces `sameMass = n`, contradicting `upper` for
`n > 0` and excluding such a minimum. -/
theorem sync686 {A : Mat n} {a u : Vec n} (hn : 0 < n) (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) (a+u)) (hc : Quarters a)
    (hu : ∑ i, u i=0) (hx : ∀ i, |u i| ≤ 0.00005)
    (upper : ∀ i, sameMass a i ≤ 0.255*n) (lower : ∀ i, 0.245*n ≤ oppMass a i)
    (hd : Dense A 0.686) : Sync (a+u) :=
  common ha hd (by norm_num) (Fine.balanced hn ha hs h hc hu hx upper lower hd)

/-- Density is monotone: if every row sum is at least `mu * n` and `r <= mu`, every row sum is at
least `r * n` (since `n >= 0`). A theorem requiring density `r` applies whenever the available
density guarantee is at least `r`. -/
theorem dense_mono {A : Mat n} {μ r : ℝ} (h : Dense A μ) (le : r ≤ μ) : Dense A r :=
  fun i => (mul_le_mul_of_nonneg_right le (by positivity)).trans (h i)

/-- What remains for a non-synchronized local minimum. Take symmetric weights in [0,1], `n > 0`, a
local minimum `theta` with row sums at least `mu * n`, `mu >= 0.708`, and `theta` not synchronized.
Then (1) `theta` is not within `Around theta 0.00005`; (2) if `mu >= 0.712`, it is not within
`Around theta 0.005`; (3) for every `q >= 2`, `q /= 4`, labelling `z` of the oscillators by `q` grid
points and rotation `o`, `mu - 0.683877 < (imbalance z / n)^2 + 24 * (cost theta z o / n)`. Parts
(1) and (2) are the contrapositives of `sync708` and `sync712` (Kur.Sync), using `dense_mono` to obtain the
required row-sum lower bound at 0.708 or 0.712; (3) is `exclusion` with 0.683877 moved to the left.
Here `imbalance z` sums the absolute deviations of the label counts from `n/q`, and `cost theta z o`
sums the chord distances from each phase to its rotated grid point. -/
theorem remaining {A : Mat n} {θ : Vec n} {μ : ℝ} (hn : 0 < n)
    (ha : UnitBox A) (hs : ∀ i j, A i j=A j i)
    (h : IsLocalMin (energy A) θ) (hd : Dense A μ) (hm : 0.708 ≤ μ) (ns : ¬Sync θ) :
    (¬ Around θ 0.00005) ∧ (0.712 ≤ μ → ¬ Around θ 0.005) ∧
    ∀ q : ℕ, 2 ≤ q → q ≠ 4 → ∀ (z : Fin n → Fin q) (o : ℝ),
      μ - 0.683877 < (imbalance z / n)^2 + 24*(cost θ z o / n) := by
  -- (1) and (2): if the state were inside a box, the matching theorem would synchronize it
  refine ⟨fun a => ns (sync708 ha hs h a (dense_mono hd hm)),
    fun hh a => ns (sync712 ha hs h a (dense_mono hd hh)),?_⟩
  -- (3): `exclusion` bounds mu for any grid labelling; move 0.683877 to the left
  intro q hq ne z o
  linarith [exclusion hn ha hd h z o hq ne]
end Kur
