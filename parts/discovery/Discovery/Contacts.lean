import Discovery.Levels
import Observations.Contacts

/-! Unknown-gain discrimination of a hidden vertex of an optimal
240-direction code. One positive readout per labelled direction.

What is proved, in plain words. Let p be any family of 240 unit vectors in R^8 whose pairwise
inner products are all at most 1/2 (an optimal kissing configuration; no coordinates, no
classification theorem). Two directions are neighbours when their inner product is exactly 1/2.
Hide one direction i. The readout of direction i is the vector of numbers, one per direction k,
equal to 3 if k is a neighbour of i and 1 otherwise (`response`, built from `Discovery.level`).
Every reading is positive. Another direction j gives a second such vector. An observer sees one
noisy copy (relative error at most eps) of one of the two vectors, up to an unknown positive gain.
The two explanations share a set of at most e erased slots, and each may also ignore its own set
of at most t corrupted slots (`Discovery.Collision`); the equivalent trim test omits at most
e + 2t slots. Write m(i, j) = `common p i j` for the number of common neighbours.
* `pair_iff`: for 0 <= eps < 1, directions i and j collide iff
  `Discovery.distance (56 - m(i, j)) eps <= e + 2t`. With r = 56 - m(i, j), the size of each
  one-sided neighbour difference, the distance is 2r for eps < 2 - sqrt 3, r for
  2 - sqrt 3 <= eps < 1/2, and 0 for eps >= 1/2.
* `all_iff`: for 0 <= eps < 1, no pair of distinct directions collides iff
  `e + 2t < distance 29 eps`. The worst pair is the one with the most common neighbours, m = 27,
  so r = 29; from eps = 1/2 on, every distinct pair has the same zero threshold.
* `quarter`, `third`, `half`: the cases eps = 1/4 (budget threshold 58), eps = 1/3 (29), and at
  eps = 1/2 some pair collides with no faults at all.

Idea of the argument. The table of `Observations.Contacts` says a pair of distinct directions
has inner product -1, -1/2, 0 or 1/2, with 0, 1, 12 or 27 common neighbours respectively. The
two vectors differ only on the symmetric difference of the two neighbour sets, which has r =
56 - m elements on each side (both sets have 56 elements). On one side the ratio of the two
readings is 3, on the other 1/3, and elsewhere 1. `Discovery.three_ratios` decides collisions for
exactly such a three-ratio pair, and `pair_iff` feeds it these sets.
For 0 <= eps < 1, let L = ((1+eps)/(1-eps))^2. Nonempty surviving
ratios fit together when their maximum divided by their minimum is at most L.
For L < 3, at most one class can survive. The ratio-1 class is largest
since 240 - 2r >= 2r. Keeping it and dropping both extremes minimizes
deletions, at cost 2r. For 3 <= L < 9, the two extremes cannot coexist
but one fits with the middle, giving cost r. For L >= 9 all three fit.
The breakpoints in eps are 2 - sqrt 3 and 1/2.

Comparison with the literature. The counts of directions at each inner product with a fixed
one (1, 56, 126, 56, 1) are in [Elkies2019] (equations (2) to (4)) for E8 roots of squared length
2, with inner products 2, 1, 0, -1, -2; scaling the roots to unit length halves the inner products
and keeps the counts. Regularity of degree 56
for the graph joining E8 roots at inner product 1 follows from
[BrowneOCathain2026, Proposition 3.8 and Table 1]. The common-neighbour
table used here is proved in `Observations.Contacts`. The trade-off between
faults e + 2t and a distance is the classical
error-and-erasure arithmetic: a code of minimum distance d corrects e erasures together with t
errors when e + 2t < d, [Blaum2019] (Problem 1.1.3, Section 1.1). The unknown-gain, relative
noise setting and the threshold curve `distance` were not found stated in the sources consulted. No
published proof of `pair_iff` was read, so no route comparison is made.

References
[Elkies2019] N. D. Elkies, "Math 272y: Rational Lattices and their Theta Functions, October 23:
  Some applications of the 7-design property for E8", Harvard course notes, 2019.
  Equations (2)-(4), pp. 1-2. https://abel.math.harvard.edu/~elkies/E8.pdf
[BrowneOCathain2026] P. J. Browne, P. O Cathain, "Cliques in graphs constructed from Strongly
  Orthogonal Subsets in exceptional root systems", arXiv:2604.02983v1, 2026.
  Proposition 3.8 and Table 1, pp. 6 and 8. https://arxiv.org/pdf/2604.02983v1
[Blaum2019] M. Blaum, "A Short Course on Error-Correcting Codes",
  arXiv:1908.09903v1, 2019. Section 1.1, Problem 1.1.3 and its solution,
  PDF pp. 5-6. https://arxiv.org/pdf/1908.09903v1 -/
noncomputable section
open Finset Observations.Contacts
open Synergetics.RationalTrig Synergetics.RationalTrig.Kissing
namespace Discovery.Contacts
variable {I : Type*} [Fintype I] [DecidableEq I]
  (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
  (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
  {ε : ℝ} {e t : ℕ}

/-- The readout of direction i: the reading at direction k is 3 if k is a neighbour of i
(inner product 1/2) and 1 otherwise. -/
def response (i : I) : I → ℝ := level (neighbors p i)

include h sep size

omit [DecidableEq I] in
/-- Every direction has exactly 56 neighbours (the multiplicity of inner product 1/2 in an optimal
code, from `optimal_distribution`). -/
private theorem degree (i : I) : (neighbors p i).card = 56 :=
  (optimal_distribution p h sep size i).2.2.2

/-- The part of the neighbour set of i that is not a neighbour of j has 56 - m(i, j) elements:
the 56 neighbours of i split into the common ones and the rest. -/
private theorem mismatch (i j : I) :
    (neighbors p i \ neighbors p j).card = 56 - common p i j := by
  -- The intersection of the two neighbour sets is the set whose size defines `common`.
  have eq : neighbors p i ∩ neighbors p j =
      univ.filter (fun k => p i ⬝ᵥ p k = 1/2 ∧ p j ⬝ᵥ p k = 1/2) := by
    ext k
    simp [neighbors]
  -- |A \ B| + |A inter B| = |A| = 56, and `omega` solves for |A \ B|.
  have a := card_sdiff_add_card_inter (neighbors p i) (neighbors p j)
  rw [eq,degree p h sep size i] at a
  unfold common
  omega

/-- The entire fault/noise tradeoff follows from the contact intersection table.
It applies to every code satisfying the hypotheses, independently of coordinates.
Statement: for 0 <= eps < 1, directions i and j can be confused (a `Discovery.Collision` of their
readouts, with at most e shared erasures and at most t corruptions per explanation) iff
`distance (56 - m(i, j)) eps <= e + 2t`. -/
theorem pair_iff (he : 0 ≤ ε) (lt : ε < 1) (i j : I) :
    Collision univ (response p i) (response p j) ε e t ↔
      distance (56 - common p i j) ε ≤ e + 2*t := by
  -- A and B are the two neighbour sets; both have 56 elements, so the two one-sided
  -- differences have the same size 56 - m(i, j).
  let A := neighbors p i
  let B := neighbors p j
  have ca : A.card = 56 := degree p h sep size i
  have cb : B.card = 56 := degree p h sep size j
  have cu : (A \ B).card = 56 - common p i j := mismatch p h sep size i j
  have cv : (B \ A).card = 56 - common p i j :=
    (card_sdiff_comm (ca.trans cb.symm)).symm.trans cu
  -- Apply the three-ratio theorem with u = A \ B (ratio 3), v = B \ A (ratio 1/3). The size
  -- hypothesis 4r <= 240 holds since r <= 56, and `omega` checks it from the card of the index set.
  apply three_ratios he lt (fun k => level_pos A k) (fun k => level_pos B k)
    _ _ _ cu cv (by omega)
  -- On A \ B the readings are 3 and 1, ratio 3.
  · intro k hk
    obtain ⟨a,b⟩ := mem_sdiff.mp hk
    norm_num [level,a,b]
  -- On B \ A the readings are 1 and 3, ratio 1/3.
  · intro k hk
    obtain ⟨a,b⟩ := mem_sdiff.mp hk
    norm_num [level,a,b]
  -- Elsewhere k is in both neighbour sets (readings 3 and 3) or in neither (1 and 1): ratio 1.
  · intro k a b
    by_cases ka : k ∈ A
    · have kb : k ∈ B := by_contra fun no => a (mem_sdiff.mpr ⟨ka,no⟩)
      norm_num [level,ka,kb]
    · have kb : k ∉ B := fun yes => b (mem_sdiff.mpr ⟨yes,ka⟩)
      norm_num [level,ka,kb]

omit [DecidableEq I] in
/-- Some pair of distinct directions has exactly 27 common neighbours: take any direction i and
any neighbour j of i; they have inner product 1/2, and in the contact table only the last row has
that inner product, with 27 common neighbours. -/
private theorem contact_pair : ∃ i j, i ≠ j ∧ common p i j = 27 := by
  -- The index set is nonempty (it has 240 elements), so pick a direction i.
  have pos : 0 < Fintype.card I := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp pos
  -- i has 56 > 0 neighbours, so pick a neighbour j.
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (neighbors p i).card by
    rw [degree p h sep size]; norm_num)
  have dot := (mem_filter.mp hj).2
  -- j differs from i, since a unit vector has inner product 1, not 1/2, with itself.
  have ne : i ≠ j := by
    rintro rfl
    have self : p i ⬝ᵥ p i = 1 := h i
    linarith
  refine ⟨i,j,ne,?_⟩
  -- The table lists four cases; three contradict the inner product 1/2, the fourth is the claim.
  rcases table p h sep size i j ne with a|a|a|a
  · linarith [a.1]
  · linarith [a.1]
  · linarith [a.1]
  · exact a.2

/-- Worst pair is attained, including both noise breakpoints. Statement: for 0 <= eps < 1, no two
distinct directions can be confused iff `e + 2t < distance 29 eps`. -/
theorem all_iff (he : 0 ≤ ε) (lt : ε < 1) :
    (∀ i j, i ≠ j → ¬ Collision univ (response p i) (response p j) ε e t) ↔
      e + 2*t < distance 29 ε := by
  constructor
  -- If no pair collides, apply that to the pair with 27 common neighbours (mismatch 29).
  · intro H
    obtain ⟨i,j,ne,a⟩ := contact_pair p h sep size
    have hn := H i j ne
    rw [pair_iff p h sep size he lt,a] at hn
    exact lt_of_not_ge hn
  -- Conversely, every pair has at most 27 common neighbours, so its mismatch is at least 29,
  -- and `distance` does not increase when the mismatch decreases.
  · intro b i j ne
    rw [pair_iff p h sep size he lt]
    -- The table gives m(i, j) <= 27 in all four cases (`omega` reads the number off each case).
    have lim : common p i j ≤ 27 := by
      rcases table p h sep size i j ne with a|a|a|a <;> omega
    -- distance 29 eps <= distance (56 - m) eps: each branch of the definition is monotone in r.
    have le : distance 29 ε ≤ distance (56 - common p i j) ε := by
      unfold distance
      split_ifs <;> omega
    exact not_le.mpr (b.trans_le le)

/-- At eps = 1/4 (the small-noise branch of `Discovery.distance`) all pairs are separated iff
e + 2t < 58, twice the worst mismatch 29. -/
theorem quarter :
    (∀ i j, i ≠ j → ¬ Collision univ (response p i) (response p j) (1/4) e t) ↔
      e + 2*t < 58 := by
  rw [all_iff p h sep size (by norm_num) (by norm_num)]
  norm_num [distance]

/-- At eps = 1/3 (the intermediate branch) all pairs are separated iff e + 2t < 29. -/
theorem third :
    (∀ i j, i ≠ j → ¬ Collision univ (response p i) (response p j) (1/3) e t) ↔
      e + 2*t < 29 := by
  rw [all_iff p h sep size (by norm_num) (by norm_num)]
  norm_num [distance]

/-- At eps = 1/2 the second threshold is reached: some pair of distinct directions can be
confused with no erasure and no corruption at all (e = t = 0). -/
theorem half :
    ∃ i j, i ≠ j ∧ Collision univ (response p i) (response p j) (1/2) 0 0 := by
  obtain ⟨i,j,ne,_⟩ := contact_pair p h sep size
  refine ⟨i,j,ne,?_⟩
  rw [pair_iff p h sep size (by norm_num) (by norm_num)]
  norm_num [distance]
end Discovery.Contacts
