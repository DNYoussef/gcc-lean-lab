import Bridge.Probes
import Observations.Contacts
import Observations.Noise
import Discovery.Kernels

/-!
Geometry: reading the labelled Gram matrix of 240 unit vectors from soft-maximum probes.

What this file proves, in plain words. Let `p` be a family of 240 unit vectors in R^8 whose
distinct members have inner product at most 1/2. Each vector has exactly 56 "contacts"
(vectors at inner product 1/2; `optimal_distribution`). Apply the probe `interaction` of
`Bridge.Probes` to the contact sets with strengths `56*t` and `56*(t^2-1)`, for any `t > 1`.
The result for the pair `(i, j)` is `common p i j * log t`, where `common p i j` is the
number of vectors in contact with both (`contact_score`). For distinct vectors this number
is 0, 1, 12, 27 when the inner product is -1, -1/2, 0, 1/2 (`table` in
`Observations.Contacts`). Hence, for two pairs whose endpoints are distinct within each
pair, equal scores are equivalent to equal inner products (`recover_gram`), and also to the
existence of an inner-product-preserving permutation of the 240 indices carrying the first
ordered pair to the second (`recover_orbit`). A probe built from orthogonality instead of
contact gives the same value for inner products -1/2 and +1/2 (`orth_score`, `same_orth`),
so it cannot recover the sign.

Idea of the argument. All contact sets have size 56, so `programmed` applies with `d = 56`
and gives (rows holding both `i` and `j`) times `log t`. Row `k` holds `i` exactly when
`p i . p k = 1/2`, so that count is `common p i j` (`shared_contact`). Since `log t > 0` it
can be cancelled, and the table of counts is inverted to inner products.

Route compared with the literature. That every root of the 240-root system has 56 roots at inner
product 1/2 (after scaling to unit length) is classical. [Elkies2019] solves for the numbers of
roots at inner products 0, 1, 2 with a fixed root of squared length 2 and gets 126, 56, 1
(equations (2) to (4)); dividing the roots by `sqrt 2` gives inner products 0, 1/2, 1. The
common-contact counts 27, 12, 1, 0 used here are proved in `Observations.Contacts.table`. The 27
is classical. At a root x, seen as a vertex of the 4_21 polytope, the vertices of the 3_21 vertex
figure correspond to the 56 contacts of x [Wikipedia421]. The two-dimensional faces of 4_21 are
triangles, so two vertices of the figure are joined exactly when their roots are in contact. The
vertices and edges of 3_21 form the Gosset graph, in which every vertex has degree 27
[MathWorldGosset], so a contact y of x has 27 common contacts with x. We did not find 12, 1 and 0
stated in the sources consulted, nor the use of a log-sum-exp second difference to read the
counts. We read no published proof of either, so the route is not compared.

References.
[Elkies2019] N. D. Elkies, "Math 272y: Rational Lattices and their Theta Functions, October
23: Some applications of the 7-design property for E8", Harvard course notes, 2019 (year
taken from the course page address; the section containing equations (2) to (4) was read).
[Wikipedia421] "4_21 polytope" and "3_21 polytope", Wikipedia (Properties sections read): vertices
are the E8 roots, vertex figure 3_21, and the 1-skeleton of 3_21 is the Gosset graph.
[MathWorldGosset] E. W. Weisstein, "Gosset Graph", MathWorld (56 vertices, degree 27).
-/
noncomputable section
namespace Bridge.Geometry
open Probes Observations.Contacts Synergetics.RationalTrig
  Synergetics.RationalTrig.Kissing Finset Real

variable {I : Type*} [Fintype I] [DecidableEq I] (p : I → Fin 8 → ℝ)
  (unit : ∀ i, q (p i) = 1) (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2)
  (size : Fintype.card I = 240)

/-- The number of contact sets `neighbors p k` that contain both `i` and `j` equals
`common p i j`, the number of vectors in contact with both. Both are the size of the set of
`k` with `p k . p i = 1/2` and `p k . p j = 1/2`; the dot product is symmetric. -/
theorem shared_contact (i j : I) : shared (neighbors p) i j = common p i j := by
  unfold shared common
  congr 1
  -- `i` lies in the contact set of `k` iff `p k . p i = 1/2`; commute the dot products to match
  ext k
  simp [neighbors, dotProduct_comm (p k) (p i), dotProduct_comm (p k) (p j)]

/-- The probe score of the pair `(i, j)` at level `t`: the interaction of the contact sets with
strengths `56*t` and `56*(t^2-1)`. The constants are chosen for an admissible family of 240 vectors,
where `optimal_distribution` gives every index exactly 56 contacts. -/
def score (i j : I) (t : ℝ) :=
  interaction (neighbors p) i j (56*t) (56*(t^2-1))

include unit sep size

/-- For `t > 1`, `score p i j t = common p i j * log t` (hypotheses: `p` has 240 unit vectors in R^8
with inner product at most 1/2 between distinct vectors). Every contact set has 56 elements
(`optimal_distribution`), so `programmed` gives (number of contact sets holding `i` and `j`) times
`log t`, and that number is `common p i j` by `shared_contact`. -/
theorem contact_score (i j : I) {t : ℝ} (ht : 1 < t) :
    score p i j t = (common p i j : ℝ)*log t := by
  -- apply the programmed probe with row size 56, supplied by `optimal_distribution`
  have z := programmed (neighbors p) (d := 56) (by decide)
    (fun r => (optimal_distribution p unit sep size r).2.2.2) i j ht
  rw [shared_contact] at z
  norm_num at z
  exact z

/-- For distinct `a, b` and distinct `c, d` and `t > 1`, the pairs have equal scores iff they have equal
inner products. The scores are `common * log t`, and `log t > 0` can be cancelled, so equal scores
mean equal counts. `remaining` identifies each count with `degree54`, and `recover` equates equality
of those deletion counts with equality of the inner products. -/
theorem recover_gram (a b c d : I) (ab : a ≠ b) (cd : c ≠ d) {t : ℝ} (ht : 1 < t) :
    score p a b t = score p c d t ↔ p a ⬝ᵥ p b = p c ⬝ᵥ p d := by
  have cancel (x y : ℝ) : x * log t = y * log t ↔ x = y :=
    ⟨fun e => mul_right_cancel₀ (Real.log_pos ht).ne' e, fun e => by rw [e]⟩
  -- replace both scores by count times `log t`, cancel, and compare the natural-number counts.
  -- By `remaining`, `common` equals `degree54`: deleting two distinct indices lowers the degree of a
  -- surviving vertex from 56 to 54 exactly when both were its contacts; `recover` ties `degree54` to
  -- the inner product
  rw [contact_score p unit sep size a b ht, contact_score p unit sep size c d ht,
    cancel, Nat.cast_inj,
    ← remaining p unit sep size a b ab, ← remaining p unit sep size c d cd]
  exact recover p unit sep size a b c d ab cd

/-- For distinct `a, b` and distinct `c, d` and `t > 1`, the pairs have equal scores iff some
permutation of the 240 indices preserves every inner product and sends `a` to `c` and `b` to
`d`. It follows from `recover_gram` and `optimal_pair_orbits`, which says pairs of equal
inner product lie in one orbit of the symmetry group of the family. -/
theorem recover_orbit (a b c d : I) (ab : a ≠ b) (cd : c ≠ d) {t : ℝ} (ht : 1 < t) :
    score p a b t = score p c d t ↔
    ∃ f : Equiv.Perm I, f a = c ∧ f b = d ∧ ∀ x y, p (f x) ⬝ᵥ p (f y) = p x ⬝ᵥ p y := by
  rw [recover_gram p unit sep size a b c d ab cd ht]
  exact optimal_pair_orbits p unit sep size a b c d

/-- The orthogonality set of `i`: the vectors `j` with `p i . p j = 0`. A probe built on
it loses the sign of the inner product (see `same_orth`). -/
def orth (i : I) := univ.filter fun j => p i ⬝ᵥ p j = 0

/-- For an admissible family of 240 vectors and `t > 1`, the orthogonality sets have size 126
(`optimal_distribution`). With strengths `126*t` and `126*(t^2-1)` the interaction of the pair `(i,
j)` is `orthoTally (p i . p j) * log t`. Here `orthoTally x = 126 - 72 (1 - x^2)`, plus 6 if `x =
0`, is the number of vectors orthogonal to both `i` and `j` (`hits_ortho`); for `x` not 0 it depends
on `x` only through `x^2`. -/
theorem orth_score (i j : I) {t : ℝ} (ht : 1 < t) :
    interaction (orth p) i j (126*t) (126*(t^2-1)) =
    Discovery.Code240.orthoTally (p i ⬝ᵥ p j)*log t := by
  -- apply the programmed probe with row size 126
  have z := programmed (orth p) (d := 126) (by decide)
    (fun r => (optimal_distribution p unit sep size r).2.2.1) i j ht
  norm_num at z
  -- rewrite the interaction using `z` and the tally using `hits_ortho` in reverse; both sides now
  -- multiply `log t`, and it remains to equate the shared-row count with the sum of products of the
  -- two
  -- orthogonality indicators
  rw [z, ← Discovery.Code240.hits_ortho p unit sep size i j]
  -- the number of orthogonality sets holding both `i` and `j` is the number of `k` orthogonal to both
  have e : shared (orth p) i j =
      (univ.filter fun k => p i ⬝ᵥ p k = 0 ∧ p j ⬝ᵥ p k = 0).card := by
    unfold shared
    congr 1
    ext k
    simp [orth, dotProduct_comm (p k) (p i), dotProduct_comm (p k) (p j)]
  -- each product of indicators is 1 exactly when both dot products are 0, so the indicator sum is
  -- the size of the filtered set, which is the shared-row count
  simp only [e, Discovery.Code240.hits, Discovery.Code240.adj, ite_mul, one_mul, zero_mul,
    ← ite_and, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

/-- If `p i . p j = -1/2` and `p i . p k = 1/2`, then for `t > 1` the orthogonality probes of `(i, j)`
and `(i, k)` agree while the contact scores differ. Both inner products have square 1/4, so the
tally is 72 in both cases, whereas the contact scores differ by `recover_gram`. So orthogonality
cannot tell inner product -1/2 from +1/2. -/
theorem same_orth (i j k : I) (neg : p i ⬝ᵥ p j = -(1/2)) (pos : p i ⬝ᵥ p k = 1/2)
    {t : ℝ} (ht : 1 < t) :
    interaction (orth p) i j (126*t) (126*(t^2-1)) =
    interaction (orth p) i k (126*t) (126*(t^2-1)) ∧ score p i j t ≠ score p i k t := by
  constructor
  -- use `orth_score`: the tallies at -1/2 and 1/2 are both 72
  · rw [orth_score p unit sep size i j ht, orth_score p unit sep size i k ht]
    norm_num [Discovery.Code240.orthoTally,neg,pos]
  -- for the contact scores, `recover_gram` says they are equal iff the inner products are equal; the
  -- side conditions `i != j` and `i != k` hold because the given inner products are -1/2 and 1/2,
  -- while
  -- `p i . p i = 1`; the two inner products differ, so the scores differ
  · have d : p i ⬝ᵥ p i = 1 := unit i
    rw [Ne, recover_gram p unit sep size i j i k
      (by rintro rfl; linarith) (by rintro rfl; linarith) ht]
    linarith

end Bridge.Geometry
