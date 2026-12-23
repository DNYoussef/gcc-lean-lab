import Discovery.Green
import Observations.Contacts

/-! Resistance certificates using only row counts, antipodes, and common
neighbor counts on any 240-point optimal code in dimension eight.

Take 240 unit vectors in R^8 indexed by I, with inner product at most 1/2
for every pair of distinct indices. Up to isometry these are the 240
minimal vectors of E8 divided by sqrt(2) to make them unit vectors.
The proofs do not use this identification. For t = 1/2 (contact) or
t = 0 (orthogonality), let `adj p t` be the
0/1 adjacency matrix of "inner product equals t". The Laplacian of that graph (`Discovery.Green`)
applied to a "kernel" built from four pieces, the identity, the antipodal map, and the adjacency
rows of i and of its antipode, depends on the two vertices only through their inner product.
Its value is determined by the kernel coefficients, the degree, and the common-neighbour counts at
the five possible inner products.
* `adj_sym`, `adj_nn`, `degree`: the adjacency is symmetric, nonnegative, and has row sum equal to
  the number of vectors at inner product t from a given vector (`degree`).
* `hits`, `hits_contact`, `hits_ortho`: the number of common neighbours of i and k depends only on
  their inner product s: 56, 27, 12, 1 (and 0 at s = -1) in the contact graph (`tally`), and
  126 - 72 (1 - s^2), plus 6 when s = 0, in the orthogonality graph (`orthoTally`).
* `delta_eq`: the identity matrix is the adjacency "inner product equals 1".
* `kernel_eval`, `drop_eval`: such a kernel is a function `value` of the inner product, and its
  potential drop between i and k is 2 (value 1 - value (inner product)).
* `lap_eval`: the Laplacian of the kernel at k equals `action` of the inner product, a function of
  the five possible values -1, -1/2, 0, 1/2, 1 only.
To use `Discovery.Green.controls_iff` on these graphs, check that `action` equals 1 - c at inner
product 1 and -c at the other four values (the point-source equation with background c), bound
every drop by `drop_eval`, and exhibit a pair attaining the positive bound.

Idea of the argument. Expand the Laplacian of the kernel as the row sum (the degree) times the
kernel value, minus the sum over neighbours. The antipodal map changes the sign of the inner
product. The external input is the table of common neighbour counts. The diagonal contact count 56 comes
from `optimal_distribution` (1, 56, 126, 56
vectors at inner products -1, -1/2, 0, 1/2). For distinct vertices the contact counts come from
`Observations.Contacts.table`, which uses further moment identities of the optimal code, and the
orthogonality counts come separately from `optimal_common`. The
Laplacian of the kernel is expanded by linearity over its four terms. The two point-mass terms
select single adjacency entries, and the two adjacency-row terms count common neighbours of k with i
and with the antipode of i.

[BannaiSloane1981, Theorem 5 and (6)] gives the tight spherical 7-design,
the four-class association scheme and the shell counts 1, 56, 126, 56, 1
in increasing order of inner product, including the vector itself.
Theorems 7 and 8 give uniqueness. [DelsarteGoethalsSeidel1977, Theorems
7.4 and 7.5] explains how the design equations determine intersection
numbers. Examples 8.4 and 8.5 relate the design to the E8 roots of length
sqrt(2). [Elkies2019, (2)-(4)] computes counts in that root normalization.
[BrowneOCathain2026, Proposition 3.8 and Table 1] gives degree 56 for
the contact graph. Here `hits_contact` and `hits_ortho` use the imported
intersection counts to evaluate the two adjacency products. For example,
two vertices at inner product 0 have 12 common contacts, while a pair at
-1/2 has one. Both pairs are at graph distance two, so the contact graph
fails distance regularity.

References
[BannaiSloane1981] E. Bannai, N. J. A. Sloane, "Uniqueness of Certain Spherical Codes", Canad. J.
  Math. 33 (1981) 437-449, doi:10.4153/CJM-1981-038-7.
  Section 2, Theorems 5, 7 and 8, pp. 439-441. https://neilsloane.com/doc/Me71.pdf
[DelsarteGoethalsSeidel1977] P. Delsarte, J. M. Goethals, J. J. Seidel, "Spherical codes and
  designs", Geom. Dedicata 6 (1977) 363-388, doi:10.1007/BF03187604.
  Theorems 7.4-7.5, pp. 379-380. Examples 8.4-8.5, pp. 382-384.
[Elkies2019] N. D. Elkies, "Math 272y: Rational Lattices and their Theta Functions, October 23:
  Some applications of the 7-design property for E8", Harvard course notes, 2019.
  Equations (2)-(4), pp. 1-2. https://abel.math.harvard.edu/~elkies/E8.pdf
[BrowneOCathain2026] P. J. Browne, P. O Cathain, "Cliques in graphs constructed from Strongly
  Orthogonal Subsets in exceptional root systems", arXiv:2604.02983v1, 2026.
  Proposition 3.8 and Table 1, pp. 6 and 8. https://arxiv.org/pdf/2604.02983v1 -/
noncomputable section
namespace Discovery.Code240
open Finset Synergetics.RationalTrig Synergetics.RationalTrig.Kissing Observations.Contacts
open Discovery.Green
variable {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)

/-- The adjacency "inner product equals t": 1 if p i . p k = t, else 0. -/
def adj (t : ℝ) (i k : I) : ℝ := if p i ⬝ᵥ p k = t then 1 else 0

omit [Fintype I] [DecidableEq I] in
/-- The adjacency is symmetric, because the dot product is. -/
theorem adj_sym (t : ℝ) (i k : I) : adj p t i k = adj p t k i := by
  unfold adj
  rw [dotProduct_comm]

omit [Fintype I] [DecidableEq I] in
/-- The adjacency entries are 0 or 1, hence nonnegative. -/
theorem adj_nn (t : ℝ) (i k : I) : 0 ≤ adj p t i k := by
  unfold adj
  split <;> norm_num

/-- The common-neighbour matrix: hits t i k = sum over l of adj t i l * adj t k l. -/
def hits (t : ℝ) (i k : I) : ℝ := ∑ l, adj p t i l * adj p t k l

omit [DecidableEq I] in
/-- `hits` counts the vectors l with p i . p l = t and p k . p l = t. -/
private theorem hits_count (t : ℝ) (i k : I) :
    hits p t i k = ((univ.filter fun l => p i ⬝ᵥ p l = t ∧ p k ⬝ᵥ p l = t).card : ℝ) := by
  simp only [hits,adj,ite_mul,one_mul,zero_mul,← ite_and,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

omit [DecidableEq I] in
/-- The row sum of the adjacency is the multiplicity of the inner product t at i, that is, the number
of vectors at inner product t from p i. -/
theorem degree (t : ℝ) (i : I) :
    (∑ k, adj p t i k) = (Kissing.multiplicity p i t : ℝ) := by
  simp only [adj,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Kissing.multiplicity]

/-- Common contact counts by inner product x: 56 at x = 1 (i = k, the degree), 27 at 1/2, 12 at 0,
1 at -1/2, and 0 otherwise (in particular at -1). -/
def tally (x : ℝ) : ℝ :=
  if x = 1 then 56 else if x = 1/2 then 27 else if x = 0 then 12 else
    if x = -1/2 then 1 else 0

/-- Common orthogonal-neighbour counts by inner product x: 126 - 72 (1 - x^2), plus 6 when x = 0.
This gives 126 at x = +-1, 72 at +-1/2, and 60 at 0. -/
def orthoTally (x : ℝ) : ℝ :=
  126-72*(1-x^2)+(if x = 0 then 6 else 0)

omit [Fintype I] in
/-- For an optimal code, the identity is the adjacency "inner product equals 1": distinct vectors
have inner product at most 1/2 < 1, and p i . p i = 1. -/
theorem delta_eq (i k : I) (unit : ∀ i, q (p i) = 1)
    (dist : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) : delta i k = adj p 1 i k := by
  -- If i = k both sides are 1; otherwise the inner product is at most 1/2, so not 1, and both are 0.
  by_cases e : i = k
  · subst k
    have a : p i ⬝ᵥ p i = 1 := unit i
    simp [delta,adj,a]
  · have a : p i ⬝ᵥ p k ≠ 1 := by linarith [dist i k e]
    simp [delta,adj,a,e]

include h sep size in
omit [DecidableEq I] in
/-- Common contacts of i and k are counted by `tally` of their inner product. -/
theorem hits_contact (i k : I) : hits p (1/2) i k = tally (p i ⬝ᵥ p k) := by
  rw [hits_count]
  -- If i = k the count is the degree 56 (`optimal_distribution`); otherwise the table from
  -- `Observations.Contacts` gives the four cases of inner product -1, -1/2, 0, 1/2.
  by_cases ne : i = k
  · subst k
    have self : p i ⬝ᵥ p i = 1 := h i
    have e := (optimal_distribution p h sep size i).2.2.2
    simp only [and_self,self,tally,if_true]
    exact_mod_cast e
  change (common p i k : ℝ) = _
  rcases table p h sep size i k ne with a|a|a|a <;> norm_num [a.1,a.2,tally]

include h sep size in
omit [DecidableEq I] in
/-- Common orthogonal neighbours of i and k are counted by `orthoTally` of their inner product. -/
theorem hits_ortho (i k : I) : hits p 0 i k = orthoTally (p i ⬝ᵥ p k) := by
  rw [hits_count]
  exact optimal_common p h sep size i k

/-- Four real coefficients x, y, z, r of a kernel: on the identity, the antipodal map, the adjacency
row of i and the adjacency row of the antipode of i. -/
structure Coeff where
  x : ℝ
  y : ℝ
  z : ℝ
  r : ℝ

/-- The kernel K i k = x delta(i, k) + y delta(opp i, k) + z adj t i k + r adj t (opp i) k. The
evaluation lemmas below assume that opp sends each vector to its antipode. -/
def kernel (t : ℝ) (c : Coeff) (opp : I → I) (i k : I) : ℝ :=
  c.x*delta i k + c.y*delta (opp i) k + c.z*adj p t i k + c.r*adj p t (opp i) k

/-- The same kernel as a function of the inner product s alone (indicator form of the four terms),
using that the antipode of a vector with inner product s has inner product -s. -/
def value (t : ℝ) (c : Coeff) (s : ℝ) : ℝ :=
  c.x*(if s=1 then 1 else 0) + c.y*(if -s=1 then 1 else 0) +
    c.z*(if s=t then 1 else 0) + c.r*(if -s=t then 1 else 0)

/-- The Laplacian of the kernel as a function of the inner product s: d * value s minus the four
neighbour sums. Here d is the degree and count s is the common-neighbour number at inner product s. -/
def action (t d : ℝ) (c : Coeff) (count : ℝ → ℝ) (s : ℝ) : ℝ :=
  d*value t c s -
    (c.x*(if s=t then 1 else 0) + c.y*(if -s=t then 1 else 0) + c.z*count s + c.r*count (-s))

-- From here on opp is an antipodal map: p (opp i) = - p i for all i.
variable (opp : I → I) (neg : ∀ i, p (opp i) = -p i)
include h sep neg

omit [Fintype I] in
/-- The kernel only depends on the inner product: kernel i k = value (p i . p k). -/
theorem kernel_eval (t : ℝ) (c : Coeff) (i k : I) :
    kernel p t c opp i k = value t c (p i ⬝ᵥ p k) := by
  -- Replace the two delta terms by adjacencies at inner product 1, then use p (opp i) = - p i.
  rw [kernel,delta_eq p i k h sep,delta_eq p (opp i) k h sep]
  simp only [adj,neg,neg_dotProduct,value]

omit [Fintype I] in
/-- The potential drop of the kernel is 2 (value 1 - value (p i . p k)): the four terms of
(K i i - K k i) - (K i k - K k k) combine by symmetry of the dot product and p i . p i = 1. -/
theorem drop_eval (t : ℝ) (c : Coeff) (i k : I) :
    drop (kernel p t c opp) i k = 2*(value t c 1-value t c (p i ⬝ᵥ p k)) := by
  -- Each diagonal entry is value 1 (unit vectors), and the dot product is symmetric.
  have unit (a : I) : p a ⬝ᵥ p a = 1 := h a
  simp only [drop,kernel_eval p h sep opp neg,unit,dotProduct_comm (p k) (p i)]
  ring

/-- The Laplacian of the kernel. If every row of adj t sums to d and the common-neighbour count is a
function `count` of the inner product, then (lap (adj t) (kernel i)) k = action t d c count (p i . p k).
Proof: lap f k = d * f k - sum over l of adj k l * f l; the second sum is expanded by linearity over the
four terms of the kernel. -/
theorem lap_eval (t d : ℝ) (c : Coeff) (count : ℝ → ℝ)
    (row : ∀ k, (∑ l, adj p t k l) = d)
    (hit : ∀ i k, hits p t i k = count (p i ⬝ᵥ p k)) (i k : I) :
    lap (adj p t) (kernel p t c opp i) k = action t d c count (p i ⬝ᵥ p k) := by
  -- Pairing the adjacency row of k with a point mass at j gives adj j k (symmetry of adj).
  have u (j : I) : (∑ l, adj p t k l * delta j l) = adj p t j k := by
    simp only [delta,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq]
    exact adj_sym p t k j
  -- Pairing two adjacency rows is a common-neighbour count, a function of the inner product.
  have v (j : I) : (∑ l, adj p t k l * adj p t j l) = count (p j ⬝ᵥ p k) := by
    change hits p t k j = _
    rw [hit,dotProduct_comm]
  have m (r : ℝ) (f : I → ℝ) :
      (∑ l, adj p t k l * (r*f l)) = r*(∑ l, adj p t k l*f l) := by
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  have out : (∑ l, adj p t k l * kernel p t c opp i l) =
      c.x*adj p t i k + c.y*adj p t (opp i) k +
        c.z*count (p i ⬝ᵥ p k) + c.r*count (p (opp i) ⬝ᵥ p k) := by
    simp only [kernel,mul_add,sum_add_distrib]
    rw [m _ (delta i),m _ (delta (opp i)),m _ (adj p t i),m _ (adj p t (opp i)),u,u,v,v]
  -- Assemble lap = d * kernel - neighbour sum, then rewrite everything in the inner product.
  simp only [lap,mul_sub,sum_sub_distrib,← sum_mul,row,out]
  simp only [kernel_eval p h sep opp neg,
    action,adj,neg,neg_dotProduct]

end Discovery.Code240
