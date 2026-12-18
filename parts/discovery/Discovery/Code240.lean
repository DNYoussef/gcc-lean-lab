import Discovery.Kernels

/-! Sharp entropy constants for the two unit-conductance networks on
an optimal 240-direction code. The Green functions are verified entrywise,
with no enumeration of a particular root system and no spectrum postulate.

Setting. The code is a family p : I -> R^8 of 240 unit vectors (`q (p i) = 1`, the squared
norm) with all inner products at most 1/2 between distinct vectors (the library calls such
a family an optimal code). The normalized E8 roots give an example, but this file never uses
coordinates and never identifies the code with it. It uses only
counting facts proved elsewhere from the three hypotheses (`optimal_angles`: distinct inner
products lie in {-1, -1/2, 0, 1/2}; `optimal_distribution`: how many vectors have each inner
product with a given one; `optimal_antipodal`: every vector has its negative in the code;
`Observations.Contacts.table` and `optimal_common`: how many common neighbours two vectors
have). Two networks live on I: the contact graph (inner product 1/2, 56 neighbours per
vertex) and the orthogonality graph (inner product 0, 126 neighbours). Each undirected edge
has conductance 1; in Lean each ordered pair carries half of it (`weight`).

What is proved, in plain words. Let R be the largest effective resistance between two
vertices, in the sense `Controls`: R is the least r with (h i - h k)^2 <= r E(h) for all
potentials h and all pairs i, k, where E is the energy of the network.
* `contact_control`: for the contact graph, R = 15/406.
* `orthogonal_control`: for the orthogonality graph, R = 107/6720.
* `contact_rate`, `orthogonal_rate`: fix the network and vary the probability law and the
  positive mean-one density, keeping H > 0. Assume that for some rho > 0 the test accepts
  every strictly positive weight vector and every positive density within rho of 1. Over
  accepted pairs with probability weights, mean-one density and positive entropy H, the
  infimum of D/H (dissipation over entropy) is exactly 8/R, namely 3248/15 and 53760/107,
  and no accepted pair attains it. `both_infima` states the two infima for the unrestricted
  case.
* `contact_entropy`: for every probability law mu and positive density u with mean one under
  mu, (3248/15) H <= (1/2) sum over i and neighbours j of (u j - u i)(log u j - log u i), the
  original neighbour-sum form.

Idea of the argument. `certificate` is a checking lemma. A kernel G with
G i k = x [i = k] + y [i = -k] + z [adjacent] + r [-i adjacent k] (four rational
coefficients, `contactC` and `orthoC`) is a Green function if applying the network Laplacian
to each row gives [i = k] - 1/240: write G_i for row i; its Laplacian is 239/240 at i and
-1/240 elsewhere. That equation determines the row up to an additive constant, and the
resistance drop below uses differences of entries, so it does not depend on the constant.
Subtracting rows gives L (G_i - G_k) = e_i - e_k, the equation for one unit of current
entering at i and leaving at k; the resistance is the voltage difference
(G_i - G_k)(i) - (G_i - G_k)(k). Because the kernel is a polynomial in the adjacency
matrix and the antipode, that identity reduces to the row sum, the common-neighbour count
(`hits`) and the five possible inner products 1, -1, -1/2, 0, 1/2, each a rational
identity checked by `norm_num`. Given a Green function, the effective resistance between i
and k is G i i - G i k - G k i + G k k (`drop`), a function of their inner product alone
(`drop_eval`); its largest value is R (`controls_iff`), attained at inner product -1 for
the contact graph and -1/2 for the orthogonality graph. The rate 8/R then follows from
`rate_of_controls`: the scalar bound gives 2 H <= osc(sqrt u)^2 (the binary inequality,
`Discovery.Entropy.binary_strict`), resistance control bounds that squared range by
R E(sqrt u), and 4 E(sqrt u) <= D (`sqrt_bound`); together 8 H <= R D, strict for H > 0.
Sharpness is the content of `Discovery.SharpRate`.

Comparison with the literature. The root counts used here are standard for E8: degree 56
for the graph joining roots of squared norm 2 whose inner product is 1 (inner product 1/2
after scaling to unit length) is Proposition 3.8 and Table 1
of [BrowneOCathain2026], and the counts 126, 56, 1 of roots with inner product 0, 1, 2 with
a fixed root are in equations (2)-(4) of [Elkies2019]. We did not find the effective
resistances 15/406 and 107/6720, or the entropy constants 3248/15 and 53760/107, stated in
the sources consulted; the cited sources give root counts, not these quantities.
No published proof was read, so no route comparison is made; the route here (a Green
function verified entry by entry) avoids computing a spectrum.

References
[BrowneOCathain2026] P. J. Browne, P. O Cathain, "Cliques in graphs constructed from
  Strongly Orthogonal Subsets in exceptional root systems", arXiv:2604.02983 (2026).
[Elkies2019] N. D. Elkies, "Math 272y: Rational Lattices and their Theta Functions, October
  23: Some applications of the 7-design property for E8", course notes, Harvard, 2019. -/
noncomputable section
namespace Discovery.Code240
open Finset Synergetics.RationalTrig Synergetics.RationalTrig.Kissing Observations.Contacts
open Discovery.Green
open Discovery.Entropy (Controls StrictInf Near rates)
open GK GK.EntropyMixing

/-- Coefficients of the Green kernel for the contact graph (inner product 1/2, degree 56):
weights on the diagonal, the antipode, the neighbours and the neighbours of the antipode.
`contact_control` verifies them entry by entry. -/
def contactC : Coeff := ⟨5339/292320,-61/292320,563/1169280,-157/1169280⟩
/-- Coefficients of the Green kernel for the orthogonality graph (inner product 0,
degree 126), in the same four slots. The fourth coefficient is zero: orthogonality gives a
vertex and its antipode the same neighbour set, so the ordinary adjacency term already
covers it. -/
def orthoC : Coeff := ⟨107/13440,1/40320,1/17280,0⟩

variable {I : Type*} [Fintype I]
    (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)

include h sep size

/-- The five values the inner product of two code vectors can take: 1 for equal vectors, and
by `optimal_angles` one of -1, -1/2, 0, 1/2 otherwise. Case analysis on this list closes
every rational identity below. -/
private theorem options (i j : I) :
    p i ⬝ᵥ p j = 1 ∨ p i ⬝ᵥ p j = -1 ∨ p i ⬝ᵥ p j = -1/2 ∨
    p i ⬝ᵥ p j = 0 ∨ p i ⬝ᵥ p j = 1/2 := by
  by_cases ne : i = j
  · subst j; exact .inl (h i)
  · exact .inr (optimal_angles p h sep size i j ne)

/-- The inner products -1 and -1/2 occur: some pair of code vectors has inner product t. The
code is nonempty (240 vectors) and `optimal_distribution` gives a positive count of vectors
with inner product t from any given vector. The contact proof uses a pair with inner
product -1, and the orthogonality proof uses a pair with inner product -1/2. -/
private theorem realize (t : ℝ) (ok : t = -1 ∨ t = -1/2) :
    ∃ i k, p i ⬝ᵥ p k = t := by
  -- Pick any vector i (the index type has 240 elements).
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  -- Its row of the distribution table: how many vectors have each inner product with it.
  have count := optimal_distribution p h sep size i
  have ne : 0 < Kissing.multiplicity p i t := by
    rcases ok with rfl|rfl <;> omega
  -- A positive multiplicity yields an actual vector k with inner product t.
  obtain ⟨k,hk⟩ := card_pos.mp ne
  exact ⟨i,k,(mem_filter.mp hk).2⟩

/-- Checking lemma for the exact resistance diameter. Suppose the kernel built from the
coefficients c satisfies: the adjacency matrix for inner product t has constant row sum d;
its squared-adjacency count `hits` is a function `count` of the inner product; and the
polynomial `action` of those data equals [i = k] - 1/240 for every inner product (`check`).
Assume R > 0. For each pair let s be its inner product; require 2 (value 1 - value s) <= R
for every pair and equality for at least one pair. Then the largest effective resistance is R:
the network controls r exactly when
R <= r. The proof builds the kernel on the antipode map, shows by `lap_eval` that its rows
have Laplacian [i = k] - 1/240, and applies `controls_iff`. -/
private theorem certificate (t d : ℝ) (c : Coeff) (count : ℝ → ℝ)
    (row : ∀ k, (∑ l, adj p t k l) = d)
    (hit : ∀ i k, hits p t i k = count (p i ⬝ᵥ p k))
    (check : ∀ i k, action t d c count (p i ⬝ᵥ p k) = adj p 1 i k - 1/240)
    (R : ℝ) (pos : 0 < R)
    (bound : ∀ i k, 2*(value t c 1-value t c (p i ⬝ᵥ p k)) ≤ R)
    (attain : ∃ i k, 2*(value t c 1-value t c (p i ⬝ᵥ p k)) = R) (r : ℝ) :
    Controls Prod.fst Prod.snd (weight (adj p t)) r ↔ R ≤ r := by
  classical
  -- Every vector has its negative in the code; name the antipode map opp.
  choose opp neg using optimal_antipodal p h sep size
  have ng (i : I) := (neg i).symm
  -- The kernel G has Laplacian [i = k] - 1/240 in each row (first goal), and the resistance
  -- drop of G is bounded by R (second goal) and attains it (third goal), as `controls_iff`
  -- requires.
  apply controls_iff (G := kernel p t c opp) (c := 1/240) (adj_sym p t) (adj_nn p t)
    _ _ _ pos r
  · intro i k
    -- Laplacian of a kernel row: `lap_eval` computes it from the row sum and `hits`, then
    -- `check` and `delta_eq` rewrite it as [i = k] - 1/240.
    rw [lap_eval p h sep opp ng t d c count row hit,check,delta_eq p i k h sep]
  · intro i k
    -- The resistance drop of the kernel equals 2 (value 1 - value s) (`drop_eval`).
    rw [drop_eval p h sep opp ng]
    exact bound i k
  · obtain ⟨i,k,m⟩ := attain
    exact ⟨i,k,(drop_eval p h sep opp ng t c i k).trans m⟩

set_option maxHeartbeats 800000 in
/-- Resistance diameter of the contact graph: (h i - h k)^2 <= r E(h) for all potentials h and
pairs i, k holds exactly when 15/406 <= r. Apply `certificate` with t = 1/2, degree 56,
common-neighbour counts `tally`, the coefficients `contactC`, and R = 15/406. The maximal
drop 2 (x - y) = 15/406 occurs at inner product -1, the antipodal pair. -/
theorem contact_control (r : ℝ) :
    Controls Prod.fst Prod.snd (weight (adj p (1/2))) r ↔ 15/406 ≤ r := by
  -- Four goals remain: the row sum is 56; the Laplacian identity holds for each of the five
  -- inner products; every pair has resistance drop at most 15/406; and an antipodal pair
  -- attains it.
  apply certificate p h sep size (1/2) 56 contactC tally _ (hits_contact p h sep size) _
    (15/406) (by norm_num) _ _ r
  · intro k
    -- Row sum: the number of vectors with inner product 1/2 is 56 (`degree`, distribution table).
    rw [degree,(optimal_distribution p h sep size k).2.2.2]
    norm_num
  · intro i k
    rcases options p h sep size i k with a|a|a|a|a <;>
      norm_num [adj,a,action,value,contactC,tally]
  · intro i k
    rcases options p h sep size i k with a|a|a|a|a <;>
      norm_num [a,value,contactC]
  -- An antipodal pair (inner product -1) exists, and its drop is 2 (x - y) = 15/406.
  · obtain ⟨i,k,eq⟩ := realize p h sep size (-1) (.inl rfl)
    exact ⟨i,k,by norm_num [eq,value,contactC]⟩

set_option maxHeartbeats 800000 in
/-- Resistance diameter of the orthogonality graph: the same statement with threshold
107/6720. Apply `certificate` with t = 0, degree 126, counts `orthoTally`, coefficients
`orthoC`. The maximal drop 2 x = 107/6720 occurs at inner product -1/2 (and 1/2). -/
theorem orthogonal_control (r : ℝ) :
    Controls Prod.fst Prod.snd (weight (adj p 0)) r ↔ 107/6720 ≤ r := by
  -- The four remaining goals: row sum 126, the Laplacian identity, the drop bound 107/6720,
  -- and a pair attaining that bound.
  apply certificate p h sep size 0 126 orthoC orthoTally _ (hits_ortho p h sep size) _
    (107/6720) (by norm_num) _ _ r
  · intro k
    -- Row sum: 126 vectors are orthogonal to a given one.
    rw [degree,(optimal_distribution p h sep size k).2.2.1]
    norm_num
  · intro i k
    rcases options p h sep size i k with a|a|a|a|a <;>
      norm_num [adj,a,action,value,orthoC,orthoTally]
  · intro i k
    rcases options p h sep size i k with a|a|a|a|a <;>
      norm_num [a,value,orthoC]
  -- A pair with inner product -1/2 exists, and its drop is exactly 107/6720.
  · obtain ⟨i,k,eq⟩ := realize p h sep size (-1/2) (.inr rfl)
    exact ⟨i,k,by norm_num [eq,value,orthoC]⟩

/-- The sharp entropy rate on the contact graph. Assume the test accepts every strictly
positive weight vector and every positive density within rho > 0 of 1. Over accepted pairs with
probability weights, mean-one density and positive entropy, the quotients D/H have infimum
exactly 3248/15 = 8/(15/406), and no quotient attains it (`StrictInf`). This is `rate_of_controls` applied to
`contact_control`. -/
theorem contact_rate {test : (I → ℝ) → (I → Pos) → Prop} {ρ : ℝ} (hr : 0 < ρ)
    (incl : ∀ p u, (∀ k, 0 < p k) → Near ρ u → test p u) :
    StrictInf (rates Prod.fst Prod.snd (weight (adj p (1/2))) test) (3248/15) := by
  rw [show (3248:ℝ)/15 = 8/(15/406) by norm_num]
  exact rate_of_controls (adj_nn p _) (by norm_num) (contact_control p h sep size) hr incl

/-- The sharp entropy rate on the orthogonality graph: infimum exactly 53760/107 = 8/(107/6720),
not attained, under the same hypothesis on the test. -/
theorem orthogonal_rate {test : (I → ℝ) → (I → Pos) → Prop} {ρ : ℝ} (hr : 0 < ρ)
    (incl : ∀ p u, (∀ k, 0 < p k) → Near ρ u → test p u) :
    StrictInf (rates Prod.fst Prod.snd (weight (adj p 0)) test) (53760/107) := by
  rw [show (53760:ℝ)/107 = 8/(107/6720) by norm_num]
  exact rate_of_controls (adj_nn p _) (by norm_num) (orthogonal_control p h sep size) hr incl

/-- With no restriction on the test, the infima over all experiments are exactly 3248/15 for the
contact graph and 53760/107 for the orthogonality graph (`StrictInf.infimum`). -/
theorem both_infima :
    sInf (rates Prod.fst Prod.snd (weight (adj p (1/2))) (fun _ _ => True)) = 3248/15 ∧
    sInf (rates Prod.fst Prod.snd (weight (adj p 0)) (fun _ _ => True)) = 53760/107 :=
  ⟨(contact_rate p h sep size one_pos (fun _ _ _ _ => trivial)).infimum,
   (orthogonal_rate p h sep size one_pos (fun _ _ _ _ => trivial)).infimum⟩

/-- Original neighbor-sum convention. Both orientations are divided by two.
For every probability law mu and positive density u of mean 1 under mu (`Normalized`):
(3248/15) * entropy <= (1/2) sum over i and over neighbours j of i of
(u j - u i) (log u j - log u i). The factor 1/2 is because each undirected edge is counted
once from each end. -/
theorem contact_entropy (μ : I → ℝ) (u : I → Pos) (hn : Normalized univ μ u) :
    3248/15 * entropy univ μ u ≤
      (∑ i, ∑ j ∈ neighbors p i, ((u j).val - (u i).val) *
        (Real.log (u j).val - Real.log (u i).val)) / 2 := by
  -- The control constant 15/406 is certified (take r = 15/406 in `contact_control`).
  have cert := (contact_control p h sep size _).mpr le_rfl
  -- `uniform_upper`: 8 H <= R D, i.e. (3248/15) H <= D, for the weighted network.
  have up := (Discovery.Entropy.uniform_upper (weight_nn (adj_nn p (1/2)))
    (by norm_num) cert hn).1
  -- D for the weighted ordered-pair network equals the neighbour sum divided by 2: unfold the
  -- sums over ordered pairs, keep the pairs with inner product 1/2, and the weight 1/2 is the
  -- division by two.
  have id : Discovery.Entropy.prod Prod.fst Prod.snd (weight (adj p (1/2))) u =
      (∑ i, ∑ j ∈ neighbors p i, ((u j).val - (u i).val) *
        (Real.log (u j).val - Real.log (u i).val)) / 2 := by
    rw [Discovery.Entropy.prod,Fintype.sum_prod_type,sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [neighbors,sum_filter,sum_div]
    refine sum_congr rfl fun j _ => ?_
    simp only [weight,adj]
    split <;> ring
  -- Replace the neighbour sum by D and finish with the bound from `uniform_upper`.
  rw [← id]
  linarith only [up]
end Discovery.Code240
