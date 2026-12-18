import Discovery.Heat
import Discovery.SharpRate

/-! Exact comparison between the library's recursive form and an edge list.
There are three edges per cell and the conductance is (5/3)^n.

What is proved, in plain words. The gasket files define energy and dissipation by recursion over
cells (`GK.EntropyMixing.levelSum`, `graphEnergy`, `dissipation`). The abstract entropy theorems of
`Discovery.Entropy` are stated for a network given by an edge list: a finite set of edges, a source
and a target vertex for each edge, and a weight (conductance) for each edge. This file shows that
the two descriptions agree exactly on the level-n edge list. These identities use the ambient
vertex type `Vertex`. To apply a theorem that needs a finite vertex type, use the vertices present
at level n, show that every listed endpoint belongs to that set, and check any connectivity
hypothesis of the theorem.
* `sum_cells`: summing a function over the 3^n cells of level n is the recursive `levelSum`.
* `Edge`, `src`, `dst`, `weight`: the edges of the level-n graph are the pairs (cell, i) with
  i in {0, 1, 2}, running from corner a to b, b to c and c to a of the cell, each with conductance
  (5/3)^n.
* `energy_eq`: the abstract energy of any field h on this network is `graphEnergy h n`.
* `prod_eq`: the abstract dissipation of a positive density u is `dissipation u n`.

Idea of the argument. Both sides are sums over cells of three edge terms. Rewrite the sum over
edges as a sum over cells and then over the three edges of each cell (`Fintype.sum_prod_type` and
`Fin.sum_univ_three`), and unfold the definitions of the three terms.

Comparison with the literature. The conductance (5/3)^n per level-n edge is the standard
renormalization of the gasket energy with factor r = 3/5 per level: [CucuringuStrichartz2008]
(page 320, "all r_i = 3/5" for the standard energy form). The rest is bookkeeping between two
presentations in this library and has no counterpart that we looked for.

References
[CucuringuStrichartz2008] M. Cucuringu, R. S. Strichartz, "Infinitesimal resistance metrics on
  Sierpinski gasket type fractals", Analysis 28 (2008) 319-331, doi:10.1524/anly.2008.0917. -/
noncomputable section
namespace Discovery.Gasket
open Finset Real GK GK.Gasket GK.EntropyMixing
open Discovery.Entropy (prod)

/-- Summing a function f over the 3^n cells of level n (`cells n`) equals the recursive
`levelSum f n .root`, which adds the three children at each step. Induction on n, generalizing f:
`cells (n+1)` is the union of the images of `cells n` under the three child maps, the three images
are pairwise disjoint (different last letter of the address), and each child map is injective, so
the sum splits into three sums over `cells n`, to which the induction hypothesis applies. -/
theorem sum_cells (f : Cell → ℝ) (n : ℕ) :
    (∑ w ∈ cells n, f w) = levelSum f n .root := by
  induction n generalizing f with
  | zero => simp [cells,levelSum]
  | succ n ih =>
    -- Images of the first and the second child map are disjoint, since the two kinds of
    -- address end in different letters.
    have ab : Disjoint ((cells n).image Cell.first) ((cells n).image Cell.second) := by
      rw [disjoint_left]
      intro w hw hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hw
      simp at hy
    -- The union of the first two images is disjoint from the third.
    have abc : Disjoint ((cells n).image Cell.first ∪ (cells n).image Cell.second)
        ((cells n).image Cell.third) := by
      rw [disjoint_left]
      intro w hw hv
      obtain ⟨x,_,rfl⟩ := mem_image.mp hv
      simp at hw
    -- Split the union, undo the images (the child maps are injective), regroup the three sums
    -- into one sum over cells n of f(first w) + f(second w) + f(third w), and use `levelSum_next`
    -- with the induction hypothesis for that new function.
    rw [cells,sum_union abc,sum_union ab,
      sum_image (fun _ _ _ _ h => Cell.first.inj h),
      sum_image (fun _ _ _ _ h => Cell.second.inj h),
      sum_image (fun _ _ _ _ h => Cell.third.inj h),
      ← sum_add_distrib,← sum_add_distrib,levelSum_next,ih]

/-- The edges of the level-n graph: a cell of level n together with an index in {0, 1, 2}. -/
abbrev Edge (n : ℕ) := ↥(cells n) × Fin 3

/-- The source of an edge: index 0 starts at corner a of its cell, index 1 at corner b, index 2
at corner c. -/
def src (n : ℕ) (e : Edge n) : Vertex :=
  if e.2 = 0 then (vertices e.1.val).a else
    if e.2 = 1 then (vertices e.1.val).b else (vertices e.1.val).c

/-- The target of an edge: index 0 ends at corner b of its cell, index 1 at corner c, index 2
at corner a. So the three edges of a cell are its three sides. -/
def dst (n : ℕ) (e : Edge n) : Vertex :=
  if e.2 = 0 then (vertices e.1.val).b else
    if e.2 = 1 then (vertices e.1.val).c else (vertices e.1.val).a

/-- Every edge of level n has conductance (5/3)^n (the renormalization factor of the energy). -/
def weight (n : ℕ) (_ : Edge n) : ℝ := (5/3:ℝ)^n

/-- Conductances are nonnegative, as the abstract theorems require: (5/3)^n is a power of a
positive number. -/
theorem weight_nonneg (n : ℕ) (e : Edge n) : 0 ≤ weight n e := by
  unfold weight
  positivity

/-- The abstract Dirichlet energy of any field h on the edge-list network (sum over edges of
weight times squared difference of the end values) is `graphEnergy h n`. The sum over edges is
rewritten as a sum over cells of the sum over the three indices; for each cell the three terms are
the three squared side differences times (5/3)^n, which is the cell's contribution to
`graphEnergy` (`mul_sum` distributes the factor (5/3)^n into the cell sum so the two sides can be
compared cell by cell). -/
theorem energy_eq (n : ℕ) (h : Data) :
    Discovery.Entropy.energy (src n) (dst n) (weight n) h = graphEnergy h n := by
  unfold Discovery.Entropy.energy graphEnergy rawEnergy
  rw [Fintype.sum_prod_type,← sum_cells,← sum_coe_sort (cells n),mul_sum]
  apply sum_congr rfl
  intro w _
  -- For one cell, expand the three indices and compare term by term with the cell energy.
  rw [Fin.sum_univ_three]
  simp [src,dst,weight,energy,boundary,mul_add]

/-- The abstract dissipation of a positive density u on the edge-list network equals
`dissipation u n`. Same proof as `energy_eq`: the dissipation of a cell is the pairing
(`GK.EntropyMixing.cross`) of u with log u over its three sides. -/
theorem prod_eq (n : ℕ) (u : Vertex → Pos) :
    Discovery.Entropy.prod (src n) (dst n) (weight n) u = dissipation u n := by
  unfold Discovery.Entropy.prod dissipation form
  rw [Fintype.sum_prod_type,← sum_cells,← sum_coe_sort (cells n),mul_sum]
  apply sum_congr rfl
  intro w _
  rw [Fin.sum_univ_three]
  simp [src,dst,weight,cross,boundary,mul_add,mul_assoc]
end Discovery.Gasket
