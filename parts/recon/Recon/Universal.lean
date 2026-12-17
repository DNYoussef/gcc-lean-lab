import Recon.Repair

/-!
# Which readouts of plain and closed common-neighbour counts recover every simple graph

Setting. A simple graph on a finite vertex set `I` is given by its neighbour sets `S i`
(`simple S`, defined in `Recon.Repair`: no vertex is its own neighbour, and adjacency is symmetric).
For two different vertices `i`, `j`, `shared S i j` counts the vertices adjacent to both (the common
neighbours, the "codegree"). `close S` adds each vertex to its own neighbour set (closed
neighbourhoods). A readout is a function `f` from the natural numbers to some type `T`, applied
to these counts, so it may forget information: `f` need not be injective.

What the file proves.
* `classification`: `solves f` holds iff `f n != f (n+2)` for every `n`. Here `solves f` says: for
  every finite vertex type, if two simple graphs `S`, `U` have equal plain readouts and equal
  closed readouts at each pair `i != j` (the readout of `S` equals that of `U`, for the plain
  codegrees and, separately, for the closed ones), then `S = U`.
  So the graph is recovered exactly when the readout never confuses a count with the count plus 2.
* `four`: for a Bool-valued `f` there are exactly four such readouts. The values repeat in the
  block `a, b, !a, !b`, where `a = f 0`, `b = f 1` and `!` is negation; `f = pattern (f 0) (f 1)`.
* `crossField`: the two sums of soft maxima at temperature 1 agree, because the summands agree
  in each row (a bookkeeping identity that does not enter the other results of this file).

Idea of the argument. By `jump` (in `Recon.Repair`) the closed codegree of `i != j` is the plain
codegree, plus 2 exactly when `i`, `j` are adjacent. So the two readouts see `f c` and `f (c + 2)`
if the pair is adjacent and `f c` twice if not; when `f c != f (c+2)` always, adjacency can be read
off and the graph is determined. Conversely, if `f n = f (n+2)` for some `n`, we build two
different graphs on the same `n + 4` vertices. In both, every core vertex is joined to every other
vertex, and the four extras are joined to all core vertices and carry a perfect matching among
themselves, a different one in each graph. Two distinct core vertices share all other `n + 2`
vertices. A core vertex and an extra share the other `n - 1` core vertices and the extra's
partner: `n`. Two distinct extras share all `n` core vertices and have different partners: `n`.
So the plain counts agree at every pair. Only adjacency among the extras differs, and for those
pairs the closed count is `n` or `n + 2`, which `f` cannot tell apart; so the closed readouts
agree too and `f` fails on this pair of graphs.

Comparison with the literature. For distinct `i`, `j` the plain count is the `i,j` entry of `A^2`,
where `A` is the adjacency matrix (the product `A i k * A k j` is 1 exactly when `k` is a common
neighbour). The closed count is the `i,j` entry of `(A + Id)^2 = A^2 + 2A + Id`, with `Id` the
identity matrix. That the plain counts alone do not determine a labelled graph is known:
[GRAND2024] (Sections 4.2 and 5.4) studies different labelled graphs with the same `A^2`. Its
five-vertex example switches the perfect matching on four vertices joined to a common fifth
vertex, which is the case of one core vertex in our construction. Here the number of core vertices
varies, and the two graphs test whether applying `f` to both kinds of count still tells them
apart. We did not find the classification of readouts stated in the sources consulted, and we read
no published proof of it, so the route is not compared.

References.
[Litvinov2005] G. L. Litvinov, "The Maslov Dequantization, Idempotent and Tropical Mathematics:
a Very Brief Introduction", 2005, arXiv:math/0501038 (defines the h-deformed addition
h log (exp(u/h) + exp(v/h)) and its limit, the maximum, as positive h goes to 0).
[GRAND2024] S. Azogagh, Z. A. Birba, J. Desharnais, S. Gambs, M.-O. Killijian and N. Tawbi, "GRAND:
Graph Reconstruction from potential partial Adjacency and Neighborhood Data", arXiv:2412.02329, 2024
(Sections 4.2 and 5.4 read).
-/
noncomputable section
namespace Recon.Universal
open Finset Bridge.Probes
variable {T : Type*}

/-- `f` "solves" graph recovery: whenever two simple graphs on the same finite vertex set give
the same `f`-readout of the codegree and of the closed codegree for every pair of different
vertices, the two graphs are equal. -/
def solves (f : ℕ → T) := ∀ (I : Type) [Fintype I] [DecidableEq I] (S U : I → Finset I),
    simple S → simple U → (∀ i j, i ≠ j → f (shared S i j) = f (shared U i j) ∧
      f (shared (close S) i j) = f (shared (close U) i j)) → S = U

/-- The vertex set of the counterexample graphs: `n` "core" vertices (`Fin n`) and four extra
vertices indexed by pairs of booleans. -/
abbrev V (n : ℕ) := Fin n ⊕ (Bool × Bool)

/-- Pair each extra vertex with a partner: `b = true` flips the first coordinate, `b = false`
flips the second. The two values of `b` give two different perfect matchings of the four extras. -/
def mate (b : Bool) (x : Bool × Bool) := if b then (!x.1,x.2) else (x.1,!x.2)

/-- Taking the partner twice returns to the start (flipping a boolean twice does nothing). -/
theorem invol (b : Bool) : Function.Involutive (mate b) := by
  intro x; cases x with | mk a c => cases b <;> simp [mate]

/-- No extra vertex is its own partner, since one coordinate really changes. Checked by trying
all four values of `x` and both values of `b`. -/
theorem free (b : Bool) (x : Bool × Bool) : mate b x ≠ x := by
  rcases x with ⟨a,c⟩; cases b <;> cases a <;> cases c <;> decide

variable {n : ℕ}

/-- The set of the `n` core vertices inside `V n`. -/
def core (n : ℕ) : Finset (V n) := univ.map (Function.Embedding.inl)

/-- The test graph, given by neighbour sets. A core vertex is adjacent to every other vertex.
An extra vertex is adjacent to all core vertices and to its partner `mate b x`. The only
difference between `graph n true` and `graph n false` is the matching among the extras. -/
def graph (n : ℕ) (b : Bool) : V n → Finset (V n)
  | .inl i => univ.erase (.inl i)
  | .inr x => insert (.inr (mate b x)) (core n)

/-- Every core vertex lies in `core n`. -/
@[simp]
theorem left (i : Fin n) : (Sum.inl i : V n) ∈ core n := by simp [core]

/-- No extra vertex lies in `core n`. -/
@[simp]
theorem right (x : Bool × Bool) : (Sum.inr x : V n) ∉ core n := by simp [core]

/-- Both test graphs are simple: nobody is adjacent to themselves, and adjacency is symmetric.
Symmetry between two extras `x`, `y` reads `y = mate b x` iff `x = mate b y`, which is the
involution property `invol`. -/
theorem good (n : ℕ) (b : Bool) : simple (graph n b) := by
  -- Irreflexive: a core vertex is removed from its own set, and an extra is not its own partner.
  constructor
  · intro i; cases i with
    | inl => simp [graph]
    | inr x => simp [graph,Ne.symm (free b x)]
  -- Symmetric: check the four core/extra cases for the pair; only extra/extra needs `invol`.
  intro i j
  cases i <;> cases j <;> simp [graph,ne_comm]
  exact (invol b).eq_iff.symm.trans eq_comm

/-- For these graphs the codegree `shared` equals the size of the intersection of the two
neighbour sets. (`shared` counts the vertices `k` whose set contains both `i` and `j`; by
symmetry of adjacency that is the same as `k` lying in both the set of `i` and the set of `j`.) -/
theorem inter (b : Bool) (i j : V n) :
    shared (graph n b) i j = (graph n b i ∩ graph n b j).card := by
  unfold shared
  -- The two finite sets are equal, hence have the same size; membership is turned around
  -- using symmetry of adjacency (`(good n b).2`).
  congr 1
  ext k
  simp only [mem_filter,mem_univ,true_and,mem_inter,(good n b).2 i k,(good n b).2 j k]

/-- Two different extra vertices have exactly the `n` core vertices as common neighbours,
whichever matching is used. Their partners differ (the matching is injective), so no extra
vertex is common to both, while every core vertex is common to both. -/
theorem base (b : Bool) (x y : Bool × Bool) (ne : x ≠ y) :
    shared (graph n b) (.inr x) (.inr y) = n := by
  rw [inter]
  have e : graph n b (.inr x) ∩ graph n b (.inr y) = core n := by
    ext k; cases k <;> simp [graph]
    have bad := (invol b).injective.ne ne; grind
  rw [e];simp [core]

/-- A core vertex and an extra vertex also have `n` common neighbours. The neighbours of the
extra vertex are the core and its partner, `n + 1` vertices; the core vertex `i` itself is one
of them but is not a neighbour of itself, so exactly one is lost. -/
theorem mixed (b : Bool) (i : Fin n) (x : Bool × Bool) :
    shared (graph n b) (.inl i) (.inr x) = n := by
  rw [inter]
  have e : graph n b (.inl i) ∩ graph n b (.inr x) = (graph n b (.inr x)).erase (.inl i) := by
    ext k; cases k <;> simp [graph]
  -- Count: the partner lies outside the core, and `i` lies in the extra's set, so removing
  -- `i` from the `n + 1` elements leaves `n`.
  rw [e,card_erase_of_mem (by simp [graph]),graph,card_insert_of_notMem (right _)]
  simp [core]

/-- Main result: a readout `f` recovers every simple graph from the codegree and the closed
codegree exactly when `f n != f (n + 2)` for all `n`. The codomain `T` is any type; `f` is not
assumed injective. -/
theorem classification (f : ℕ → T) : solves f ↔ ∀ n, f n ≠ f (n+2) := by
  constructor
  -- Forward direction. Suppose `f` solves recovery but `f n = f (n+2)` for some `n` (`loss`);
  -- derive a contradiction by applying `solves` to the two test graphs.
  · intro solve n loss
    -- To apply `solve`, prove that the two test graphs give equal plain and closed readouts at
    -- every pair of distinct vertices. Use `jump` to express the closed counts through the plain
    -- counts and adjacency, then consider whether each vertex is core or extra.
    have h := solve (V n) _ _ (good n true) (good n false) (by
      intro i j ne
      rw [jump (good n true) i j ne,jump (good n false) i j ne]
      cases i with
      | inl i =>
        cases j with
        -- Two core vertices: their neighbour sets do not depend on `b`, so the counts agree.
        | inl j => simp only [inter,graph,and_self]
        -- Core and extra: codegree is `n` for both graphs (`mixed`), and the two vertices are
        -- adjacent in both graphs (a core vertex sees everyone), so the added `2` is the same.
        | inr y => simp [mixed,graph]
      | inr x =>
        cases j with
        | inl j =>
          -- Extra and core, other order: reduce to `mixed` by commuting the intersection.
          have e (b : Bool) : shared (graph n b) (.inr x) (.inl j) = n := by
            rw [inter,inter_comm,← inter,mixed]
          simp [e,graph]
        | inr y =>
          -- Two different extras: both plain codegrees are `n` (`base`). In each graph the closed
          -- readout is `f (n+2)` if the pair is adjacent there and `f n` otherwise. Splitting
          -- on the two adjacency conditions leaves equal terms when they agree, and `loss`
          -- proves equality when they differ.
          have a : x ≠ y := by simpa using ne
          rw [base true x y a,base false x y a]
          split_ifs <;> simp [loss])
    -- So the graphs are equal. But the extra vertex `(false,false)` is adjacent to
    -- `(true,false)` in `graph n true` (flip the first coordinate) and not in `graph n false`
    -- (which flips the second coordinate), contradicting `h`.
    have bad := congrFun h (Sum.inr (false,false))
    have z := Finset.ext_iff.mp bad (Sum.inr (true,false))
    simp [graph,mate] at z
  -- Converse: `toggle` says `f n != f (n+2)` always. Take two simple graphs with equal readouts.
  intro toggle I _ _ S U s u same
  funext i
  ext j
  -- Diagonal pair: neither graph has `i` in its own neighbour set, so both sides are false.
  by_cases ne : i = j
  · subst j; simp [s.1,u.1]
  -- Different vertices: use `jump` to rewrite the count inside the closed readout; it grows
  -- by `2` if the pair is adjacent and stays the same otherwise.
  -- Let `p`, `q` be the plain codegrees in `S`, `U`; `a` says
  -- `f p = f q`. If only `S` has the edge, the closed equality reads `f (p+2) = f q`, which `a`
  -- turns into `f (p+2) = f p`; if only `U` has it, `f p = f (q+2)` becomes `f q = f (q+2)`.
  -- Either contradicts `toggle`.
  obtain ⟨a,b⟩ := same i j ne
  rw [jump s i j ne,jump u i j ne] at b
  split_ifs at b with c d d
  -- Adjacent in both graphs.
  · exact iff_of_true c d
  -- Adjacent in `S` only: rewrite `f q` as `f p`, then `b` contradicts `toggle p`.
  · rw [add_zero,← a] at b; exact (toggle _ b.symm).elim
  -- Adjacent in `U` only: the same contradiction with the roles exchanged.
  · rw [add_zero,a] at b; exact (toggle _ b).elim
  -- Adjacent in neither graph.
  exact iff_of_false c d
end Recon.Universal

namespace Recon
/-- Both sides sum, over the same rows `S j`, the soft maximum of `x` at temperature `1`. The
equality holds row by row, with no hypothesis on the rows, because the two definitions
(`GK.Maslov.smoothMax` and `CrossMath.Maslov.finiteSoft`) are the same formula
`h * log (sum of exp (x i / h))`, as `Bridge.Probes.same_soft_max` records. An empty row gives
`log 0`, which Lean defines as `0`, on both sides alike. [Litvinov2005] gives
the two-input version of this deformed maximum, `h * log (exp (u / h) + exp (v / h))`. -/
theorem crossField {I J : Type*} [Fintype J] (S : J → Finset I) (x : I → ℝ) :
    Bridge.Equivalence.field S x = ∑ j, CrossMath.Maslov.finiteSoft (S j) x 1 :=
  Finset.sum_congr rfl fun j _ => Bridge.Probes.same_soft_max (S j) x 1
end Recon

namespace Recon.Universal
/-- The Bool sequence of period four with values `a`, `b`, `!a`, `!b` at `n` mod 4 = 0, 1, 2, 3. -/
def pattern (a b : Bool) (n : ℕ) : Bool :=
  if n%4 = 0 then a else if n%4 = 1 then b else if n%4 = 2 then !a else !b

/-- For a Bool-valued readout, the recovery property holds iff `f` is the period-four pattern
started at `f 0`, `f 1`. Reason: by `classification`, recovery means that values two places
apart differ. A Bool has only one other value, its negation, so `f (n+2) = !f n`; applying this
twice gives period four. Conversely the pattern negates its value every two steps. -/
theorem four (f : ℕ → Bool) : solves f ↔ f = pattern (f 0) (f 1) := by
  rw [classification]
  constructor
  · intro h
    -- On Bool, two different values are negations of each other, so `f (n+2) = !f n`.
    -- Check the four possible pairs of Bool values. Equal values make the premise `h n`
    -- impossible; unequal values make the second value the negation of the first.
    have shift (n : ℕ) : f (n+2) = !f n := by
      have e := h n
      revert e
      cases f n <;> cases f (n+2) <;> decide
    -- Negating twice returns the original value, so `f (n+4) = f n`.
    have fix4 (n : ℕ) : f (n+4) = f n := by
      rw [show n+4 = n+2+2 from rfl,shift,shift,Bool.not_not]
    funext n
    -- Strong induction on `n`. At `0` and `1` the pattern has the chosen values `f 0`, `f 1`;
    -- at `2` and `3` use `shift` at `0` and `1`. For `n >= 4` use the hypothesis at `n - 4`:
    -- `fix4` gives `f n = f (n-4)`, and the pattern is unchanged since `n - 4` and `n` have
    -- the same residue mod 4.
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n < 4
      · interval_cases n <;> norm_num [pattern,shift 0,shift 1]
      have a := ih (n-4) (by omega)
      have b := fix4 (n-4)
      rw [Nat.sub_add_cancel (by omega : 4 ≤ n)] at b
      rw [b,a,pattern,pattern,show (n-4)%4 = n%4 by omega]
  -- Converse: write both `f n` and `f (n+2)` through the pattern. Adding 2 sends the residues
  -- 0, 1, 2, 3 mod 4 to 2, 3, 0, 1, so each consistent pair of residues compares `a` with `!a`
  -- or `b` with `!b`, which `simp` sees differ. The inconsistent residue pairs are closed by
  -- `omega`.
  intro eq n
  rw [congrFun eq n,congrFun eq (n+2)]
  unfold pattern
  split_ifs <;> first | omega | simp
end Recon.Universal
