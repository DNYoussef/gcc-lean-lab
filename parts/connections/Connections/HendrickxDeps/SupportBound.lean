import Connections.Track1A.HendrickxBound

/-!
# Two-round linear protocols: the dependency count (I17, plan item 1.3)

Source: the project's private brief on two-round averaging (not published). It states that if
a row reads at most a values in round one and b in round two, any final value can depend on at
most a*b original coordinates, and that exact averaging requires all 240 coefficients to be
nonzero. The brief also fixes the communication model: each round replaces every state with a linear
combination of selected previous states; there is no memory of the original input after the
first update. The brief writes the two stages as matrices with `(V/15)(U/16) = J/240`.

Model used here. Round one is a matrix `Q`, round two is a matrix `P`, both square over the
node type `n`. The matrix-product support theorems (`rowSupport_mul_witness`,
`card_rowSupport_mul_le`, `card_le_mul_of_full_row`) need only a non-unital, non-associative
semiring of entries. Protocol composition is taken over the reals, as in
`card_le_mul_of_exact_average`: there the final state is `P *v (Q *v x)`. Expanding its `i`th
coordinate gives a sum over `k` and `j` of `P i k * Q k j * x j`; summing over `k` first gives the
coefficient `(P * Q) i j` of `x j`, so the final value is the dot product of row `i` of `P * Q`
with `x`. "Reads at most `a`
values" means the row support (indices with a nonzero entry) has at most `a` elements.
The per-round bound is a uniform bound over all rows, which is the source's point that
per-round maxima suffice even for nonuniform row supports.

What is proved:
* `rowSupport_mul_witness`: a nonzero entry `(P * Q) i j` needs some `k` with `P i k` and
  `Q k j` both nonzero.
* `card_rowSupport_mul_le`: row `i` of `P * Q` has at most `a * b` nonzero entries.
* `card_le_mul_of_full_row`: if some row of `P * Q` has every entry nonzero, the number of
  nodes is at most `a * b`.
* `card_le_mul_of_exact_average`: if `P *v (Q *v x)` is the constant vector of the mean of `x`
  for every real input `x`, then `card n <= a * b` (for nonempty `n`).
* `two_round_240_budget`: for 240 nodes this gives `31 <= a + b`, through
  `Connections.Track1A.hendrickx_two_round_budget`.

What is not proved: the existence of the 16 + 15 or 20 + 12 schedules on the E8 support
(the source's construction certificate), and anything about protocols outside this model
(state caching, nonlinear updates). A positive diagonal entry is allowed and counts as one
input in its row.

Idea of the argument. A nonzero entry of a matrix product `P * Q` at `(i, j)` is a sum of
products `P i k * Q k j`, so at least one term has both factors nonzero: `k` is read by row `i`
of `P`, and `j` is read by row `k` of `Q`. Hence the support of row `i` of `P * Q` lies inside
the union, over the at most `b` indices `k` read by row `i` of `P`, of the supports of row `k`
of `Q`, each of size at most `a`; the union has at most `b * a` elements (union bound).
For a nonempty node set, feed in the input with a 1 at node `j` and zeros elsewhere: the output
at `i` is `(P * Q) i j`, and exact averaging makes it `1 / card n > 0`. Thus every column lies in
the support of row `i`, so `card n <= a * b`. For 240 nodes the arithmetic fact
`a * b >= 240 -> a + b >= 31` (imported) finishes.

Known or not. The counting of how many inputs a value can depend on after two sparse linear
rounds is elementary: it is the standard count of nonzeros per row in a product of two sparse
matrices (a row of `P * Q` mixes at most `a` rows of `Q`, each with at most `b` nonzeros), and we
cite no particular textbook for it. The sections we read of [HJOV2014]
study exact linear consensus on a fixed undirected graph.
They use a walk argument for entries in a counterexample and give algebraic conditions for
products of update matrices to equal the averaging matrix. No published proof of the
per-round support bound was read, so we make no route comparison.

References.
* [HJOV2014] J. M. Hendrickx, R. M. Jungers, A. Olshevsky, G. Vankeerberghen, "Graph diameter,
  eigenvalues, and minimum-time consensus", arXiv:1211.6324 (2012; Automatica 2014). Read
  Sections 1 to 4 of the arXiv HTML; background on minimum-time linear consensus only.
-/

namespace Connections.HendrickxDeps

open Finset

variable {n R : Type*} [Fintype n] [DecidableEq n]

/-- The indices read by row `i` of `M`: the columns `j` with `M i j` nonzero. In a protocol
round these are the previous states that receive a nonzero coefficient at node `i`. -/
def rowSupport [Zero R] [DecidableEq R] (M : Matrix n n R) (i : n) : Finset n :=
  univ.filter (fun j => Not (M i j = 0))

omit [DecidableEq n] in
/-- A nonzero entry of `P * Q` at `(i, j)` needs a `k` read by row `i` of `P` whose row in
`Q` reads `j`. -/
theorem rowSupport_mul_witness [NonUnitalNonAssocSemiring R]
    (P Q : Matrix n n R) (i j : n) (h : Not ((P * Q) i j = 0)) :
    exists k, Not (P i k = 0) /\ Not (Q k j = 0) := by
  -- the entry is a sum over `k` of `P i k * Q k j`; a sum that is not zero has a nonzero term
  rw [Matrix.mul_apply] at h
  cases Finset.exists_ne_zero_of_sum_ne_zero h with
  | intro k hk =>
    -- a product with a zero factor is zero, so neither factor can vanish
    refine Exists.intro k (And.intro ?_ ?_)
    . intro h0; exact hk.2 (by rw [h0, zero_mul])
    . intro h0; exact hk.2 (by rw [h0, mul_zero])

/-- Source: any final value can depend on at most a*b original coordinates. Round one
`Q` reads at most `a` values per row, round two `P` at most `b`. -/
theorem card_rowSupport_mul_le [NonUnitalNonAssocSemiring R] [DecidableEq R]
    (P Q : Matrix n n R) {a b : Nat}
    (hQ : forall k, (rowSupport Q k).card <= a) (hP : forall i, (rowSupport P i).card <= b)
    (i : n) : (rowSupport (P * Q) i).card <= a * b := by
  -- every column `j` in the support of row `i` of `P * Q` is read by row `k` of `Q` for some
  -- `k` read by row `i` of `P` (the witness lemma), so the support sits in a union of supports
  have hsub : rowSupport (P * Q) i <= (rowSupport P i).biUnion (fun k => rowSupport Q k) := by
    intro j hj
    simp only [rowSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    cases rowSupport_mul_witness P Q i j hj with
    | intro k hk =>
      simp only [rowSupport, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Exists.intro k hk
  -- count: subset, then union bound (at most `b` sets of size at most `a`), then commute
  calc (rowSupport (P * Q) i).card
      <= ((rowSupport P i).biUnion (fun k => rowSupport Q k)).card :=
        Finset.card_le_card hsub
    _ <= (rowSupport P i).card * a :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun k _ => hQ k)
    _ <= b * a := Nat.mul_le_mul_right a (hP i)
    _ = a * b := Nat.mul_comm b a

/-- If some final value depends on every input (row `i` of `P * Q` has no zero entry), then
the number of nodes is at most `a * b`. -/
theorem card_le_mul_of_full_row [NonUnitalNonAssocSemiring R] [DecidableEq R]
    (P Q : Matrix n n R) {a b : Nat}
    (hQ : forall k, (rowSupport Q k).card <= a) (hP : forall i, (rowSupport P i).card <= b)
    (i : n) (hfull : forall j, Not ((P * Q) i j = 0)) : Fintype.card n <= a * b := by
  -- a full row means the support is every node, whose size is `card n`
  have hs : rowSupport (P * Q) i = univ := by
    ext j; simp [rowSupport, hfull j]
  have := card_rowSupport_mul_le P Q hQ hP i
  rwa [hs, Finset.card_univ] at this

/-- Source: a two-round linear protocol that computes the exact average of every
real input vector at every node, with round-one rows reading at most `a` values and
round-two rows at most `b`, satisfies `card n <= a * b`. -/
theorem card_le_mul_of_exact_average [Nonempty n] (P Q : Matrix n n Real) {a b : Nat}
    (hQ : forall k, (rowSupport Q k).card <= a) (hP : forall i, (rowSupport P i).card <= b)
    (havg : forall x : n -> Real,
      P.mulVec (Q.mulVec x) = fun _ => (Finset.univ.sum x) / (Fintype.card n)) :
    Fintype.card n <= a * b := by
  -- pick any node `i`; it is enough to show that every entry of row `i` of `P * Q` is nonzero
  cases (inferInstance : Nonempty n) with
  | intro i =>
    refine card_le_mul_of_full_row P Q hQ hP i (fun j => ?_)
    -- feed in the basis vector `e_j`: the output at `i` is `(P * Q) i j`, and the averaging
    -- hypothesis says it equals the mean of `e_j`, namely `1 / card n`
    have hj := congrFun (havg (Pi.single j 1)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hj
    simp only [Matrix.col_apply, Finset.sum_pi_single', Finset.mem_univ, if_true] at hj
    rw [hj]
    -- `1 / card n` is nonzero because `card n > 0`
    have hc : (0 : Real) < Fintype.card n := by exact_mod_cast Fintype.card_pos
    exact (one_div_pos.mpr hc).ne'

/-- The full two-round lower bound for 240 nodes (source: a*b >= 240 implies
a + b >= 31), with the dependency count proved rather than assumed. -/
theorem two_round_240_budget (P Q : Matrix n n Real) {a b : Nat}
    (hcard : Fintype.card n = 240)
    (hQ : forall k, (rowSupport Q k).card <= a) (hP : forall i, (rowSupport P i).card <= b)
    (havg : forall x : n -> Real,
      P.mulVec (Q.mulVec x) = fun _ => (Finset.univ.sum x) / (Fintype.card n)) :
    31 <= a + b := by
  -- 240 nodes is nonempty; the dependency count gives `240 <= a * b`. In the imported arithmetic
  -- proof the budgets are cast to integers, where `(a+b)^2 - 4ab = (a-b)^2 >= 0`; a combined
  -- budget of at most 30 would give `4ab <= 900`, hence `ab <= 225`, a contradiction
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have h := card_le_mul_of_exact_average P Q hQ hP havg
  exact Connections.Track1A.hendrickx_two_round_budget (by omega)

end Connections.HendrickxDeps
