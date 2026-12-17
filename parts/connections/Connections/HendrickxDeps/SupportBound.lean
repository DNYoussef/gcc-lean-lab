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
`card_le_mul_of_exact_average`: there the final state is `P *v (Q *v x)`, so the final value at
node `i` is row `i` of `P * Q` (this identification uses associativity of multiplication). "Reads at most `a`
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
(state caching, nonlinear updates, positive diagonals as in Hendrickx's own finite-time work).
-/

namespace Connections.HendrickxDeps

open Finset

variable {n R : Type*} [Fintype n] [DecidableEq n]

/-- The indices read by row `i` of `M`: the columns with a nonzero entry. -/
def rowSupport [Zero R] [DecidableEq R] (M : Matrix n n R) (i : n) : Finset n :=
  univ.filter (fun j => Not (M i j = 0))

omit [DecidableEq n] in
/-- A nonzero entry of `P * Q` at `(i, j)` needs a `k` read by row `i` of `P` whose row in
`Q` reads `j`. -/
theorem rowSupport_mul_witness [NonUnitalNonAssocSemiring R]
    (P Q : Matrix n n R) (i j : n) (h : Not ((P * Q) i j = 0)) :
    exists k, Not (P i k = 0) /\ Not (Q k j = 0) := by
  rw [Matrix.mul_apply] at h
  cases Finset.exists_ne_zero_of_sum_ne_zero h with
  | intro k hk =>
    refine Exists.intro k (And.intro ?_ ?_)
    . intro h0; exact hk.2 (by rw [h0, zero_mul])
    . intro h0; exact hk.2 (by rw [h0, mul_zero])

/-- Source: any final value can depend on at most a*b original coordinates. Round one
`Q` reads at most `a` values per row, round two `P` at most `b`. -/
theorem card_rowSupport_mul_le [NonUnitalNonAssocSemiring R] [DecidableEq R]
    (P Q : Matrix n n R) {a b : Nat}
    (hQ : forall k, (rowSupport Q k).card <= a) (hP : forall i, (rowSupport P i).card <= b)
    (i : n) : (rowSupport (P * Q) i).card <= a * b := by
  have hsub : rowSupport (P * Q) i <= (rowSupport P i).biUnion (fun k => rowSupport Q k) := by
    intro j hj
    simp only [rowSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    cases rowSupport_mul_witness P Q i j hj with
    | intro k hk =>
      simp only [rowSupport, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Exists.intro k hk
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
  cases (inferInstance : Nonempty n) with
  | intro i =>
    refine card_le_mul_of_full_row P Q hQ hP i (fun j => ?_)
    have hj := congrFun (havg (Pi.single j 1)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hj
    simp only [Matrix.col_apply, Finset.sum_pi_single', Finset.mem_univ, if_true] at hj
    rw [hj]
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
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have h := card_le_mul_of_exact_average P Q hQ hP havg
  exact Connections.Track1A.hendrickx_two_round_budget (by omega)

end Connections.HendrickxDeps
