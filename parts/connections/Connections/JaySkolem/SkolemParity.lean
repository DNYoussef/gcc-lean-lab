import Mathlib

/-!
# Skolem parity tail for symmetric matrices (B28)

Source: theorem `Comparison.vacancy_tail` of a private draft (not published). It needs a
recurrence representation and a zero-set oracle, and the draft's Lean proof constructs neither.
Its oracle hypothesis is

  `zeroSet : exists Z, forall a b k, seq a b k = 0 <-> patternAt (Z (a,b)) k`

with `patternAt Z k := k in Z.1 \/ exists t in Z.2, t.1 <= k /\ k % t.2 = t.1 % t.2`
(a finite exceptional list plus arithmetic progressions starting at `t.1` with period `t.2`).
`patternAt` below is that definition, copied verbatim in ASCII spelling.

What is proved here, with no oracle:

1. `powSum_dichotomy`: a real power sum `j -> sum_i d i * mu i ^ j` with all `mu i >= 0` is
   either eventually zero or eventually nonzero.
2. `symm_powSum`: for a real symmetric matrix `A` and real vectors `u, v`,
   `u . A^k v = sum_i c i * lam i ^ k` (spectral theorem; `lam` are the eigenvalues).
3. `symm_eventually_period_two`: hence there is `N` with `f k = 0 <-> f (k+2) = 0` for all
   `k >= N`, where `f k = u . A^k v`: the zero set is eventually periodic with period dividing 2.
4. `symm_zero_pattern`: the exact form the oracle asks for, for this one sequence: there is
   `Z` with every period equal to 2 and `f k = 0 <-> patternAt Z k` for every `k`.
5. `int_symm_zero_pattern`: the same for an integer symmetric matrix and integer vectors.
6. `vacancy_tail_symm`: the conclusion of `Comparison.vacancy_tail` (for any two counting
   functions `x, y`, e.g. `deleted m p` and `deleted m q`), with the zero-set oracle removed.
   The recurrence-form hypothesis is kept, in the stronger shape that the difference is
   `u . A^k v` for an integer symmetric `A`. Whether the FCC vacancy counts have that shape
   (walk counts of a finite graph, whose adjacency matrix is symmetric) is NOT proved here.

Not proved: the Skolem-Mahler-Lech theorem for general (non-symmetric) recurrences. In the
symmetric case that is proved here, orthogonal diagonalization gives a real power sum, and
splitting into even and odd indices makes its bases nonnegative, which is what removes the
oracle.

Idea of the argument. A symmetric real matrix is orthogonally diagonalizable, so
`u . A^k v = sum_i c_i lam_i^k` with real eigenvalues `lam_i`. Real eigenvalues may be negative,
and then terms such as `1^k` and `(-1)^k` can cancel on one parity of `k` and not on the other.
Writing `k = 2 j + e` with `e` in `{0, 1}` turns each parity class into a power sum in `j` with
bases `lam_i^2 >= 0`. Add the weights of terms with the same base. If every positive base has
total weight zero, the sum vanishes for `j >= 1` (only base 0 can remain). Otherwise, divide by
`M^j`, where `M` is the largest positive base of nonzero total weight: every smaller base
contributes a factor `(x / M)^j` tending to 0, so the normalized sum tends to the nonzero
weight at `M` and is eventually nonzero. Hence `f k = 0` and `f (k+2) = 0` agree for all large
`k`. The zero set is then the early zeros together with one progression of period 2 for each
parity on which the tail vanishes (zero, one or two progressions).

Comparison with the literature. The statement that the zero set of a linear recurrence over
a field of characteristic 0 is a finite set plus finitely many arithmetic progressions is the
Skolem-Mahler-Lech theorem ([Derksen2005], Theorem 1.1 in the introduction; [WikiSML2026],
section "Theorem statement"). Our sequence `u . A^k v` satisfies a linear recurrence (by
Cayley-Hamilton), so the finite-set-plus-progressions shape is an instance of that theorem.
What is stated here in addition is that, for symmetric `A`, every progression can be taken
with period 2. We did not find that sharper statement in the sources consulted. As for the
route: [Derksen2005] describes (introduction) the use of p-adic embeddings in the classical
proofs of the characteristic 0 theorem. Our route uses orthogonal diagonalization and the
nonnegativity of squared eigenvalues, with no p-adic analysis. We did not read a published
proof of the symmetric case, so we do not classify our route against one.

References
* [Derksen2005] Harm Derksen, "A Skolem-Mahler-Lech Theorem in Positive Characteristic and
  Finite Automata", arXiv:math/0510583, 2005 (introduction only: statement and attribution).
* [WikiSML2026] Wikipedia contributors, "Skolem-Mahler-Lech theorem", Wikipedia, 2026
  (statement of the theorem only; no identifier).
-/

open Matrix Filter

noncomputable section

namespace Connections.JaySkolem

/-- Verbatim copy (ASCII spelling) of `Comparison.patternAt` from that private draft:
`k` is in the finite list `Z.1`, or lies on a progression `t.1, t.1 + t.2, ...` with `t` in `Z.2`. -/
def patternAt (Z : Prod (List Nat) (List (Prod Nat Nat))) (k : Nat) : Prop :=
  Membership.mem Z.1 k \/ exists t, Membership.mem Z.2 t /\ t.1 <= k /\ k % t.2 = t.1 % t.2

/-- A real power sum `j -> sum_i d i * mu i ^ j` with all bases `mu i >= 0` is eventually zero or
eventually nonzero (no infinitely alternating behaviour). Reason: group equal bases; if no
positive base has nonzero total weight, only base 0 is left and `0 ^ j = 0` for `j >= 1`;
otherwise the largest such base `M` dominates, since `(x / M) ^ j -> 0` for the smaller ones. -/
theorem powSum_dichotomy {iota : Type*} [Fintype iota] (d mu : iota -> Real)
    (hmu : forall i, 0 <= mu i) :
    (exists N, forall j, N <= j -> Finset.univ.sum (fun i => d i * mu i ^ j) = 0) \/
    (exists N, forall j, N <= j -> Not (Finset.univ.sum (fun i => d i * mu i ^ j) = 0)) := by
  classical
  -- `T` is the finite set of base values and `D x` adds the coefficients of all terms with base
  -- `x`; a base whose total coefficient is zero can be discarded.
  set T : Finset Real := Finset.univ.image mu with hT
  set D : Real -> Real := fun x => (Finset.univ.filter (fun i => mu i = x)).sum d with hD
  -- every base value in `T` is nonnegative, because each `mu i` is
  have hTnn : forall x, Membership.mem T x -> 0 <= x := by
    intro x hx
    have hx' := Finset.mem_image.1 hx
    rw [<- hx'.choose_spec.2]
    exact hmu _
  have hgroup : forall j : Nat, Finset.univ.sum (fun i => d i * mu i ^ j)
      = T.sum (fun x => D x * x ^ j) := by
    intro j
    -- regroup the sum over `i` by the value of `mu i` (a fibre sum), then pull the common
    -- factor `x ^ j` out of each fibre: `sum_(mu i = x) d i * x^j = D x * x^j`
    rw [<- Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := T) (g := mu)
      (fun i _ => Finset.mem_image_of_mem mu (Finset.mem_univ i))]
    apply Finset.sum_congr rfl
    intro x _
    simp only [hD, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.1 hi).2]
  -- `S` collects the positive bases that carry nonzero total weight; split on whether it is empty
  set S : Finset Real := T.filter (fun x => 0 < x /\ Not (D x = 0)) with hS
  rcases S.eq_empty_or_nonempty with hSe | hSne
  . -- every surviving group has base 0: the sum vanishes for `j >= 1`
    left
    refine Exists.intro 1 (fun j hj => ?_)
    rw [hgroup]
    apply Finset.sum_eq_zero
    intro x hx
    by_cases hDx : D x = 0
    . rw [hDx, zero_mul]
    . have hx0 := hTnn x hx
      have hnot : Not (0 < x) := by
        intro hpos
        have hmem : Membership.mem S x := Finset.mem_filter.2 (And.intro hx (And.intro hpos hDx))
        rw [hSe] at hmem
        exact absurd hmem (Finset.notMem_empty x)
      have hxz : x = 0 := le_antisymm (not_lt.1 hnot) hx0
      rw [hxz, zero_pow (by omega), mul_zero]
  . -- the largest positive base with nonzero group weight dominates
    right
    -- `M` is that largest base; below we show every other contributing base is strictly smaller
    set M := S.max' hSne with hMdef
    have hMS : Membership.mem S M := S.max'_mem hSne
    have hMT : Membership.mem T M := (Finset.mem_filter.1 hMS).1
    have hMpos : 0 < M := (Finset.mem_filter.1 hMS).2.1
    have hDM : Not (D M = 0) := (Finset.mem_filter.1 hMS).2.2
    have hlt : forall x, Membership.mem T x -> Not (D x = 0) -> Not (x = M) -> x < M := by
      intro x hx hDx hxM
      rcases lt_or_eq_of_le (hTnn x hx) with hpos | hz
      . have hxS : Membership.mem S x := Finset.mem_filter.2 (And.intro hx (And.intro hpos hDx))
        exact lt_of_le_of_ne (S.le_max' x hxS) hxM
      . rw [<- hz]
        exact hMpos
    -- `g j` is the sum divided by `M ^ j`. Its limit is `D M`: the term with `x = M` is constant
    -- `D M`; terms with `D x = 0` vanish; every other `x` has `0 <= x / M < 1`, so `(x / M) ^ j -> 0`
    -- (a geometric sequence with ratio in `[0, 1)` tends to 0).
    set g : Nat -> Real := fun j => T.sum (fun x => D x * (x / M) ^ j) with hg
    have hlim : Tendsto g atTop (nhds (T.sum (fun x => if x = M then D M else 0))) := by
      apply tendsto_finset_sum
      intro x hx
      by_cases hxM : x = M
      . rw [hxM, div_self (ne_of_gt hMpos)]
        simp only [one_pow, mul_one, if_true]
        exact tendsto_const_nhds
      . rw [if_neg hxM]
        by_cases hDx : D x = 0
        . simp only [hDx, zero_mul]
          exact tendsto_const_nhds
        . have h0 : 0 <= x / M := div_nonneg (hTnn x hx) (le_of_lt hMpos)
          have h1 : x / M < 1 := (div_lt_one hMpos).2 (hlt x hx hDx hxM)
          have := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul (D x)
          rw [mul_zero] at this
          exact this
    -- the limit value is `D M`, which is nonzero: for all large `j`, `g j` is within `|D M| / 2`
    -- of `D M`, hence `|g j| >= |D M| / 2 > 0`
    rw [Finset.sum_ite_eq' T M (fun _ => D M), if_pos hMT] at hlim
    have hev := Filter.eventually_atTop.1 (hlim.eventually_ne hDM)
    refine Exists.intro hev.choose (fun j hj => ?_)
    -- the original sum is `M ^ j * g j` (since `x ^ j = M ^ j * (x / M) ^ j` for `M > 0`); a
    -- product of the nonzero numbers `M ^ j` and `g j` is nonzero
    have hscale : T.sum (fun x => D x * x ^ j) = M ^ j * g j := by
      simp only [hg, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      have hMj : Not (M ^ j = 0) := pow_ne_zero j (ne_of_gt hMpos)
      rw [div_pow]
      field_simp
    rw [hgroup, hscale]
    exact mul_ne_zero (pow_ne_zero j (ne_of_gt hMpos)) (hev.choose_spec j hj)

/-- Consequence of the dichotomy: if `g j` is a power sum with nonnegative bases, then from
some `N` on, `g j = 0 <-> g (j+1) = 0` (both sides are true together, or false together). -/
theorem powSum_eventually_step {iota : Type*} [Fintype iota] (g : Nat -> Real)
    (d mu : iota -> Real) (hmu : forall i, 0 <= mu i)
    (hg : forall j, g j = Finset.univ.sum (fun i => d i * mu i ^ j)) :
    exists N, forall j, N <= j -> (g j = 0 <-> g (j + 1) = 0) := by
  rcases powSum_dichotomy d mu hmu with h | h
  . refine Exists.intro h.choose (fun j hj => ?_)
    rw [hg, hg, h.choose_spec j hj, h.choose_spec (j + 1) (by omega)]
  . refine Exists.intro h.choose (fun j hj => ?_)
    rw [hg, hg]
    exact iff_of_false (h.choose_spec j hj) (h.choose_spec (j + 1) (by omega))

/-- Spectral form: for a real symmetric matrix, `u . A^k v` is a real power sum whose bases are
the eigenvalues of `A`. Reason: `A = U diag(lam) U^T` with `U` orthogonal (spectral theorem), so
`A^k = U diag(lam^k) U^T`, and expanding `u^T U diag(lam^k) U^T v` gives
`sum_i (u^T U)_i (U^T v)_i lam_i^k`. -/
theorem symm_powSum {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n Real)
    (hA : A.IsSymm) (u v : n -> Real) :
    exists c lam : n -> Real, forall k : Nat,
      dotProduct u (mulVec (A ^ k) v) = Finset.univ.sum (fun i => c i * lam i ^ k) := by
  -- over the reals, symmetric is the same as Hermitian, so the spectral theorem applies
  have hH : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hA
  -- `U` is the orthogonal matrix of eigenvectors; `A^k = U diag(lam^k) U^T` because powers of
  -- a conjugated diagonal matrix are conjugates of the powers (the middle `U^T U` cancels)
  set U : Matrix n n Real := (hH.eigenvectorUnitary : Matrix n n Real) with hU
  have hk : forall k : Nat, A ^ k
      = U * diagonal (fun i => hH.eigenvalues i ^ k) * star U := by
    intro k
    conv_lhs => rw [hH.spectral_theorem]
    rw [<- map_pow, diagonal_pow, Unitary.conjStarAlgAut_apply]
    congr 2
  -- the weights are `c i = (u^T U)_i (U^T v)_i` and the bases are the eigenvalues; the final
  -- step expands the triple product entrywise and `ring` checks each term is `c i * lam i ^ k`
  refine Exists.intro (fun i => (vecMul u U) i * (mulVec (star U) v) i)
    (Exists.intro hH.eigenvalues (fun k => ?_))
  rw [hk, <- mulVec_mulVec, <- mulVec_mulVec, dotProduct_mulVec]
  simp only [dotProduct, mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The zero set of `k -> u . A^k v` (real symmetric `A`) is eventually periodic with period
dividing 2: there is `N` with `u . A^k v = 0 <-> u . A^(k+2) v = 0` for all `k >= N`. Reason: split
`k` by parity; on each parity class the sequence is a power sum in `j` (`k = 2 j + e`) whose
bases `lam_i^2` are nonnegative, so `powSum_eventually_step` applies. -/
theorem symm_eventually_period_two {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n Real) (hA : A.IsSymm) (u v : n -> Real) :
    exists N, forall k, N <= k ->
      (dotProduct u (mulVec (A ^ k) v) = 0 <-> dotProduct u (mulVec (A ^ (k + 2)) v) = 0) := by
  have hsp := symm_powSum A hA u v
  set c := hsp.choose
  set lam := hsp.choose_spec.choose
  have hrep := hsp.choose_spec.choose_spec
  -- for a fixed parity `e`, `j -> u . A^(2 j + e) v = sum_i (c i * lam i ^ e) * (lam i ^ 2) ^ j`
  -- is a power sum with nonnegative bases `lam i ^ 2` (a square is nonnegative); the rewrite
  -- below checks this termwise using `x^(2 j + e) = (x^2)^j * x^e`
  have hpar : forall e : Nat, exists N, forall j, N <= j ->
      (dotProduct u (mulVec (A ^ (2 * j + e)) v) = 0 <->
        dotProduct u (mulVec (A ^ (2 * (j + 1) + e)) v) = 0) := by
    intro e
    apply powSum_eventually_step (fun j => dotProduct u (mulVec (A ^ (2 * j + e)) v))
      (fun i => c i * lam i ^ e) (fun i => lam i ^ 2) (fun i => sq_nonneg (lam i))
    intro j
    rw [hrep]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add, pow_mul]
    ring
  -- use the common cutoff `2 (N0 + N1)`: if `k >= 2 (N0 + N1)` and `k = 2 j + e` with `e` equal
  -- to 0 or 1, then `j >= N0 + N1`, so the threshold for that parity is met; the index `k + 2`
  -- corresponds to `j + 1` in the same parity class
  set N0 := (hpar 0).choose
  set N1 := (hpar 1).choose
  have h0 := (hpar 0).choose_spec
  have h1 := (hpar 1).choose_spec
  refine Exists.intro (2 * (N0 + N1)) (fun k hk => ?_)
  have hk2 := Nat.even_or_odd' k
  set j := hk2.choose
  rcases hk2.choose_spec with hj | hj
  . have := h0 j (by omega)
    rw [show 2 * j + 0 = k by omega, show 2 * (j + 1) + 0 = k + 2 by omega] at this
    exact this
  . have := h1 j (by omega)
    rw [show 2 * j + 1 = k by omega, show 2 * (j + 1) + 1 = k + 2 by omega] at this
    exact this

/-- Any predicate `P` on naturals with `P k <-> P (k+2)` for all `k >= N` has the `patternAt` form
with every period equal to 2: list the `k < N` where `P` holds, and add a progression starting at
`N` (resp. `N + 1`) when `P N` (resp. `P (N + 1)`) holds; so there are at most two progressions. -/
theorem pattern_of_period_two (P : Nat -> Prop) (N : Nat)
    (h : forall k, N <= k -> (P k <-> P (k + 2))) :
    exists Z : Prod (List Nat) (List (Prod Nat Nat)),
      (forall t, Membership.mem Z.2 t -> t.2 = 2) /\ forall k, (P k <-> patternAt Z k) := by
  classical
  -- beyond `N`, `P` is determined by the parity of the offset: `P (N + m) <-> P (N + m % 2)`,
  -- by strong induction on `m`, stepping down by 2 with the hypothesis `h`
  have hshift : forall m, (P (N + m) <-> P (N + m % 2)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases m with _ | _ | m
      . simp
      . simp
      . rw [show N + (m + 2) = (N + m) + 2 by omega, <- h (N + m) (by omega), ih m (by omega),
          show (m + 1 + 1) % 2 = m % 2 by omega]
  refine Exists.intro (Prod.mk ((List.range N).filter (fun k => decide (P k)))
    ((if P N then [Prod.mk N 2] else []) ++ (if P (N + 1) then [Prod.mk (N + 1) 2] else [])))
    (And.intro ?_ ?_)
  . intro t ht
    simp only [List.mem_append] at ht
    rcases ht with ht | ht <;> split_ifs at ht <;> simp at ht <;> rw [ht]
  -- below `N` only the finite list can apply. For `k >= N` put `m = k - N`: if `m` is even,
  -- `k` lies on the progression from `N`; if `m` is odd, on the one from `N + 1`. The proof
  -- checks whether the corresponding progression was included (a finite case split; `simp`
  -- unfolds `patternAt` and `omega` closes the arithmetic on remainders mod 2).
  . intro k
    have hPk : P k <-> (if k < N then P k else P (N + (k - N) % 2)) := by
      split_ifs with hk
      . exact Iff.rfl
      . have := hshift (k - N)
        rwa [show N + (k - N) = k by omega] at this
    rw [hPk]
    rcases Nat.mod_two_eq_zero_or_one (k - N) with hm | hm <;>
    by_cases hN : P N <;> by_cases hN1 : P (N + 1) <;> by_cases hk : k < N <;>
      simp [patternAt, hN, hN1, hk, hm] <;> omega

/-- The oracle's exact form for `f k = u . A^k v`, `A` real symmetric: a finite list plus
progressions of period 2. It is `symm_eventually_period_two` fed into `pattern_of_period_two`. -/
theorem symm_zero_pattern {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n Real) (hA : A.IsSymm) (u v : n -> Real) :
    exists Z : Prod (List Nat) (List (Prod Nat Nat)),
      (forall t, Membership.mem Z.2 t -> t.2 = 2) /\
      forall k, (dotProduct u (mulVec (A ^ k) v) = 0 <-> patternAt Z k) := by
  have h := symm_eventually_period_two A hA u v
  exact pattern_of_period_two _ h.choose h.choose_spec

/-- Integer version: `A` an integer symmetric matrix, `u, v` integer vectors. Reason: map
everything to the reals by the cast ring homomorphism; the cast is injective, so `x = 0` holds
over the integers exactly when its cast is `0`, and then `symm_zero_pattern` applies. -/
theorem int_symm_zero_pattern {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n Int) (hA : A.IsSymm) (u v : n -> Int) :
    exists Z : Prod (List Nat) (List (Prod Nat Nat)),
      (forall t, Membership.mem Z.2 t -> t.2 = 2) /\
      forall k, (dotProduct u (mulVec (A ^ k) v) = 0 <-> patternAt Z k) := by
  set f : RingHom Int Real := Int.castRingHom Real
  have h := symm_zero_pattern (A.map f) (hA.map f) (fun i => f (u i)) (fun i => f (v i))
  refine Exists.intro h.choose (And.intro h.choose_spec.1 (fun k => ?_))
  -- the real-valued expression is the cast of the integer one (casts commute with matrix
  -- powers, products and dot products), so zero over `Int` is the same as zero over `Real`
  rw [<- h.choose_spec.2 k, <- Matrix.map_pow]
  have hmv : (fun i => f (mulVec (A ^ k) v i)) = mulVec ((A ^ k).map f) (fun i => f (v i)) := by
    funext i
    exact RingHom.map_mulVec f (A ^ k) v i
  have hdot : f (dotProduct u (mulVec (A ^ k) v))
      = dotProduct (fun i => f (u i)) (fun i => f (mulVec (A ^ k) v i)) :=
    RingHom.map_dotProduct f u (mulVec (A ^ k) v)
  rw [<- hmv, <- hdot]
  simp [f]

/-- `Comparison.vacancy_tail` without the zero-set oracle. For counting functions `x, y`
(in the source, `deleted m p` and `deleted m q`), if from `start` on their difference is
`u . A^k v` for an integer symmetric matrix `A`, then the offsets `k` at which `x (start + k) =
y (start + k)` have the `patternAt` form, with every progression of period 2. The
representation hypothesis is not proved for the FCC vacancy counts here. -/
theorem vacancy_tail_symm {n : Type*} [Fintype n] [DecidableEq n] (x y : Nat -> Nat)
    (start : Nat) (A : Matrix n n Int) (hA : A.IsSymm) (u v : n -> Int)
    (repr : forall k, (x (start + k) : Int) - (y (start + k) : Int)
      = dotProduct u (mulVec (A ^ k) v)) :
    exists z : Prod (List Nat) (List (Prod Nat Nat)),
      (forall t, Membership.mem z.2 t -> t.2 = 2) /\
      forall k, (x (start + k) = y (start + k) <-> patternAt z k) := by
  have h := int_symm_zero_pattern A hA u v
  refine Exists.intro h.choose (And.intro h.choose_spec.1 (fun k => ?_))
  -- at `start + k`, equality of the two counts is equivalent to their integer difference being
  -- zero; by `repr` that difference is `u . A^k v`, whose zeros the previous theorem describes
  rw [<- h.choose_spec.2 k, <- repr k, sub_eq_zero, Int.ofNat_inj]

end Connections.JaySkolem

end
