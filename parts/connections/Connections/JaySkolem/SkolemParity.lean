import Mathlib

/-!
# Skolem parity tail for symmetric matrices (B28)

Source: `Downloads/math/Comparison.lean`, theorem `Comparison.vacancy_tail`, whose docstring
says "Needs the recurrence representation and a zero-set oracle. The Lean proof does not
construct either of them." Its oracle hypothesis is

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
   The recurrence-form hypothesis is kept, in the stronger shape "the difference is
   `u . A^k v` for an integer symmetric `A`". Whether the FCC vacancy counts have that shape
   (walk counts of a finite graph, whose adjacency matrix is symmetric) is NOT proved here.

Not proved: the Skolem-Mahler-Lech theorem for general (non-symmetric) recurrences; the
symmetric case: orthogonal diagonalization gives a real power sum. Splitting into even and odd
indices makes its bases nonnegative, which is what removes the oracle.
-/

open Matrix Filter

noncomputable section

namespace Connections.JaySkolem

/-- Verbatim copy (ASCII spelling) of `Comparison.patternAt` from `Downloads/math/Comparison.lean`:
`k` is in the finite list `Z.1`, or lies on a progression `t.1, t.1 + t.2, ...` with `t` in `Z.2`. -/
def patternAt (Z : Prod (List Nat) (List (Prod Nat Nat))) (k : Nat) : Prop :=
  Membership.mem Z.1 k \/ exists t, Membership.mem Z.2 t /\ t.1 <= k /\ k % t.2 = t.1 % t.2

/-- A real power sum with nonnegative bases is eventually zero or eventually nonzero. -/
theorem powSum_dichotomy {iota : Type*} [Fintype iota] (d mu : iota -> Real)
    (hmu : forall i, 0 <= mu i) :
    (exists N, forall j, N <= j -> Finset.univ.sum (fun i => d i * mu i ^ j) = 0) \/
    (exists N, forall j, N <= j -> Not (Finset.univ.sum (fun i => d i * mu i ^ j) = 0)) := by
  classical
  set T : Finset Real := Finset.univ.image mu with hT
  set D : Real -> Real := fun x => (Finset.univ.filter (fun i => mu i = x)).sum d with hD
  have hTnn : forall x, Membership.mem T x -> 0 <= x := by
    intro x hx
    have hx' := Finset.mem_image.1 hx
    rw [<- hx'.choose_spec.2]
    exact hmu _
  have hgroup : forall j : Nat, Finset.univ.sum (fun i => d i * mu i ^ j)
      = T.sum (fun x => D x * x ^ j) := by
    intro j
    rw [<- Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := T) (g := mu)
      (fun i _ => Finset.mem_image_of_mem mu (Finset.mem_univ i))]
    apply Finset.sum_congr rfl
    intro x _
    simp only [hD, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.1 hi).2]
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
    rw [Finset.sum_ite_eq' T M (fun _ => D M), if_pos hMT] at hlim
    have hev := Filter.eventually_atTop.1 (hlim.eventually_ne hDM)
    refine Exists.intro hev.choose (fun j hj => ?_)
    have hscale : T.sum (fun x => D x * x ^ j) = M ^ j * g j := by
      simp only [hg, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      have hMj : Not (M ^ j = 0) := pow_ne_zero j (ne_of_gt hMpos)
      rw [div_pow]
      field_simp
    rw [hgroup, hscale]
    exact mul_ne_zero (pow_ne_zero j (ne_of_gt hMpos)) (hev.choose_spec j hj)

/-- Consequence of the dichotomy: eventually, `g j = 0 <-> g (j+1) = 0`. -/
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
the eigenvalues of `A`. -/
theorem symm_powSum {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n Real)
    (hA : A.IsSymm) (u v : n -> Real) :
    exists c lam : n -> Real, forall k : Nat,
      dotProduct u (mulVec (A ^ k) v) = Finset.univ.sum (fun i => c i * lam i ^ k) := by
  have hH : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hA
  set U : Matrix n n Real := (hH.eigenvectorUnitary : Matrix n n Real) with hU
  have hk : forall k : Nat, A ^ k
      = U * diagonal (fun i => hH.eigenvalues i ^ k) * star U := by
    intro k
    conv_lhs => rw [hH.spectral_theorem]
    rw [<- map_pow, diagonal_pow, Unitary.conjStarAlgAut_apply]
    congr 2
  refine Exists.intro (fun i => (vecMul u U) i * (mulVec (star U) v) i)
    (Exists.intro hH.eigenvalues (fun k => ?_))
  rw [hk, <- mulVec_mulVec, <- mulVec_mulVec, dotProduct_mulVec]
  simp only [dotProduct, mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The zero set of `k -> u . A^k v` (real symmetric `A`) is eventually periodic with period
dividing 2. -/
theorem symm_eventually_period_two {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n Real) (hA : A.IsSymm) (u v : n -> Real) :
    exists N, forall k, N <= k ->
      (dotProduct u (mulVec (A ^ k) v) = 0 <-> dotProduct u (mulVec (A ^ (k + 2)) v) = 0) := by
  have hsp := symm_powSum A hA u v
  set c := hsp.choose
  set lam := hsp.choose_spec.choose
  have hrep := hsp.choose_spec.choose_spec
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

/-- Any predicate that is eventually 2-periodic has the `patternAt` form, with every period 2. -/
theorem pattern_of_period_two (P : Nat -> Prop) (N : Nat)
    (h : forall k, N <= k -> (P k <-> P (k + 2))) :
    exists Z : Prod (List Nat) (List (Prod Nat Nat)),
      (forall t, Membership.mem Z.2 t -> t.2 = 2) /\ forall k, (P k <-> patternAt Z k) := by
  classical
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
progressions of period 2. -/
theorem symm_zero_pattern {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n Real) (hA : A.IsSymm) (u v : n -> Real) :
    exists Z : Prod (List Nat) (List (Prod Nat Nat)),
      (forall t, Membership.mem Z.2 t -> t.2 = 2) /\
      forall k, (dotProduct u (mulVec (A ^ k) v) = 0 <-> patternAt Z k) := by
  have h := symm_eventually_period_two A hA u v
  exact pattern_of_period_two _ h.choose h.choose_spec

/-- Integer version: `A` an integer symmetric matrix, `u, v` integer vectors. -/
theorem int_symm_zero_pattern {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n Int) (hA : A.IsSymm) (u v : n -> Int) :
    exists Z : Prod (List Nat) (List (Prod Nat Nat)),
      (forall t, Membership.mem Z.2 t -> t.2 = 2) /\
      forall k, (dotProduct u (mulVec (A ^ k) v) = 0 <-> patternAt Z k) := by
  set f : RingHom Int Real := Int.castRingHom Real
  have h := symm_zero_pattern (A.map f) (hA.map f) (fun i => f (u i)) (fun i => f (v i))
  refine Exists.intro h.choose (And.intro h.choose_spec.1 (fun k => ?_))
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
`u . A^k v` for an integer symmetric matrix `A`, then the agreement set from `start` on has the
`patternAt` form, with every progression of period 2. The representation hypothesis is not
proved for the FCC vacancy counts here. -/
theorem vacancy_tail_symm {n : Type*} [Fintype n] [DecidableEq n] (x y : Nat -> Nat)
    (start : Nat) (A : Matrix n n Int) (hA : A.IsSymm) (u v : n -> Int)
    (repr : forall k, (x (start + k) : Int) - (y (start + k) : Int)
      = dotProduct u (mulVec (A ^ k) v)) :
    exists z : Prod (List Nat) (List (Prod Nat Nat)),
      (forall t, Membership.mem z.2 t -> t.2 = 2) /\
      forall k, (x (start + k) = y (start + k) <-> patternAt z k) := by
  have h := int_symm_zero_pattern A hA u v
  refine Exists.intro h.choose (And.intro h.choose_spec.1 (fun k => ?_))
  rw [<- h.choose_spec.2 k, <- repr k, sub_eq_zero, Int.ofNat_inj]

end Connections.JaySkolem

end
