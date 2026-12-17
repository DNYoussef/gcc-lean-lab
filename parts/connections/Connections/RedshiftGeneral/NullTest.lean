import Connections.RedshiftGeneral.ExpZeros

/-!
# The five-redshift null test for any grid (I26, general case)

Sources (data, read for the statements only).

* The project's private cosmology notes (not published): `H(z)^2` is a positive sum of
  `exp(p t)` with `t = log(1+z)` and `p = 3(1+w)`. Define W(p) = sum_i b_i exp(p t_i), choose
  b_5 = 1 and impose W(0) = W'(0) = W(3) = W'(3) = 0. The notes claim that the statistic
  sum_i b_i H(z_i)^2 is nonnegative for every mixture in this class, that the two double roots
  account for all zeros, and that pure pressureless matter plus a cosmological constant gives
  zero.
* The project's private ideas notes (not published), five-observation cosmology test: the sign
  argument is the zero count for exponential sums (two double zeros use all four zeros of a
  five-term sum).

`Connections.Track1A.RedshiftWitness` proves the corresponding statements, with exact rational
weights, for one fixed geometric grid (`1 + z_i = (6/5)^i`). Here the grid is arbitrary:
`t : Fin 5 -> Real` is any strictly
increasing list of log-redshifts `t_i = log(1 + z_i)` (0-based indices, so the source's `b_5` is
`b 4`). `W(p)` is `expSum b t p = sum_i b i * exp (p * t i)` and `W'(p)` is
`expSum (fun i => b i * t i) t p` (`hasDerivAt_expSum`).

Proved:
* `weightMatrix_det_ne_zero`: the 4 x 4 linear system for `b 0 .. b 3` (given `b 4`) has nonzero
  determinant; `weights_existsUnique`: exactly one `b` with `b 4 = 1` satisfies the four null
  conditions. Only injectivity of `t` is used here.
* `null_matter_lambda`: for those weights, `H^2 = Om exp(3 t) + OL exp(0 t)` gives statistic `0`
  for all real amplitudes.
* `null_pos`, `null_nonneg`, `null_eq_zero_iff`: for strictly increasing `t` and weights satisfying
  all four null conditions with `b 4 > 0` (in particular `b 4 = 1`), `W(p) > 0` for every `p`
  other than `0` and `3`, so `W >= 0` and its zero set is exactly
  `{0, 3}`.
* `null_statistic_nonneg`: under the same hypotheses, every finite mixture
  `H^2 = sum_k c_k exp(p_k t)` with all `c_k >= 0`
  and arbitrary real `p_k` (so phantom components `p_k < 0` are included) gives a nonnegative
  statistic `sum_i b_i H^2(t_i)`.

Not proved: the source's remark that evolving dark energy can make the statistic negative, any
statement about noise, radiation, curvature or the printed decimal weights. The zero count is
used through `coeff_zero_of_zeros` (distinct zeros) plus `dropped_zero_of_double` (a double zero
of `W` is a zero of the next Rolle sum); no general multiplicity-counting theorem is stated.

Idea of the argument. Write `W(x) = sum_i b_i exp(x t_i)` (five terms) and `h(x) = W(x) exp(-x t_0)`.
The first term of `h` is constant, so its derivative `G = h'` is a four-term exponential sum with
exponents `t_i - t_0` (`i = 1 .. 4`). Two facts drive everything.
(1) Zero count: an `m`-term exponential sum with distinct exponents and `m` distinct zeros has all
coefficients zero. Proof (in `ExpZeros`), by induction on `m`: multiply by `exp(-x s_0)`, with `s_0`
the first exponent, which keeps the zeros (the multiplier is positive) and makes the first term
constant; differentiate, which removes that term and, by Rolle's theorem (between two zeros of a
differentiable function lies a zero of its derivative), leaves an `(m-1)`-term sum with a zero in
each of the `m - 1` gaps. Induction makes each remaining coefficient times its nonzero exponent
difference zero, and one original zero then forces the first coefficient to vanish too.
(2) If `W(a) = W'(a) = 0` then `G(a) = 0`, since `h' = exp(-x t_0) (W' - t_0 W)`.
Step A: the four null conditions are a 4 x 4 linear system for `b 0 .. b 3`. A kernel vector gives a
four-term sum with `W` and `W'` zero at `0` and `3`; its shifted derivative is a three-term sum
with zeros at `0`, `3` and (Rolle) one point between, so by (1) its coefficients vanish, and the
value at `0` kills the remaining coefficient. The matrix is invertible, so the weights exist and are
unique. Step B: `G` has zeros at `0` and `3` by (2) and at one point `r` strictly between (Rolle for
`h`). A fourth distinct zero would force all four coefficients of `G` to vanish, but its last
coefficient `b 4 (t 4 - t 0)` is positive; so `0, r, 3` are all its zeros. An extra zero of `W` would
give, by Rolle, an extra zero of `G` outside `{0, r, 3}` (or two in `(0, 3)` on opposite sides of
the extra zero, both forced to equal `r`), so the zeros of `W` are only `0` and `3`.
Step C (sign): divide `W(x)` by `exp(x t_4)`; the result tends to `b 4 > 0` as `x` tends to
infinity, since every other exponent difference `t_i - t_4` is negative. With no zero beyond `3`,
continuity gives positivity on `(3, infinity)`. If `W` were negative somewhere in `(0, 3)` it would
be negative throughout (no zeros there). Then `h(r) < 0 = h(3) < h(4)`, so the mean value theorem
gives a point with `G > 0` in each of `(r, 3)` and `(3, 4)`; `G` is continuous with no zero in
either open interval, so it is positive on both. Hence `3` is a local minimum of `G` with value
`0`. Then `G'(3) = 0` too, so the next shifted derivative (three terms) vanishes at `3`, and also
in each gap `(0, r)` and `(r, 3)`: three distinct zeros of a three-term sum with nonzero last
coefficient, impossible. Once `(0, 3)` is known positive the same argument at `0`, with
`h(-1) < h(0) < h(r)`, rules out negativity on `(-infinity, 0)`.
Step D: a nonnegative combination
of values `W(p_k) >= 0` is nonnegative, which is the mixture statement.
Informally, by the classical multiplicity bound: both zeros have order at least two and together at
most four, so each has order exactly two; the leading Taylor term at each is a nonzero multiple of
a square, which has the same sign on both sides, so the sign is fixed by the behaviour at infinity.

Comparison with the published route. The zero-count lemma (1) is known: [Li2026] (Lemma 2.1 in
Section 2.1, the part we read) states that a sum of `N` exponentials with distinct real exponents
and not all coefficients zero has at most `N - 1` real zeros, counted with multiplicity. It calls
the bound classical and sketches the same proof: in the constant-coefficient case, multiply by an
exponential to make one term constant, differentiate to remove that term, and use Rolle's theorem
for the induction. `ExpZeros` uses the same multiply, differentiate and Rolle induction to count
distinct zero locations; a listed zero where the derivative also vanishes is handled by hand through
`dropped_zero_of_double`. The proof of [Li2026, Theorem 2.2] also discusses the ordered pairs
`exp(-c x)` and `x exp(-c x)` for several distinct constants `c`, and calls that family an extended
complete Chebyshev system on `[0, infinity)`: each initial segment of `m` functions has at most `m -
1` zeros counted with multiplicity for any combination with coefficients not all zero. For the
weights and sign theorems here the direct comparison uses Lemma 2.1 on plain exponential sums:
prescribing zeros of order at least two at `0` and `3` exceeds the allowance of three for four terms
and exhausts the allowance of four for five terms. We did not find either theorem stated in the
sources consulted, so the sign argument by touching (mean value theorem, then the distinct-zero
bound for the next shifted derivative) and the invertibility of the weight matrix are compared with
no published proof that we read. For interpolation data numbering exactly the dimension of the
function space, [AliPales2024, Lemma 3.1, condition (12)] gives unique solvability when the
determinant of the prescribed basis values and derivatives is nonzero; its Examples 3.8 to 3.10
compute determinants for specific operators. This is a statement about our search only. Both
theorems sit close to the standard theory of extended Chebyshev systems, so a textbook treatment of
that theory, which we did not open, may well contain them.

References consulted for this comparison
* [Li2026] Ruijie Li, "Certified minimax normal-scale mixtures for the logistic-normal integral",
  arXiv:2611.32270, 2026.
* [AliPales2024] Ali Hasan Ali and Zsolt Pales, "Hermite-type interpolation in terms of exponential
  polynomials", arXiv:2412.07925, 2024.
-/

open Finset

noncomputable section

namespace Connections.RedshiftGeneral

/-- The four null conditions `W(0) = W'(0) = W(3) = W'(3) = 0`, where
`W(p) = sum_i b i * exp (p * t i)` and `W'` is the sum with coefficients `b i * t i`. They require
vanishing to at least second order at both `0` and `3`. -/
def NullConds {n : Nat} (t b : Fin n -> Real) : Prop :=
  expSum b t 0 = 0 /\ expSum (fun i => b i * t i) t 0 = 0 /\
    expSum b t 3 = 0 /\ expSum (fun i => b i * t i) t 3 = 0

/-- Coefficient of `b_i` in the four null conditions, at log-redshift `x`: the four numbers
`1`, `x`, `exp(3x)`, `x exp(3x)` (the values of `exp(px)` and of `x exp(px)` at `p = 0, 3`). -/
def row (x : Real) : Fin 4 -> Real := ![1, x, Real.exp (3 * x), x * Real.exp (3 * x)]

/-- The four null conditions written as homogeneous linear equations in the weights. -/
def NullSystem {n : Nat} (t b : Fin n -> Real) : Prop :=
  forall k : Fin 4, Finset.sum univ (fun i => b i * row (t i) k) = 0

/-- The two descriptions of the null conditions agree: unfold `expSum` and read off one equation
per row. This lets us treat the conditions as a linear system (a matrix equation) below. -/
theorem nullConds_iff {n : Nat} (t b : Fin n -> Real) : NullConds t b <-> NullSystem t b := by
  constructor
  . intro h k
    fin_cases k
    . simpa [row, expSum] using h.1
    . simpa [row, expSum] using h.2.1
    . simpa [row, expSum] using h.2.2.1
    . simpa [row, expSum, mul_assoc] using h.2.2.2
  . intro h
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . simpa [row, expSum] using h 0
    . simpa [row, expSum] using h 1
    . simpa [row, expSum] using h 2
    . simpa [row, expSum, mul_assoc] using h 3

/-- Three pairwise different reals, listed as `![a, b, c]`, form an injective list; used to feed
three distinct zeros to `coeff_zero_of_zeros`. -/
theorem inj3 {a b c : Real} (h1 : Not (a = b)) (h2 : Not (a = c)) (h3 : Not (b = c)) :
    Function.Injective ![a, b, c] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Four pairwise different reals, listed as `![a, b, c, d]`, form an injective list; the
four-zero analogue of `inj3`. -/
theorem inj4 {a b c d : Real} (h1 : Not (a = b)) (h2 : Not (a = c)) (h3 : Not (a = d))
    (h4 : Not (b = c)) (h5 : Not (b = d)) (h6 : Not (c = d)) :
    Function.Injective ![a, b, c, d] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- For four distinct exponents, vanishing of the sum and its derivative at both `0` and `3` forces
every coefficient to be zero: the only `v` satisfying the four null conditions is `v = 0`. The
proof multiplies the four-term sum `F` by `exp(-x s_0)` (making the first term constant) and
differentiates; the three-term result vanishes at `0`, at `3` and at a point strictly between,
so its coefficients all vanish. -/
theorem four_terms_null (s v : Fin 4 -> Real) (hs : Function.Injective s) (h : NullConds s v) :
    v = 0 := by
  have h0 := h.1
  have h1 := h.2.1
  have h3 := h.2.2.1
  have h4 := h.2.2.2
  -- the shifted four-term sum still vanishes at `0` and `3`; Rolle gives a point `r` strictly
  -- between them where its three-term derivative vanishes
  choose r hr0 hr3 hr using rolle_shift v s (by norm_num : (0 : Real) < 3) h0 h3
  -- at each endpoint both the sum and its derivative vanish, so by the product rule the derivative
  -- of the shifted sum vanishes there; with `r` these are three distinct zeros of a three-term
  -- sum, so all its coefficients vanish
  have hd : dropC v s = 0 := by
    refine coeff_zero_of_zeros (dropC v s) (dropL s) ![0, r, 3] (dropL_injective hs)
      (inj3 (by intro e; linarith) (by norm_num) (by intro e; linarith)) fun j => ?_
    fin_cases j
    . exact dropped_zero_of_double v s h0 h1
    . exact hr
    . exact dropped_zero_of_double v s h3 h4
  -- each later coefficient is multiplied by a nonzero exponent difference, so it is zero; at
  -- `x = 0` every exponential is `1`, so the sum is now just the first coefficient, zero too
  exact coeff_zero_of_dropC hs hd h0

/-- The weight matrix of the 4 x 4 system for `b 0 .. b 3` once `b 4` is fixed: column `i` holds
the coefficients of `b i` (`i < 4`) in the four null conditions. -/
def weightMatrix (t : Fin 5 -> Real) : Matrix (Fin 4) (Fin 4) Real :=
  Matrix.of fun k i => row (t i.castSucc) k

/-- Matrix-vector product with `weightMatrix` is the left-hand side of `NullSystem` restricted to
the first four weights: the dot product runs over indices `0` to `3`, and commutativity of
multiplication puts `v i` first in each summand. -/
theorem weightMatrix_mulVec (t : Fin 5 -> Real) (v : Fin 4 -> Real) (k : Fin 4) :
    Matrix.mulVec (weightMatrix t) v k = Finset.sum univ (fun i => v i * row (t i.castSucc) k) := by
  simp [weightMatrix, Matrix.mulVec, dotProduct, mul_comm]

/-- The weight system is invertible for any five distinct log-redshifts. Reason: a singular
square matrix has a nonzero null vector; that vector would satisfy the null conditions on the first
four log-redshifts, and `four_terms_null` says only the zero vector does. Only the first four
`t i` need be distinct; the hypothesis is stated for all five. -/
theorem weightMatrix_det_ne_zero (t : Fin 5 -> Real) (ht : Function.Injective t) :
    Not ((weightMatrix t).det = 0) := by
  intro hdet
  choose v hv hMv using Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hv
  -- `v` satisfies the null conditions for the four exponents `t 0 .. t 3`, so it is zero
  refine four_terms_null (fun i => t i.castSucc) v (ht.comp (Fin.castSucc_injective _)) ?_
  rw [nullConds_iff]
  intro k
  have hk := congrFun hMv k
  rw [weightMatrix_mulVec] at hk
  simpa using hk

/-- The null-test weights exist and are unique: exactly one `b` with `b 4 = 1` (the source's
`b_5 = 1`) satisfies `W(0) = W'(0) = W(3) = W'(3) = 0`. Existence: move the known `b 4 = 1` term
to the right-hand side and solve the invertible 4 x 4 system. Uniqueness: the difference of two
solutions has last entry zero and satisfies the null conditions, so it is zero by `four_terms_null`.
Only injectivity of `t` is used. -/
theorem weights_existsUnique (t : Fin 5 -> Real) (ht : Function.Injective t) :
    ExistsUnique fun b : Fin 5 -> Real => b 4 = 1 /\ NullConds t b := by
  have hdet := weightMatrix_det_ne_zero t ht
  -- right-hand side: minus the contribution of the fixed last weight `b 4 = 1`
  let rhs : Fin 4 -> Real := fun k => -row (t (Fin.last 4)) k
  let v := Matrix.mulVec (Inv.inv (weightMatrix t)) rhs
  have hv : Matrix.mulVec (weightMatrix t) v = rhs := by
    simp only [v, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
  -- split the sum for any five-entry `d` into the matrix applied to its first four entries and
  -- the last contribution `d 4 * row (t 4)`
  have hsplit : forall (d : Fin 5 -> Real) (k : Fin 4),
      Finset.sum univ (fun i => d i * row (t i) k)
        = Matrix.mulVec (weightMatrix t) (fun i => d i.castSucc) k
          + d (Fin.last 4) * row (t (Fin.last 4)) k := by
    intro d k
    rw [Fin.sum_univ_castSucc, weightMatrix_mulVec]
  -- existence: append `b 4 = 1` to the solution `v` of the 4 x 4 system
  refine ExistsUnique.intro (@Fin.snoc 4 (fun _ => Real) v 1) ?_ ?_
  . refine And.intro (@Fin.snoc_last 4 (fun _ => Real) 1 v) ?_
    rw [nullConds_iff]
    intro k
    rw [hsplit]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul, hv, rhs, neg_add_cancel]
  -- uniqueness: the first four entries of `b'` and `v` solve the same system (both full
  -- solutions have fifth entry `1`), so their difference lies in the kernel
  . intro b' hb'
    have hb4 : b' (Fin.last 4) = 1 := hb'.1
    have hsys := (nullConds_iff t b').1 hb'.2
    have hker : (fun i => b' i.castSucc - v i) = 0 := by
      refine four_terms_null (fun i => t i.castSucc) _ (ht.comp (Fin.castSucc_injective _)) ?_
      rw [nullConds_iff]
      intro k
      have e1 := hsys k
      rw [hsplit, hb4, one_mul] at e1
      have e2 := congrFun hv k
      rw [weightMatrix_mulVec] at e1 e2
      simp only [sub_mul, sum_sub_distrib]
      simp only [rhs] at e2
      beta_reduce at e1 e2
      linarith
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    . rw [hb4, Fin.snoc_last]
    . rw [Fin.snoc_castSucc]
      exact sub_eq_zero.1 (congrFun hker j)

/-- Matter plus a cosmological constant (`p = 3` and `p = 0`) gives statistic zero, for any real
amplitudes `Om`, `OL`: the statistic is `Om * W(3) + OL * W(0)` and both values vanish by the null
conditions. Needs no sign or ordering assumption on `t`. -/
theorem null_matter_lambda {n : Nat} (t b : Fin n -> Real) (hW : NullConds t b) (Om OL : Real) :
    Finset.sum univ (fun i => b i * (Om * Real.exp (3 * t i) + OL * Real.exp (0 * t i))) = 0 := by
  have e : Finset.sum univ (fun i => b i * (Om * Real.exp (3 * t i) + OL * Real.exp (0 * t i)))
      = Om * expSum b t 3 + OL * expSum b t 0 := by
    simp only [expSum, mul_sum, <- sum_add_distrib]
    refine sum_congr rfl fun i _ => by ring
  rw [e, hW.1, hW.2.2.1]
  ring

/-- Main sign theorem: with `t` strictly increasing, `b 4 > 0` and the four null conditions,
`W(p) > 0` for every `p` other than `0` and `3`. Why: Rolle's theorem for the shifted sum rules out
any further zero of `W`. Positivity starts to the right of `3`, where the term with the largest
exponent decides the sign for large `p`. A negative interval on the left of `3` or of `0` would
force a local minimum of the first shifted derivative `G` at `3` or `0`; that gives a third
distinct zero of the next shifted derivative, a three-term sum with a nonzero last coefficient. -/
theorem null_pos (t b : Fin 5 -> Real) (ht : StrictMono t) (hb : 0 < b 4) (hW : NullConds t b)
    (p : Real) (hp0 : Not (p = 0)) (hp3 : Not (p = 3)) : 0 < expSum b t p := by
  have hW0 := hW.1
  have hW1 := hW.2.1
  have hW3 := hW.2.2.1
  have hW4 := hW.2.2.2
  have tinj := ht.injective
  have muinj : Function.Injective (dropL t) := dropL_injective tinj
  have muinj2 : Function.Injective (dropL (dropL t)) := dropL_injective muinj
  have hWc : Continuous (expSum b t) := continuous_expSum b t
  have hGc : Continuous (expSum (dropC b t) (dropL t)) := continuous_expSum _ _
  -- the shifted sum `h(x) = W(x) exp(-x t_0)` has the same sign as `W` (exp is positive); its
  -- derivative is the four-term sum `G = expSum (dropC b t) (dropL t)`; `G` is `h'`, not `W'`
  have hs : forall x, expSum b (shiftL t) x = expSum b t x * Real.exp (x * -t 0) :=
    fun x => expSum_shift b t x
  -- each double zero of `W` is a zero of `G`
  have G0 : expSum (dropC b t) (dropL t) 0 = 0 := dropped_zero_of_double b t hW0 hW1
  have G3 : expSum (dropC b t) (dropL t) 3 = 0 := dropped_zero_of_double b t hW3 hW4
  -- the last coefficient of `G` is `b 4 * (t 4 - t 0)`, nonzero since `b 4 > 0` and `t` is increasing
  have beta3 : Not (dropC b t 3 = 0) := by
    show Not (b 4 * (t 4 - t 0) = 0)
    refine mul_ne_zero (ne_of_gt hb) (sub_ne_zero.2 fun e => ?_)
    exact absurd (tinj e) (by decide)
  -- the smallest exponent of `G` is `t 1 - t 0`: multiply `G` by `exp(-x (t 1 - t 0))` and
  -- differentiate to get the next three-term sum, whose last coefficient is
  -- `dropC b t 3 * (t 4 - t 1)`, nonzero by `beta3` and distinctness of `t 4` and `t 1`
  have kappa2 : Not (dropC (dropC b t) (dropL t) 2 = 0) := by
    show Not (dropC b t 3 * (t 4 - t 0 - (t 1 - t 0)) = 0)
    refine mul_ne_zero beta3 fun e => ?_
    have e' : t 4 = t 1 := by linarith
    exact absurd (tinj e') (by decide)
  -- `G` cannot have four distinct zeros, nor can the next sum have three: the zero count would
  -- make its (nonzero) last coefficient vanish
  have no4 : forall z : Fin 4 -> Real, Function.Injective z ->
      (forall j, expSum (dropC b t) (dropL t) (z j) = 0) -> False :=
    fun z hz hzero => beta3 (congrFun (coeff_zero_of_zeros _ _ z muinj hz hzero) 3)
  have no3 : forall z : Fin 3 -> Real, Function.Injective z ->
      (forall j, expSum (dropC (dropC b t) (dropL t)) (dropL (dropL t)) (z j) = 0) -> False :=
    fun z hz hzero => kappa2 (congrFun (coeff_zero_of_zeros _ _ z muinj2 hz hzero) 2)
  -- `h` vanishes at `0` and `3`, so Rolle gives `r` in `(0, 3)` with `G(r) = 0`
  choose r hr0 hr3 hGr using rolle_shift b t (by norm_num : (0 : Real) < 3) hW0 hW3
  -- the three known zeros `0`, `r`, `3` exhaust the zeros of `G` (by `no4`)
  have Gz : forall z, expSum (dropC b t) (dropL t) z = 0 -> z = 0 \/ z = r \/ z = 3 := by
    intro z hz
    by_contra hne
    push_neg at hne
    refine no4 ![0, r, 3, z] (inj4 (by intro e; linarith) (by norm_num) (fun e => hne.1 e.symm)
      (by intro e; linarith) (fun e => hne.2.1 e.symm) (fun e => hne.2.2 e.symm)) fun j => ?_
    fin_cases j
    . exact G0
    . exact hGr
    . exact G3
    . exact hz
  -- zero set of `W` is `{0, 3}`: an extra zero outside `[0, 3]` gives, by Rolle, a zero of `G`
  -- outside `[0, 3]`; an extra zero `x` in `(0, 3)` gives a zero of `G` in each of `(0, x)` and
  -- `(x, 3)`, both forced to equal `r`, impossible since the intervals are disjoint
  have Wz : forall x, expSum b t x = 0 -> x = 0 \/ x = 3 := by
    intro x hx
    by_contra hne
    push_neg at hne
    rcases lt_trichotomy x 0 with hlt | heq | hgt
    . choose z hz1 hz2 hz using rolle_shift b t hlt hx hW0
      rcases Gz z hz with e | e | e <;> linarith
    . exact hne.1 heq
    . rcases lt_or_gt_of_ne hne.2 with h3 | h3
      . choose z1 hz1 hz1' hz1z using rolle_shift b t hgt hW0 hx
        choose z2 hz2 hz2' hz2z using rolle_shift b t h3 hx hW3
        rcases Gz z1 hz1z with e | e | e <;> rcases Gz z2 hz2z with e' | e' | e' <;> linarith
      . choose z hz1 hz2 hz using rolle_shift b t h3 hW3 hx
        rcases Gz z hz with e | e | e <;> linarith
  -- a continuous function that is positive at `a` and has no zero on the closed interval joining
  -- `a` and `x` is positive at `x`, by the intermediate value theorem
  have keep : forall f : Real -> Real, Continuous f -> forall a x, 0 < f a ->
      (forall y, (a <= y /\ y <= x) \/ (x <= y /\ y <= a) -> Not (f y = 0)) -> 0 < f x := by
    intro f hf a x ha hno
    by_contra hx
    have hm := intermediate_value_uIcc (a := a) (b := x) hf.continuousOn
      (Set.mem_uIcc.2 (Or.inr (And.intro (not_lt.1 hx) ha.le)))
    rw [Set.mem_image] at hm
    choose y hy hfy using hm
    exact hno y (Set.mem_uIcc.1 hy) hfy
  -- touching: let `q` be `0` or `3`. At a local minimum of `G` there, `G(q) = 0` and (Fermat)
  -- `G'(q) = 0`, so the next shifted derivative of `G` (three terms) vanishes at `q`. Rolle for
  -- `G` (multiplied by `exp(-x (t_1 - t_0))`, which keeps its zeros `0`, `r`, `3`) gives one more
  -- zero in `(0, r)` and one in `(r, 3)` by Rolle. Three distinct zeros would force all three
  -- coefficients to vanish, contradicting `kappa2`, which says the last one is nonzero
  have touch : forall q, (q = 0 \/ q = 3) ->
      IsLocalMin (expSum (dropC b t) (dropL t)) q -> False := by
    intro q hq hmin
    have hd := hmin.hasDerivAt_eq_zero (hasDerivAt_expSum (dropC b t) (dropL t) q)
    have hGq : expSum (dropC b t) (dropL t) q = 0 := by
      rcases hq with e | e <;> rw [e]
      . exact G0
      . exact G3
    have hKq := dropped_zero_of_double (dropC b t) (dropL t) hGq hd
    choose z1 hz1 hz1' hK1 using rolle_shift (dropC b t) (dropL t) hr0 G0 hGr
    choose z2 hz2 hz2' hK2 using rolle_shift (dropC b t) (dropL t) hr3 hGr G3
    refine no3 ![z1, z2, q] (inj3 (by intro e; linarith) ?_ ?_) fun j => ?_
    . rcases hq with e | e <;> intro e' <;> linarith
    . rcases hq with e | e <;> intro e' <;> linarith
    . fin_cases j
      . exact hK1
      . exact hK2
      . exact hKq
  have Gc := hGc
  -- (3, infinity): `W` is positive at some `R > 3` (last coefficient positive, largest exponent),
  -- has no zero beyond `3`, so by the intermediate value theorem it stays positive
  choose R hR hWR using exists_pos_large b t ht hb 3
  have pos3 : forall x, 3 < x -> 0 < expSum b t x := by
    intro x hx
    refine keep (expSum b t) hWc R x hWR fun y hy hy0 => ?_
    rcases Wz y hy0 with e | e <;> rcases hy with hy | hy <;> linarith [hy.1, hy.2]
  -- (0, 3): if `W` is nonpositive somewhere here, it has no zero in `(0, 3)`, so it is negative
  -- throughout. Then `h(r) < 0 = h(3) < h(4)` (as `W(4) > 0`), so the mean value theorem gives one
  -- point with `G > 0` in each of `(r, 3)` and `(3, 4)`; `G` is continuous with no zero in either
  -- open interval, so it is positive throughout both. With `G(3) = 0`, `3` is a local minimum of
  -- `G`, contradicting `touch`
  have pos03 : forall x, 0 < x -> x < 3 -> 0 < expSum b t x := by
    by_contra hcon
    push_neg at hcon
    choose q hq0 hq3 hWq using hcon
    have hWq' : expSum b t q < 0 := lt_of_le_of_ne hWq fun e => by
      rcases Wz q e with e' | e' <;> linarith
    have neg03 : forall x, 0 < x -> x < 3 -> expSum b t x < 0 := by
      intro x hx0 hx3
      have hk : 0 < -expSum b t x := keep (fun y => -expSum b t y) hWc.neg q x
        (show 0 < -expSum b t q by linarith) fun y hy hy0 => by
        have hy0' : expSum b t y = 0 := neg_eq_zero.1 hy0
        rcases Wz y hy0' with e | e <;> rcases hy with hy | hy <;> linarith [hy.1, hy.2]
      linarith
    choose a1 ha1 ha1' hGa1 using mvt_shift b t hr3
    choose a2 ha2 ha2' hGa2 using mvt_shift b t (by norm_num : (3 : Real) < 4)
    have hGa1p : 0 < expSum (dropC b t) (dropL t) a1 := by
      rw [hGa1, hs, hs, hW3, zero_mul]
      refine div_pos ?_ (by linarith)
      have := mul_neg_of_neg_of_pos (neg03 r hr0 hr3) (Real.exp_pos (r * -t 0))
      linarith
    have hGa2p : 0 < expSum (dropC b t) (dropL t) a2 := by
      rw [hGa2, hs, hs, hW3, zero_mul]
      refine div_pos ?_ (by norm_num)
      have := mul_pos (pos3 4 (by norm_num)) (Real.exp_pos (4 * -t 0))
      linarith
    apply touch 3 (Or.inr rfl)
    refine Filter.eventually_of_mem (Ioo_mem_nhds hr3 (by norm_num : (3 : Real) < 4)) ?_
    intro x hx
    rw [G3]
    rcases lt_trichotomy x 3 with hlt | heq | hgt
    . refine le_of_lt (keep (expSum (dropC b t) (dropL t)) Gc a1 x hGa1p fun y hy hy0 => ?_)
      rcases Gz y hy0 with e | e | e <;> rcases hy with hy | hy <;> linarith [hy.1, hy.2, hx.1]
    . simp [heq, G3]
    . refine le_of_lt (keep (expSum (dropC b t) (dropL t)) Gc a2 x hGa2p fun y hy hy0 => ?_)
      rcases Gz y hy0 with e | e | e <;> rcases hy with hy | hy <;> linarith [hy.1, hy.2, hx.1]
  -- (-infinity, 0): same argument at `0`. If `W` is nonpositive somewhere left of `0`, it is
  -- negative throughout, so `h(-1) < 0 = h(0) < h(r)` (using `pos03`). The mean value theorem
  -- gives one point with `G > 0` in each of `(-1, 0)` and `(0, r)`, and continuity with no zeros
  -- extends this to both intervals. With `G(0) = 0`, this contradicts `touch` at `0`
  have pos0 : forall x, x < 0 -> 0 < expSum b t x := by
    by_contra hcon
    push_neg at hcon
    choose q hq0 hWq using hcon
    have hWq' : expSum b t q < 0 := lt_of_le_of_ne hWq fun e => by
      rcases Wz q e with e' | e' <;> linarith
    have neg0 : forall x, x < 0 -> expSum b t x < 0 := by
      intro x hx0
      have hk : 0 < -expSum b t x := keep (fun y => -expSum b t y) hWc.neg q x
        (show 0 < -expSum b t q by linarith) fun y hy hy0 => by
        have hy0' : expSum b t y = 0 := neg_eq_zero.1 hy0
        rcases Wz y hy0' with e | e <;> rcases hy with hy | hy <;> linarith [hy.1, hy.2]
      linarith
    choose a1 ha1 ha1' hGa1 using mvt_shift b t (by norm_num : (-1 : Real) < 0)
    choose a2 ha2 ha2' hGa2 using mvt_shift b t hr0
    have hGa1p : 0 < expSum (dropC b t) (dropL t) a1 := by
      rw [hGa1, hs, hs, hW0, zero_mul]
      refine div_pos ?_ (by norm_num)
      have := mul_neg_of_neg_of_pos (neg0 (-1) (by norm_num)) (Real.exp_pos (-1 * -t 0))
      linarith
    have hGa2p : 0 < expSum (dropC b t) (dropL t) a2 := by
      rw [hGa2, hs, hs, hW0, zero_mul]
      refine div_pos ?_ (by linarith)
      have := mul_pos (pos03 r hr0 hr3) (Real.exp_pos (r * -t 0))
      linarith
    apply touch 0 (Or.inl rfl)
    refine Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num : (-1 : Real) < 0) hr0) ?_
    intro x hx
    rw [G0]
    rcases lt_trichotomy x 0 with hlt | heq | hgt
    . refine le_of_lt (keep (expSum (dropC b t) (dropL t)) Gc a1 x hGa1p fun y hy hy0 => ?_)
      rcases Gz y hy0 with e | e | e <;> rcases hy with hy | hy <;> linarith [hy.1, hy.2, hx.2]
    . simp [heq, G0]
    . refine le_of_lt (keep (expSum (dropC b t) (dropL t)) Gc a2 x hGa2p fun y hy hy0 => ?_)
      rcases Gz y hy0 with e | e | e <;> rcases hy with hy | hy <;> linarith [hy.1, hy.2, hx.2]
  rcases lt_trichotomy p 0 with hlt | heq | hgt
  . exact pos0 p hlt
  . exact absurd heq hp0
  . rcases lt_trichotomy p 3 with h3 | h3 | h3
    . exact pos03 p hgt h3
    . exact absurd h3 hp3
    . exact pos3 p h3

/-- `W >= 0` everywhere: positive off `{0, 3}` by `null_pos`, zero at `0` and `3` by the null
conditions. Hypotheses: `t` strictly increasing, `b 4 > 0` and the four null conditions. -/
theorem null_nonneg (t b : Fin 5 -> Real) (ht : StrictMono t) (hb : 0 < b 4) (hW : NullConds t b)
    (p : Real) : 0 <= expSum b t p := by
  by_cases h0 : p = 0
  . rw [h0, hW.1]
  . by_cases h3 : p = 3
    . rw [h3, hW.2.2.1]
    . exact le_of_lt (null_pos t b ht hb hW p h0 h3)

/-- For strictly increasing `t` and weights satisfying the four null conditions with `b 4 > 0`, the
zero set of `W` is exactly `{0, 3}` (the source claims the two double roots account for all
zeros). `W(0) = W(3) = 0` come from the null conditions and every other `p` gives `W(p) > 0` by
`null_pos`. The null conditions also give `W'(0) = W'(3) = 0`; that is a hypothesis here, not part
of the conclusion. -/
theorem null_eq_zero_iff (t b : Fin 5 -> Real) (ht : StrictMono t) (hb : 0 < b 4)
    (hW : NullConds t b) (p : Real) : expSum b t p = 0 <-> p = 0 \/ p = 3 := by
  constructor
  . intro h
    by_contra hne
    push_neg at hne
    exact absurd h (ne_of_gt (null_pos t b ht hb hW p hne.1 hne.2))
  . intro h
    rcases h with e | e <;> rw [e]
    . exact hW.1
    . exact hW.2.2.1

/-- The statistic sum_i b_i H(z_i)^2 is nonnegative for every mixture in this class: for any
finite family of components `H^2(t) = sum_k c_k exp(p_k t)` with every `c_k >= 0` and any real
`p_k`. Why: swap the two finite sums to get `sum_k c_k W(p_k)`, and each term is a product of
nonnegatives (`c_k >= 0` and `W(p_k) >= 0` by `null_nonneg`). The weights satisfy the null
conditions with `t` strictly increasing and `b 4 > 0`; each `c_k` is nonnegative and each exponent
`p_k` is any real number, including `0` and `3`. -/
theorem null_statistic_nonneg (t b : Fin 5 -> Real) (ht : StrictMono t) (hb : 0 < b 4)
    (hW : NullConds t b) {iota : Type*} [Fintype iota] (c p : iota -> Real)
    (hc : forall k, 0 <= c k) :
    0 <= Finset.sum univ (fun i : Fin 5 =>
      b i * Finset.sum univ (fun k => c k * Real.exp (p k * t i))) := by
  have e : Finset.sum univ (fun i : Fin 5 =>
        b i * Finset.sum univ (fun k => c k * Real.exp (p k * t i)))
      = Finset.sum univ (fun k => c k * expSum b t (p k)) := by
    simp only [expSum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
  rw [e]
  exact sum_nonneg fun k _ => mul_nonneg (hc k) (null_nonneg t b ht hb hW (p k))

/-- For strictly increasing `t`, there is a unique vector `b` with `b 4 = 1` satisfying the four null
conditions. With these weights, the matter-plus-cosmological-constant statistic vanishes for all
real amplitudes, and `W` is nonnegative with zero set exactly `{0, 3}`. -/
theorem null_test (t : Fin 5 -> Real) (ht : StrictMono t) :
    exists b : Fin 5 -> Real, b 4 = 1 /\ NullConds t b /\
      (forall b' : Fin 5 -> Real, b' 4 = 1 /\ NullConds t b' -> b' = b) /\
      (forall Om OL : Real, Finset.sum univ
        (fun i => b i * (Om * Real.exp (3 * t i) + OL * Real.exp (0 * t i))) = 0) /\
      (forall p : Real, 0 <= expSum b t p) /\
      (forall p : Real, expSum b t p = 0 <-> p = 0 \/ p = 3) := by
  have hu := weights_existsUnique t ht.injective
  let b := hu.exists.choose
  have hb : b 4 = 1 /\ NullConds t b := hu.exists.choose_spec
  have huniq : forall b' : Fin 5 -> Real, b' 4 = 1 /\ NullConds t b' -> b' = b :=
    fun b' hb' => hu.unique hb' hb
  have hb4 : 0 < b 4 := by rw [hb.1]; norm_num
  exact Exists.intro b (And.intro hb.1 (And.intro hb.2 (And.intro huniq
    (And.intro (null_matter_lambda t b hb.2)
      (And.intro (null_nonneg t b ht hb4 hb.2) (null_eq_zero_iff t b ht hb4 hb.2))))))

end Connections.RedshiftGeneral

end
