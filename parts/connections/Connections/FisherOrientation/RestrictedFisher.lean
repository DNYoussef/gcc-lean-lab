import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.StarOrdered
import Mathlib.Algebra.BigOperators.Field

/-!
# Restricted Fisher decomposition (I19)

Source: the project's private Park brief and its checking script (not published).

First part of the brief: with logits `z(x) = c + W x` and `p = softmax c`, set `P(x) = softmax(z(x))`.
For a direction `v` and nonzero step `t` the log-probability change
`L_v(i) = [log P(tv)_i - log p_i] / t` equals `(W v)_i` plus a token-independent offset. For a
second direction `u`, with any nonzero step of its own,
`Cov_p(L_v, L_u) = v^T W^T [diag(p) - p p^T] W u`.

Second part: choose a common subset S of tokens, write a = p(S), b = 1 - a, both positive. Let
C_S and C_R be the conditional covariance matrices of the vector of log-probability changes on
S and its complement, and delta the difference of conditional means. Then
G = a C_S + b C_R + ab delta delta^T, so G >= a C_S.

Definitions follow the brief's checking script: for a weight vector `w` and rows `X i`,
`cov(X, w) = sum_i w_i (X_i - w X)(X_i - w X)^T`; the conditional laws are `p|_S / a` and
`p|_R / b` (R = complement of S); `delta = mean_S - mean_R`. Here `HSMul.hSMul a M` is the
scalar multiple `a * M` (written without the bullet symbol to keep the file ASCII).

What is proved:
* `cov_eq_fisher_of_offset`: if every row of `X` is the corresponding row of `W` plus one
  common offset vector, then `Cov_p(X) = W^T (diag p - p p^T) W` (needs only `sum p = 1`).
* `readout_eq_add_offset` uses `logSoftmax z i`, defined as the logit z i
  minus the log of the sum of exponentials. Each column uses a nonzero step
  in the corresponding basis direction. The offset is independent of i.
  Informally, positivity of the exponential and the finite normalizer lets
  us take the log of their ratio to recover the expanded formula. The Lean
  proof starts with that expansion.
* `cov_total_decomp`: the law of total covariance `Cov_p(X) = a C_S + b C_R + ab dd^T` for any
  real `p` with `sum p = 1`, `a <> 0`, `b <> 0`.
* `cov_sub_cond_posSemidef` shows that `Cov_p(X) - a C_S` is positive semidefinite
  for nonnegative weights summing to one and positive masses a and b.
* `fisher_softmax_decomp`, `fisher_softmax_ge`: the same facts for
  `G = W^T (diag p - p p^T) W` with `p = softmax c` and `X` the finite-step readout.

Not proved here: the three-token directional Fisher values 0 and about 0.543807,
the nonlinear-logit diagnostic and any statement about real language models.

Idea of the argument. Part one: assume `sum p = 1` and put `m = sum p_i X_i`. Expanding the
centered outer products gives `Cov_p(X) = sum p_i X_i X_i^T - m m^T`. If every row is `W_i + o`,
then `m = m_W + o` with `m_W = sum p_i W_i`, because the weights sum to one, so every centered row
`X_i - m = W_i - m_W` is unchanged: the common offset drops out and the covariance is that of the
rows of `W`, which is `W^T (diag p - p p^T) W`. For the softmax readout in direction `k` the
offset is the baseline log normalizer minus the perturbed one, divided by the nonzero step `t_k`;
it does not depend on the token `i`. Part two: write muS and muR for the group means. Since
`sum_{i in S} p_i X_i = a muS`, the weighted deviations from muS sum to zero, and the same holds
in `R`, so the cross terms between a deviation and its group-mean shift vanish. The overall mean
is `m = a muS + b muR`, so `muS - m = b delta` and `muR - m = -a delta`; the weighted outer
products of these shifts have coefficient `a b^2 + b a^2 = ab` (as `a + b = 1`). The Lean proof
checks the same identity entry by entry from the first and second moments, clearing the nonzero
denominators `a`, `b` before calling `ring`. When the weights are nonnegative and both masses are
positive, all three terms are positive semidefinite; subtracting `a C_S` leaves the sum of two of
them, which gives the Loewner bound `G >= a C_S` (`A >= B` means `A - B` is positive
semidefinite).

Known or not. Both ingredients are standard. The decomposition is the matrix form of the law of
total covariance, with the conditioning variable the indicator of `S` [WikiLTC2026]; the diagonal
minus outer-product matrix is the Fisher information of a softmax categorical distribution in
logit coordinates [ManentiAlippi2025]. In the passages consulted, we did not find the combined
statement that the Fisher matrix of the affine-logit model equals the covariance of the
finite-step difference quotients and has the stated Loewner lower bound from a token subset.

Route compared. The published proof of the law of total covariance [WikiLTC2026] conditions on a
random variable and uses the law of total expectation; ours is the same identity proved by direct
algebra on the finite sums, with no probability space. This is a variant of bookkeeping, not a
different mathematical idea. Appendix A of [ManentiAlippi2025] averages outer products of the
logit score `e_i - p` with weights `p_i`. Applying `W^T` gives `W_i^T - W^T p`, the centered row
written as a column, and yields the same Fisher matrix. The finite-step offset cancellation and
the subset decomposition are additional steps beyond the cited derivation.

References.
* [WikiLTC2026] Wikipedia contributors, "Law of total covariance", Wikipedia,
  en.wikipedia.org/wiki/Law_of_total_covariance (accessed 2026-12-17; scalar statement
  and its proof read; no matrix version on the page).
* [ManentiAlippi2025] A. Manenti, C. Alippi, "Beyond Softmax: A Natural Parameterization for
  Categorical Random Variables", arXiv:2509.24728v1, 2025.
  Proposition 4.1 on p. 4 and Appendix A, equations (17)-(21) on p. 14.
-/

open Matrix Finset

namespace Connections.FisherOrientation

variable {I K : Type*} [Fintype I] [Fintype K]

/-- Weighted scatter of the rows of `X` over `s` about the point `m`:
`sum_{i in s} w_i (X_i - m)(X_i - m)^T`. -/
def scatter (w : I -> Real) (s : Finset I) (X : Matrix I K Real) (m : K -> Real) :
    Matrix K K Real :=
  s.sum fun i => HSMul.hSMul (w i) (vecMulVec (X i - m) (X i - m))

/-- Mass of `s` under `w`: `w(s) = sum_{i in s} w_i`. -/
def mass (w : I -> Real) (s : Finset I) : Real := s.sum w

/-- Unnormalized first moment of the rows over `s`: `sum_{i in s} w_i X_i`. -/
def moment (w : I -> Real) (s : Finset I) (X : Matrix I K Real) : K -> Real :=
  s.sum fun i => HSMul.hSMul (w i) (X i)

/-- Conditional mean on `s`: `moment / mass`. For nonnegative weights and positive mass this is
the conditional mean; at zero mass Lean's convention `0^-1 = 0` makes it the zero vector. -/
noncomputable def condMean (w : I -> Real) (s : Finset I) (X : Matrix I K Real) : K -> Real :=
  HSMul.hSMul (Inv.inv (mass w s)) (moment w s X)

/-- Conditional covariance on `s` (weights `w_i / w(s)` on `s`): the scatter about the
conditional mean, divided by the mass. For nonnegative weights and positive mass this is the
conditional covariance; at zero mass, Lean's convention `0^-1 = 0` makes it the zero matrix. -/
noncomputable def condCov (w : I -> Real) (s : Finset I) (X : Matrix I K Real) :
    Matrix K K Real :=
  HSMul.hSMul (Inv.inv (mass w s)) (scatter w s X (condMean w s X))

/-- Weighted scatter of the rows about `sum_i p_i X_i`. It is the covariance of the rows when
the weights are nonnegative and sum to one. This is the brief's `cov(X, p)`. -/
def cov (p : I -> Real) (X : Matrix I K Real) : Matrix K K Real :=
  scatter p univ X (moment p univ X)

/-- The restricted softmax Fisher matrix `W^T (diag p - p p^T) W`. -/
def fisher  [DecidableEq I] (p : I -> Real) (W : Matrix I K Real) : Matrix K K Real :=
  W.transpose * (diagonal p - vecMulVec p p) * W

/-- Entry formula for the scatter matrix: with `m` the centre, the `(j, k)` entry is the second
moment `sum w_i X_ij X_ik`, minus the two cross terms with the first moment, plus `w(s) m_j m_k`.
This is the expansion of `(X_ij - m_j)(X_ik - m_k)` summed against the weights. -/
theorem scatter_apply (w : I -> Real) (s : Finset I) (X : Matrix I K Real) (m : K -> Real)
    (j k : K) :
    scatter w s X m j k =
      (s.sum fun i => w i * (X i j * X i k)) - m j * moment w s X k - moment w s X j * m k
        + mass w s * (m j * m k) := by
  simp only [scatter, moment, mass, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.sub_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum,
    Finset.sum_mul]
  -- merge the four sums into one sum over `s`; then compare termwise: each summand is the
  -- expansion of `w_i (X_ij - m_j)(X_ik - m_k)`, an identity of commutative ring arithmetic
  rw [<- Finset.sum_sub_distrib, <- Finset.sum_sub_distrib, <- Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Entry formula for the restricted Fisher matrix: `G_jk = sum p_i W_ij W_ik` minus the product
of the two first moments `sum p_i W_ij` and `sum p_i W_ik`. When `sum p = 1` this is the entry
formula for `cov p W`; for probability weights it is the usual second moment minus the product
of means. -/
theorem fisher_apply  [DecidableEq I] (p : I -> Real) (W : Matrix I K Real) (j k : K) :
    fisher p W j k =
      (univ.sum fun i => p i * (W i j * W i k))
        - (univ.sum fun i => p i * W i j) * (univ.sum fun i => p i * W i k) := by
  -- distribute the matrix product over the subtraction: diagonal term minus outer-product term
  unfold fisher
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
  congr 1
  -- the `diag p` part: the diagonal matrix only reweights the row index, giving
  -- `sum p_i W_ij W_ik`
  . rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_diagonal, transpose_apply]
    ring
  -- the `p p^T` part: the double sum factors as (sum_i p_i W_ij)(sum_l p_l W_lk)
  . simp only [Matrix.mul_apply, transpose_apply, vecMulVec_apply, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

/-- Centering removes a common offset: if `sum p = 1` and `X_i = W_i + o` for every token `i`,
then the covariance of the readout under `p` is the restricted Fisher matrix. -/
theorem cov_eq_fisher_of_offset  [DecidableEq I] (p : I -> Real) (W X : Matrix I K Real) (o : K -> Real)
    (hp : univ.sum p = 1) (hX : forall i k, X i k = W i k + o k) :
    cov p X = fisher p W := by
  ext j k
  -- the mean of the rows is the mean of the `W` rows plus `o`, because `sum p = 1`
  have hm : forall l, moment p univ X l = (univ.sum fun i => p i * W i l) + o l := by
    intro l
    simp only [moment, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hX, mul_add,
      Finset.sum_add_distrib, <- Finset.sum_mul, hp, one_mul]
  -- write both sides with the entry formulas; the total mass is 1
  rw [cov, scatter_apply, fisher_apply, hm, hm]
  have hmass : mass p univ = 1 := hp
  rw [hmass]
  -- expand `(W_ij + o_j)(W_ik + o_k)` into four terms; the two mixed terms use different
  -- coordinates of `o`, which is why the next two helpers factor them separately
  simp only [hX, mul_add, add_mul, Finset.sum_add_distrib]
  -- e1, e2, e3: pull the constants `o` out of the sums; the `o o` sum uses `sum p = 1`
  have e1 : (univ.sum fun i => p i * (W i j * o k)) = (univ.sum fun i => p i * W i j) * o k := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : (univ.sum fun i => p i * (o j * W i k)) = o j * (univ.sum fun i => p i * W i k) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : (univ.sum fun i => p i * (o j * o k)) = o j * o k := by
    rw [<- Finset.sum_mul, hp, one_mul]
  rw [e1, e2, e3]
  -- the shifted-mean products combine so that the mixed terms and the pure `o o` term cancel
  -- against those from the second moment; what is left is the same polynomial on both sides
  ring

/-- Law of total covariance: `Cov_p(X) = a C_S + b C_R + ab delta delta^T` with
`a = p(S)`, `b = p(compl S)`, `delta = mean_S - mean_R`. Holds for any real weights with
`sum p = 1`, `a <> 0`, `b <> 0`. -/
theorem cov_total_decomp  [DecidableEq I] (p : I -> Real) (X : Matrix I K Real) (S : Finset I)
    (hp : univ.sum p = 1) (ha : Ne (mass p S) 0) (hb : Ne (mass p (compl S)) 0) :
    cov p X = HSMul.hSMul (mass p S) (condCov p S X)
      + HSMul.hSMul (mass p (compl S)) (condCov p (compl S) X)
      + HSMul.hSMul (mass p S * mass p (compl S))
          (vecMulVec (condMean p S X - condMean p (compl S) X)
            (condMean p S X - condMean p (compl S) X)) := by
  ext j k
  -- the two masses add to 1, since `S` and its complement partition the index set
  have hab : mass p (compl S) = 1 - mass p S := by
    have h : mass p S + mass p (compl S) = 1 := by
      rw [mass, mass, Finset.sum_add_sum_compl, hp]
    linarith
  -- the second moment and the first moment each split into the `S` part and the complement part
  have hQ : (univ.sum fun i => p i * (X i j * X i k)) =
      (S.sum fun i => p i * (X i j * X i k))
        + ((compl S).sum fun i => p i * (X i j * X i k)) :=
    (Finset.sum_add_sum_compl S _).symm
  have hM : forall l, moment p univ X l = moment p S X l + moment p (compl S) X l := by
    intro l
    simp only [moment, Finset.sum_apply]
    exact (Finset.sum_add_sum_compl S _).symm
  have hmass : mass p univ = 1 := hp
  -- reduce the matrix identity to one scalar identity in the sums over `S` and its complement
  simp only [cov, condCov, condMean, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    scatter_apply, vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, hM, hQ, hmass]
  -- substitute `b = 1 - a`; `field_simp` clears the denominators `a` and `b` (both nonzero), and
  -- `ring` checks the remaining polynomial identity, which is the algebra behind
  -- "total = within + between" for two groups
  rw [hab] at hb
  rw [hab]
  field_simp
  ring

/-- A scatter matrix with nonnegative weights is positive semidefinite. Each summand is
symmetric, and for `v_i = X_i - m` its quadratic form at `x` is `w_i * (v_i . x)^2 >= 0`. -/
theorem scatter_posSemidef (w : I -> Real) (s : Finset I) (X : Matrix I K Real) (m : K -> Real)
    (hw : forall i, 0 <= w i) : (scatter w s X m).PosSemidef := by
  refine posSemidef_sum s fun i hi => ?_
  -- the outer product `v v^T` is positive semidefinite, and scaling by `w_i >= 0` keeps that
  have h := posSemidef_vecMulVec_self_star (X i - m)
  rw [star_trivial] at h
  exact h.smul (hw i)

/-- The Loewner bound `Cov_p(X) >= a C_S`: the difference is positive semidefinite when the
weights are nonnegative, sum to one, and both `a = p(S)` and `b = p(compl S)` are positive.
-/
theorem cov_sub_cond_posSemidef  [DecidableEq I] (p : I -> Real) (X : Matrix I K Real)
    (S : Finset I) (hp : univ.sum p = 1) (hp0 : forall i, 0 <= p i) (ha : 0 < mass p S)
    (hb : 0 < mass p (compl S)) :
    (cov p X - HSMul.hSMul (mass p S) (condCov p S X)).PosSemidef := by
  -- insert the decomposition; subtracting `a C_S` leaves `b C_R + ab delta delta^T`
  rw [cov_total_decomp p X S hp ha.ne' hb.ne', add_assoc, add_sub_cancel_left]
  refine PosSemidef.add ?_ ?_
  -- `b C_R`: the weights on the complement are nonnegative, so its scatter matrix is positive
  -- semidefinite; scaling by `1/b` and then by `b` (both nonnegative) keeps that
  . refine PosSemidef.smul ?_ hb.le
    exact (scatter_posSemidef p (compl S) X _ hp0).smul (inv_nonneg.mpr hb.le)
  -- `ab delta delta^T`: an outer product times the positive number `ab`
  . have h := posSemidef_vecMulVec_self_star (condMean p S X - condMean p (compl S) X)
    rw [star_trivial] at h
    exact h.smul (mul_pos ha hb).le

/-! ## The softmax readout of the source -/

/-- `log softmax(z)_i = z_i - log sum_j exp z_j`. -/
noncomputable def logSoftmax (z : I -> Real) (i : I) : Real :=
  z i - Real.log (univ.sum fun j => Real.exp (z j))

/-- `softmax(z)_i = exp z_i / sum_j exp z_j`. -/
noncomputable def softmax (z : I -> Real) (i : I) : Real :=
  Real.exp (z i) / univ.sum fun j => Real.exp (z j)

/-- The finite-step readout of the brief's script: column `k` is
`L_{e_k}(i) = [log softmax(c + t_k W e_k)_i - log softmax(c)_i] / t_k`. -/
noncomputable def readout (c : I -> Real) (W : Matrix I K Real) (t : K -> Real) :
    Matrix I K Real :=
  fun i k => (logSoftmax (fun l => c l + t k * W l k) i - logSoftmax c i) / t k

/-- The readout is `W` plus a token-independent offset (the
source notes the offset comes from the log normalizer). Explicitly, for nonzero step `t k`,
entry `(i, k)` is `W i k` plus `[log sum_j exp c_j - log sum_j exp (c_j + t_k W_jk)] / t_k`,
the baseline log normalizer minus the perturbed one over the step; it does not depend on the
token `i`. -/
theorem readout_eq_add_offset (c : I -> Real) (W : Matrix I K Real) (t : K -> Real)
    (ht : forall k, Ne (t k) 0) (i : I) (k : K) :
    readout c W t i k = W i k +
      (Real.log (univ.sum fun j => Real.exp (c j)) -
        Real.log (univ.sum fun j => Real.exp (c j + t k * W j k))) / t k := by
  have := ht k
  -- unfold `log softmax`: the baseline logits cancel, leaving `t_k W_ik + log Z_base - log Z_pert`
  -- in the numerator; since `t_k` is nonzero, `field_simp` clears the denominator and `ring`
  -- compares the resulting polynomial expressions
  simp only [readout, logSoftmax]
  field_simp
  ring

/-- Softmax weights are nonnegative: an exponential over a positive sum of exponentials. -/
theorem softmax_nonneg (c : I -> Real) (i : I) : 0 <= softmax c i :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

/-- Softmax weights sum to 1 (for a nonempty index set, so the normalizer is positive). -/
theorem softmax_sum [Nonempty I] (c : I -> Real) : univ.sum (softmax c) = 1 := by
  have h : 0 < univ.sum fun j => Real.exp (c j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  -- add the fractions over their common denominator; the sum is then `Z / Z = 1`
  unfold softmax
  rw [<- Finset.sum_div]
  exact div_self h.ne'

/-- Every nonempty set of tokens has positive softmax mass, because every softmax weight is
positive. -/
theorem mass_softmax_pos (c : I -> Real) {S : Finset I} (hS : S.Nonempty) :
    0 < mass (softmax c) S := by
  have : Nonempty I := Nonempty.intro hS.choose
  -- a sum of strictly positive terms over a nonempty set is positive
  refine Finset.sum_pos (fun i _ => ?_) hS
  exact div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty)

/-- Covariance in the coordinate directions and the two-group decomposition.
Take `p = softmax c`, `X` the finite-step readout
(any nonzero per-direction steps) and any `S` such that both `S` and its complement are nonempty,
`G = W^T (diag p - p p^T) W = Cov_p(X) = a C_S + b C_R + ab delta delta^T`, where
`delta = mean_S - mean_R`. The common row offset cancels when the readout is centered. Both
groups have positive softmax mass, which supplies the nonzero-mass hypotheses of
`cov_total_decomp`. The Loewner bound is `fisher_softmax_ge`. On paper, replacing
`W` by the two-column matrix `[W v, W u]` gives the covariance for arbitrary
directions `v`, `u` in the off-diagonal entry. No separate theorem states it. -/
theorem fisher_softmax_decomp  [DecidableEq I] (c : I -> Real) (W : Matrix I K Real)
    (t : K -> Real) (ht : forall k, Ne (t k) 0) (S : Finset I) (hS : S.Nonempty)
    (hR : (compl S).Nonempty) :
    fisher (softmax c) W = cov (softmax c) (readout c W t)
      /\ fisher (softmax c) W =
        HSMul.hSMul (mass (softmax c) S) (condCov (softmax c) S (readout c W t))
          + HSMul.hSMul (mass (softmax c) (compl S))
              (condCov (softmax c) (compl S) (readout c W t))
          + HSMul.hSMul (mass (softmax c) S * mass (softmax c) (compl S))
              (vecMulVec (condMean (softmax c) S (readout c W t)
                  - condMean (softmax c) (compl S) (readout c W t))
                (condMean (softmax c) S (readout c W t)
                  - condMean (softmax c) (compl S) (readout c W t))) := by
  have : Nonempty I := Nonempty.intro hS.choose
  -- part one: the readout is `W` plus an offset, and the softmax weights sum to 1
  have hcov := (cov_eq_fisher_of_offset (softmax c) W (readout c W t) _ (softmax_sum c)
    (readout_eq_add_offset c W t ht)).symm
  refine And.intro hcov ?_
  -- part two: rewrite `G` as the covariance, then split it by total covariance; both masses
  -- are positive hence nonzero, since each group contains a token with positive softmax weight
  rw [hcov]
  exact cov_total_decomp _ _ S (softmax_sum c) (mass_softmax_pos c hS).ne'
    (mass_softmax_pos c hR).ne'

/-- `G >= a C_S` in the Loewner order for the softmax Fisher matrix and the finite-step
readout, for any nonzero per-direction steps and any `S` such that both `S` and its complement
are nonempty: `G - a C_S` is positive semidefinite. Equivalently, in every direction `u`, the
Fisher quadratic form `u^T G u` is at least `a` times the conditional variance `u^T C_S u`. -/
theorem fisher_softmax_ge  [DecidableEq I] (c : I -> Real) (W : Matrix I K Real)
    (t : K -> Real) (ht : forall k, Ne (t k) 0) (S : Finset I) (hS : S.Nonempty)
    (hR : (compl S).Nonempty) :
    (fisher (softmax c) W
      - HSMul.hSMul (mass (softmax c) S) (condCov (softmax c) S (readout c W t))).PosSemidef := by
  have : Nonempty I := Nonempty.intro hS.choose
  rw [(fisher_softmax_decomp c W t ht S hS hR).1]
  exact cov_sub_cond_posSemidef _ _ S (softmax_sum c) (softmax_nonneg c)
    (mass_softmax_pos c hS) (mass_softmax_pos c hR)

end Connections.FisherOrientation
