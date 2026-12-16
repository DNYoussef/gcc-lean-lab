import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.StarOrdered
import Mathlib.Algebra.BigOperators.Field

/-!
# Restricted Fisher decomposition (I19)

Source: `Downloads/math/Park.pdf` (Park brief), pages 2 and 3, and
`Park-Proofs.zip: Checks/Fisher.py` (its `center`, `cov`, `read` functions).

Page 2: with logits `z(x) = c + W x` and `p = softmax c`, the log-probability change
`L_v(i) = [log P(tv)_i - log p_i] / t` equals `(W v)_i` plus a token-independent offset, so
`Cov_p(L_v, L_u) = v^T W^T [diag(p) - p p^T] W u` for any nonzero steps.

Page 3: "Choose a common subset S of tokens. Write a = p(S), b = 1 - a and suppose both are
positive. Let C_S and C_R be the conditional covariance matrices of the vector of
log-probability changes on S and its complement. Let delta be the difference of conditional
means. G = a C_S + b C_R + ab delta delta^T so G >= a C_S."

Definitions follow `Fisher.py`: for a weight vector `w` and rows `X i`,
`cov(X, w) = sum_i w_i (X_i - w X)(X_i - w X)^T`; the conditional laws are `p|_S / a` and
`p|_R / b` (R = complement of S); `delta = mean_S - mean_R`. Here `HSMul.hSMul a M` is the
scalar multiple `a * M` (written without the bullet symbol to keep the file ASCII).

What is proved:
* `cov_eq_fisher_of_offset`: if every row of `X` is the corresponding row of `W` plus one
  common offset vector, then `Cov_p(X) = W^T (diag p - p p^T) W` (needs only `sum p = 1`).
* `readout_eq_add_offset`: the finite-step log-softmax readout has exactly that form, for any
  nonzero per-direction steps `t k` (directions are the basis vectors, as in the source's
  "baseline and eight basis perturbations").
* `cov_total_decomp`: the law of total covariance `Cov_p(X) = a C_S + b C_R + ab dd^T` for any
  real `p` with `sum p = 1`, `a <> 0`, `b <> 0`.
* `cov_sub_cond_posSemidef`: `Cov_p(X) - a C_S` is positive semidefinite when `p >= 0`,
  `a > 0`, `b > 0` (Loewner order `G >= a C_S`).
* `fisher_softmax_decomp`, `fisher_softmax_ge`: the same facts for
  `G = W^T (diag p - p p^T) W` with `p = softmax c` and `X` the finite-step readout.

Not proved here: the three-token directional Fisher values 0 and about 0.543807 (page 3),
the nonlinear-logit diagnostic (page 2) and any statement about real language models.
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

/-- Conditional mean on `s`: `moment / mass`. -/
noncomputable def condMean (w : I -> Real) (s : Finset I) (X : Matrix I K Real) : K -> Real :=
  HSMul.hSMul (Inv.inv (mass w s)) (moment w s X)

/-- Conditional covariance on `s` (weights `w_i / w(s)` on `s`). -/
noncomputable def condCov (w : I -> Real) (s : Finset I) (X : Matrix I K Real) :
    Matrix K K Real :=
  HSMul.hSMul (Inv.inv (mass w s)) (scatter w s X (condMean w s X))

/-- Covariance of the rows under `p` (the mean is `sum_i p_i X_i`; meaningful when
`sum p = 1`). This is `cov(X, p)` of `Fisher.py`. -/
def cov (p : I -> Real) (X : Matrix I K Real) : Matrix K K Real :=
  scatter p univ X (moment p univ X)

/-- The restricted softmax Fisher matrix `W^T (diag p - p p^T) W`. -/
def fisher  [DecidableEq I] (p : I -> Real) (W : Matrix I K Real) : Matrix K K Real :=
  W.transpose * (diagonal p - vecMulVec p p) * W

theorem scatter_apply (w : I -> Real) (s : Finset I) (X : Matrix I K Real) (m : K -> Real)
    (j k : K) :
    scatter w s X m j k =
      (s.sum fun i => w i * (X i j * X i k)) - m j * moment w s X k - moment w s X j * m k
        + mass w s * (m j * m k) := by
  simp only [scatter, moment, mass, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
    Pi.sub_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [<- Finset.sum_sub_distrib, <- Finset.sum_sub_distrib, <- Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem fisher_apply  [DecidableEq I] (p : I -> Real) (W : Matrix I K Real) (j k : K) :
    fisher p W j k =
      (univ.sum fun i => p i * (W i j * W i k))
        - (univ.sum fun i => p i * W i j) * (univ.sum fun i => p i * W i k) := by
  unfold fisher
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
  congr 1
  . rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_diagonal, transpose_apply]
    ring
  . simp only [Matrix.mul_apply, transpose_apply, vecMulVec_apply, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

/-- Centering removes a common offset: if `X_i = W_i + o` for every token `i`, then the
covariance of the readout under `p` is the restricted Fisher matrix. (Park p2.) -/
theorem cov_eq_fisher_of_offset  [DecidableEq I] (p : I -> Real) (W X : Matrix I K Real) (o : K -> Real)
    (hp : univ.sum p = 1) (hX : forall i k, X i k = W i k + o k) :
    cov p X = fisher p W := by
  ext j k
  have hm : forall l, moment p univ X l = (univ.sum fun i => p i * W i l) + o l := by
    intro l
    simp only [moment, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hX, mul_add,
      Finset.sum_add_distrib, <- Finset.sum_mul, hp, one_mul]
  rw [cov, scatter_apply, fisher_apply, hm, hm]
  have hmass : mass p univ = 1 := hp
  rw [hmass]
  simp only [hX, mul_add, add_mul, Finset.sum_add_distrib]
  have e1 : (univ.sum fun i => p i * (W i j * o k)) = (univ.sum fun i => p i * W i j) * o k := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : (univ.sum fun i => p i * (o j * W i k)) = o j * (univ.sum fun i => p i * W i k) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : (univ.sum fun i => p i * (o j * o k)) = o j * o k := by
    rw [<- Finset.sum_mul, hp, one_mul]
  rw [e1, e2, e3]
  ring

/-- Law of total covariance: `Cov_p(X) = a C_S + b C_R + ab delta delta^T` with
`a = p(S)`, `b = p(compl S)`, `delta = mean_S - mean_R`. Holds for any real weights with
`sum p = 1`, `a <> 0`, `b <> 0`. (Park p3.) -/
theorem cov_total_decomp  [DecidableEq I] (p : I -> Real) (X : Matrix I K Real) (S : Finset I)
    (hp : univ.sum p = 1) (ha : Ne (mass p S) 0) (hb : Ne (mass p (compl S)) 0) :
    cov p X = HSMul.hSMul (mass p S) (condCov p S X)
      + HSMul.hSMul (mass p (compl S)) (condCov p (compl S) X)
      + HSMul.hSMul (mass p S * mass p (compl S))
          (vecMulVec (condMean p S X - condMean p (compl S) X)
            (condMean p S X - condMean p (compl S) X)) := by
  ext j k
  have hab : mass p (compl S) = 1 - mass p S := by
    have h : mass p S + mass p (compl S) = 1 := by
      rw [mass, mass, Finset.sum_add_sum_compl, hp]
    linarith
  have hQ : (univ.sum fun i => p i * (X i j * X i k)) =
      (S.sum fun i => p i * (X i j * X i k))
        + ((compl S).sum fun i => p i * (X i j * X i k)) :=
    (Finset.sum_add_sum_compl S _).symm
  have hM : forall l, moment p univ X l = moment p S X l + moment p (compl S) X l := by
    intro l
    simp only [moment, Finset.sum_apply]
    exact (Finset.sum_add_sum_compl S _).symm
  have hmass : mass p univ = 1 := hp
  simp only [cov, condCov, condMean, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    scatter_apply, vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, hM, hQ, hmass]
  rw [hab] at hb
  rw [hab]
  field_simp
  ring

theorem scatter_posSemidef (w : I -> Real) (s : Finset I) (X : Matrix I K Real) (m : K -> Real)
    (hw : forall i, 0 <= w i) : (scatter w s X m).PosSemidef := by
  refine posSemidef_sum s fun i hi => ?_
  have h := posSemidef_vecMulVec_self_star (X i - m)
  rw [star_trivial] at h
  exact h.smul (hw i)

/-- The Loewner bound `Cov_p(X) >= a C_S`: the difference is positive semidefinite when the
weights are nonnegative, sum to one, and both `a = p(S)` and `b = p(compl S)` are positive.
(Park p3, "so G >= a C_S".) -/
theorem cov_sub_cond_posSemidef  [DecidableEq I] (p : I -> Real) (X : Matrix I K Real)
    (S : Finset I) (hp : univ.sum p = 1) (hp0 : forall i, 0 <= p i) (ha : 0 < mass p S)
    (hb : 0 < mass p (compl S)) :
    (cov p X - HSMul.hSMul (mass p S) (condCov p S X)).PosSemidef := by
  rw [cov_total_decomp p X S hp ha.ne' hb.ne', add_assoc, add_sub_cancel_left]
  refine PosSemidef.add ?_ ?_
  . refine PosSemidef.smul ?_ hb.le
    exact (scatter_posSemidef p (compl S) X _ hp0).smul (inv_nonneg.mpr hb.le)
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

/-- The finite-step readout of `Fisher.py` (`read`): column `k` is
`L_{e_k}(i) = [log softmax(c + t_k W e_k)_i - log softmax(c)_i] / t_k`. -/
noncomputable def readout (c : I -> Real) (W : Matrix I K Real) (t : K -> Real) :
    Matrix I K Real :=
  fun i k => (logSoftmax (fun l => c l + t k * W l k) i - logSoftmax c i) / t k

/-- The readout is `W` plus a token-independent offset (Park p2: "This vector equals Wv plus
a token-independent offset from the log normalizer"). -/
theorem readout_eq_add_offset (c : I -> Real) (W : Matrix I K Real) (t : K -> Real)
    (ht : forall k, Ne (t k) 0) (i : I) (k : K) :
    readout c W t i k = W i k +
      (Real.log (univ.sum fun j => Real.exp (c j)) -
        Real.log (univ.sum fun j => Real.exp (c j + t k * W j k))) / t k := by
  have := ht k
  simp only [readout, logSoftmax]
  field_simp
  ring

theorem softmax_nonneg (c : I -> Real) (i : I) : 0 <= softmax c i :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem softmax_sum [Nonempty I] (c : I -> Real) : univ.sum (softmax c) = 1 := by
  have h : 0 < univ.sum fun j => Real.exp (c j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  unfold softmax
  rw [<- Finset.sum_div]
  exact div_self h.ne'

theorem mass_softmax_pos (c : I -> Real) {S : Finset I} (hS : S.Nonempty) :
    0 < mass (softmax c) S := by
  have : Nonempty I := Nonempty.intro hS.choose
  refine Finset.sum_pos (fun i _ => ?_) hS
  exact div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty)

/-- Park p2 + p3 in one statement: with `p = softmax c` and `X` the finite-step readout
(any nonzero steps), `G = W^T (diag p - p p^T) W = Cov_p(X) = a C_S + b C_R + ab dd^T`. -/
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
  have hcov := (cov_eq_fisher_of_offset (softmax c) W (readout c W t) _ (softmax_sum c)
    (readout_eq_add_offset c W t ht)).symm
  refine And.intro hcov ?_
  rw [hcov]
  exact cov_total_decomp _ _ S (softmax_sum c) (mass_softmax_pos c hS).ne'
    (mass_softmax_pos c hR).ne'

/-- `G >= a C_S` in the Loewner order for the softmax Fisher matrix and the finite-step
readout, for any common subset `S` with nonempty complement. -/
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
