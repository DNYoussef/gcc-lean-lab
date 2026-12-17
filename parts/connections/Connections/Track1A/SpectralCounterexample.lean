import Mathlib

/-!
# Three snapshots that pass every scalar test but fail the joint block test (I23)

Sources.

* The I23 example in the lattice field theory section of the project's
  private Physics Applications brief (working notes, not published). It
  fixes `C0 = I`, `C1 = A = diag(1/4, 3/4)` and
  `C2 = A^2 + [[1,4],[4,1]]/100`, and argues three things. Every scalar
  projection passes the moment test, through an explicit two-atom law. The
  joint block test fails along the stacked vector `(-Av, v)` with
  `v = (1,-1)/sqrt 2`. Adding the rank-one shift `0.03 vv*` to `C2`
  repairs it, and a 3 x 3 positive contraction `K` whose compression
  reproduces the repaired data witnesses the repair.
* The brief's exact-arithmetic check script and its log (private) confirm
  the smallest scalar variance 9/2500, the block violation -3/100, the
  repaired matrix and the eigenvalues of `K`.

What is proved below, in exact arithmetic (the entries are rational except the cross entry
`sqrt 10/20` of `K`). The block, repair and dilation results are over real matrices; the
scalar test is over complex unit directions.

1. The Schur complement of `C0 = I` is `S = C2 - A^2 = [[1,4],[4,1]]/100`, with eigenvalues
   `1/20 = 0.05` (eigenvector `(1,1)`) and `-3/100 = -0.03` (eigenvector `(1,-1)`).
2. The block matrix `[[I, A], [A, C2]]` is not positive semidefinite: at `(-Av, v)` with
   `v = (1,-1)` the form is `-3/50`, i.e. `-0.03` per unit `|v|^2 = 2`.
3. Every scalar projection passes: for every complex unit `x`, `b - m^2 >= (u - 4/25)^2/4 +
   9/2500` with `u = |x1| |x2|`, `m^2 < b < m`; the two-atom law (mass `m^2/b` at `b/m`, the
   rest at `0`) is formalized through its data and identities: weight in `(0,1)`, atom in
   `(0,1)`, and the two moment identities. No measure object is built.
4. Repair when only `C2` moves: any real `D` making `[[I, A], [A, C2 + D]]` positive
   semidefinite has `v . D v >= 3/50 = 0.03 |v|^2`. This is a directional inequality: the
   Rayleigh quotient of `D` along `v` is at least 0.03. The step to operator norm at least 0.03
   (and that the rank-one shift has norm exactly 0.03) is on paper, not formalized. Adding exactly
   `0.03 vv*` (unit `v`), i.e. `[[3/200,-3/200],[-3/200,3/200]]`, gives `C2' = [[7/80,1/40],
   [1/40,47/80]]` and a positive semidefinite block matrix.
5. The dilation: `K = [[1/4,0,s],[0,3/4,s],[s,s,1/2]]`, `s = sqrt 10/20 = 1/sqrt 40`, is
   positive definite with `I - K` positive definite; compressing `I, K, K^2` to the first two
   coordinates gives `I, A, C2'`; the shifted determinant factors as
   `det (K - t I) = -(t - 1/2) ((t - 1/2)^2 - 9/80)`, and a companion theorem verifies that it
   vanishes at `1/2` and `1/2 +- 3 sqrt 5/20`. The final step of the source (the spectral
   projectors of `K` give a positive matrix measure on `[0,1]` with moments `I, A, C2'`) is a
   paper application of the spectral theorem to `0 < K < I` and is not formalized here.

Idea of the argument. A matrix-valued moment sequence `C0, C1, C2` has a block Hankel matrix
`[[C0, C1], [C1, C2]]`. Testing this block matrix against every stacked vector `(y, z)` tests
block positivity. For a unit vector `x`, put `y = a x` and `z = c x`: the resulting form in
`(a,c)` has matrix `[[1,m],[m,b]]`, where `m = x* A x` and `b = x* C2 x`, and its positivity
gives `m^2 <= b`. Moments on `[0,1]` also satisfy `b <= m`, because `t^2 <= t` there. In this
example every scalar direction passes the full scalar test, but the block matrix has a negative
direction. That direction comes from the Schur complement `S = C2 - C1 C0^{-1} C1`, which has a
negative eigenvalue. The repair cancels that negative eigenvalue. Lean proves that the
upper-left `2 x 2` corners of `I`, `K` and `K^2` are `I`, `A` and `C2'`, for a `3 x 3`
contraction `K`. On paper, place an atom at each eigenvalue of `K` and use the upper-left corner
of its orthogonal projector as the matrix weight; the projectors are positive semidefinite, so
their corners are too, and the spectral theorem gives the three moments.

Comparison with published work. Statement: positive semidefiniteness of the block Hankel
matrix is a known necessary condition for matrix moments. For three matrix moments `s0, s1, s2`
on `[0,1]`, the odd-length criterion in [FKM2017] (Section 2, Theorem 2.4, as read in the HTML
version) requires both `[[s0,s1],[s1,s2]]` and `s1 - s2` to be positive semidefinite. The second
condition comes from substituting `alpha = 0`, `beta = 1`, `n = 1` into the theorem (our
specialization, not printed in the paper). See also [Zag2009] (abstract only) and [HJ2012] for
background on matrices. For the repaired data `A - C2'` is `[[13/80,-1/40],[-1/40,13/80]]`,
positive definite by a hand computation that is not formalized. The dilation also explains it:
compressing `K - K^2` to the first two coordinates gives `A - C2'`, and the eigenvalues of
`K - K^2` are `lambda (1 - lambda) > 0` because `0 < lambda < 1` (a deduction on paper, not
formalized). We did not find this particular example (every scalar projection passes, the
joint block fails) stated in the matrix and moment-problem sources consulted. We did not search
the lattice field theory literature for it. The Schur complement criterion is recorded in
[WikiSchur2025]. In this example the block form is `|y + A z|^2 + z^T S z`. The failure proof
chooses `y = -A z` and uses a negative direction of `S`. The repair proof makes the two terms
nonnegative for every `y` and `z`. The sources consulted contain no proof of this particular
example, so we make no route comparison for it.

Not in this file: the noise threshold. `Connections.JaySkolem.JayNorm` proves that every
perturbation of size below `0.03 / (1 + sqrt 5/4)^2` is still rejected, and that this radius
lies strictly between 0.0123429 and 0.012343 (about 0.01234). It does not prove that the
radius is the largest possible.

References and reading scope of each source.

* [WikiSchur2025] Wikipedia contributors, "Schur complement", Wikipedia, 2025,
  en.wikipedia.org/wiki/Schur_complement (section on positive definiteness and
  semi-definiteness: for a real symmetric block matrix with the top-left block `A` positive
  definite, the block matrix is positive semidefinite exactly when `C - B^T A^{-1} B` is).
  Used in items 1, 2 and 4.
* [HJ2012] R. A. Horn and C. R. Johnson, "Matrix Analysis", 2nd ed., Cambridge University
  Press, 2012, doi:10.1017/CBO9781139020411 (publisher page only, catalogue entry only; no
  chapter list was visible and no section is claimed). Standard textbook on matrix theory.
* [FKM2017] B. Fritzsche, B. Kirstein, C. Madler, "On the structure of Hausdorff moment
  sequences of complex matrices", arXiv:1701.04246, 2017 (Section 2 read in the HTML version;
  the middle sections were not). Theorems 2.3 and 2.4 give necessary and sufficient
  conditions, in terms of block Hankel matrices, for a finite matrix sequence to be the moments
  of a positive semidefinite matrix-valued measure on an interval; the odd-length case uses the
  plain block Hankel matrix
  and a second block Hankel matrix built from the moments weighted by the quadratic
  `(t - alpha)(beta - t)`.
* [Zag2009] S. M. Zagorodnyuk, "Truncated matricial moment problems on a finite interval: the
  operator approach", arXiv:0910.3882, 2009 (abstract only). Describes all solutions of such
  problems in the general case, using results of Krein and Ovcharenko on generalized
  resolvents of Hermitian contractions.
-/

open Matrix

noncomputable section

namespace Connections.Track1A

/-- `C1 = A = diag(1/4, 3/4)`. -/
def jayA : Matrix (Fin 2) (Fin 2) Real := !![1 / 4, 0; 0, 3 / 4]

/-- The Schur complement `[[1,4],[4,1]] / 100`. -/
def jayS : Matrix (Fin 2) (Fin 2) Real := !![1 / 100, 4 / 100; 4 / 100, 1 / 100]

/-- `C2 = A^2 + [[1,4],[4,1]] / 100`. -/
def jayC2 : Matrix (Fin 2) (Fin 2) Real := jayA * jayA + jayS

/-- The block Hankel matrix `[[C0, C1], [C1, C2]]` with `C0 = I`, `C1 = A`. -/
def jayBlock (C2 : Matrix (Fin 2) (Fin 2) Real) :
    Matrix (Sum (Fin 2) (Fin 2)) (Sum (Fin 2) (Fin 2)) Real :=
  fromBlocks 1 jayA jayA C2

/-- The test direction `v = (1,-1)` (unnormalized; `|v|^2 = 2`). -/
def jayV : Fin 2 -> Real := ![1, -1]

/-- Explicit entries of `C2`: `A^2 = diag(1/16, 9/16)` plus `S` gives `[[29/400, 1/25], [1/25,
229/400]]`. Used to turn `C2` into plain numbers in the scalar test. -/
theorem jayC2_eq : jayC2 = !![29 / 400, 1 / 25; 1 / 25, 229 / 400] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jayC2, jayA, jayS, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Schur complement of `C0 = I` is `C2 - A * A = S`. -/
theorem jay_schur : jayC2 - jayA * jayA = jayS := add_sub_cancel_left _ _

/-- `S (1,1) = 0.05 (1,1)`: `(1,1)` is an eigenvector of `S` with eigenvalue `1/20`, since each
row sums to `5/100`. -/
theorem jayS_eig_pos : mulVec jayS ![1, 1] = ![1 / 20, 1 / 20] := by
  ext i
  fin_cases i <;> norm_num [jayS, mulVec, dotProduct, Fin.sum_univ_two]

/-- `S (1,-1) = -0.03 (1,-1)`: `(1,-1)` is an eigenvector of `S` with eigenvalue `-3/100`
(the first component is `1/100 - 4/100 = -3/100`, and the second is `4/100 - 1/100 =
3/100`). This negative eigenvalue is what breaks positivity of the block matrix. -/
theorem jayS_eig_neg : mulVec jayS jayV = ![-3 / 100, 3 / 100] := by
  ext i
  fin_cases i <;> norm_num [jayS, jayV, mulVec, dotProduct, Fin.sum_univ_two]

/-- The stacked witness `(-A v, v)`. It is the vector that minimizes the block quadratic form in
its first half for a fixed second half `v` (completing the square against `C0 = I`), so the form
there equals `v^T S v`. -/
def jayW : Sum (Fin 2) (Fin 2) -> Real := Sum.elim (-(mulVec jayA jayV)) jayV

/-- The block quadratic form at `(-Av, v)` is `-3/50`; with `|v|^2 = 2` this is the source's
`-0.03` for the unit vector `(1,-1)/sqrt 2`. By hand: the form is `|Av|^2 - 2 |Av|^2 +
v^T C2 v = v^T S v`, and `v^T S v = -3/100 * 2`. -/
theorem jay_block_form : dotProduct jayW (mulVec (jayBlock jayC2) jayW) = -3 / 50 /\
    dotProduct jayV jayV = 2 := by
  constructor
  -- Expand the block form over the two halves of the stacked vector and the two coordinates
  -- of each half; what remains is a rational-number identity.
  . simp [jayW, jayBlock, jayC2, jayA, jayS, jayV, dotProduct, mulVec, Fintype.sum_sum_type,
      Fin.sum_univ_two]
    norm_num
  . simp [jayV, dotProduct, Fin.sum_univ_two]
    norm_num

/-- The joint data fail: the real block matrix `[[I, A], [A, C2]]` is not positive
semidefinite. Reason: a positive semidefinite matrix has nonnegative form at every vector, but
the form at `(-Av, v)` is `-3/50 < 0`. -/
theorem jay_block_not_posSemidef : Not (jayBlock jayC2).PosSemidef := by
  intro h
  have h1 := h.dotProduct_mulVec_nonneg jayW
  have h2 := jay_block_form.1
  simp only [star_trivial] at h1
  linarith

/-- The real part of `x* M x` for a real symmetric `2 x 2` matrix `M` (hypothesis `M 1 0 = M 0 1`)
and a complex vector `x`: it equals `M00 |x0|^2 + M11 |x1|^2 + 2 M01 Re(conj(x0) x1)`. The two
cross terms `conj(x0) x1` and `conj(x1) x0` are complex conjugates, so their sum is twice a real
part. This turns the complex scalar test into real numbers. -/
theorem herm_form_two (M : Matrix (Fin 2) (Fin 2) Real) (hM : M 1 0 = M 0 1)
    (x : Fin 2 -> Complex) :
    (dotProduct (star x) (mulVec (M.map (fun r : Real => (r : Complex))) x)).re
      = M 0 0 * Complex.normSq (x 0) + M 1 1 * Complex.normSq (x 1)
        + 2 * M 0 1 * (starRingEnd Complex (x 0) * x 1).re := by
  -- Expand the two-term sums and take real parts; `ring` collects the cross terms.
  simp [dotProduct, mulVec, Fin.sum_univ_two, Complex.normSq_apply, hM]
  ring

/-- Every fixed complex direction passes the scalar three-moment test, with the source's
margin: for `|x0|^2 + |x1|^2 = 1`, `m = x*Ax`, `b = x*C2x`, `u = |x0| |x1|`:
`b - m^2 >= (u - 4/25)^2/4 + 9/2500`, `m^2 < b < m`, and the two-atom law (mass `m^2/b` at
`b/m`, rest at 0) through its data and identities: `0 < m^2/b < 1`, `0 < b/m < 1`, first moment
`m` and second moment `b`. -/
theorem jay_scalar_test (x : Fin 2 -> Complex)
    (hx : Complex.normSq (x 0) + Complex.normSq (x 1) = 1) :
    let m := (dotProduct (star x) (mulVec (jayA.map (fun r : Real => (r : Complex))) x)).re
    let b := (dotProduct (star x) (mulVec (jayC2.map (fun r : Real => (r : Complex))) x)).re
    let u := norm (x 0) * norm (x 1)
    (u - 4 / 25) ^ 2 / 4 + 9 / 2500 <= b - m ^ 2 /\ m ^ 2 < b /\ b < m /\
      (0 < m ^ 2 / b /\ m ^ 2 / b < 1) /\ (0 < b / m /\ b / m < 1) /\
      m ^ 2 / b * (b / m) = m /\ m ^ 2 / b * (b / m) ^ 2 = b := by
  intro m b u
  -- Step 1: write `m` and `b` as explicit real expressions in `p = |x0|^2`, `q = |x1|^2` and
  -- `r = Re(conj(x0) x1)`, using `herm_form_two` and the entries of `A` and `C2`.
  have hm : m = 1 / 4 * Complex.normSq (x 0) + 3 / 4 * Complex.normSq (x 1) := by
    simp only [m]
    rw [herm_form_two jayA (by simp [jayA])]
    simp [jayA]
  have hb : b = 29 / 400 * Complex.normSq (x 0) + 229 / 400 * Complex.normSq (x 1)
      + 2 * (1 / 25) * (starRingEnd Complex (x 0) * x 1).re := by
    simp only [b]
    rw [herm_form_two jayC2 (by rw [jayC2_eq]; simp), jayC2_eq]
    simp
  -- Step 2: name `p`, `q`, `r` and collect the facts about them. `u^2 = p q` (product of
  -- squared moduli); `|r| <= u` because, for `z = conj(x0) x1`,
  -- `(Re z)^2 <= (Re z)^2 + (Im z)^2 = |z|^2` and `|z| = |x0| |x1|`;
  -- and `u <= 1/2`, because `p + q = 1` and `(p - q)^2 >= 0` give `4 p q <= (p + q)^2 = 1`
  -- (AM-GM).
  set p := Complex.normSq (x 0) with hp
  set q := Complex.normSq (x 1) with hq
  set r := (starRingEnd Complex (x 0) * x 1).re with hr
  have hp0 : 0 <= p := Complex.normSq_nonneg _
  have hq0 : 0 <= q := Complex.normSq_nonneg _
  have hu0 : 0 <= u := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hu2 : u ^ 2 = p * q := by
    simp only [u, hp, hq, Complex.normSq_eq_norm_sq]
    ring
  have hru : |r| <= u := by
    have := Complex.abs_re_le_norm (starRingEnd Complex (x 0) * x 1)
    rw [norm_mul, Complex.norm_conj] at this
    exact this
  have hr1 : -u <= r := neg_le_of_abs_le hru
  have hr2 : r <= u := le_of_abs_le hru
  have hu1 : u <= 1 / 2 := by nlinarith [sq_nonneg (p - q)]
  -- Step 3, the margin. With `q = 1 - p`: `b - m^2 = 1/100 + p q / 4 + 2 r / 25`. The proposed
  -- lower bound expands to `1/100 + u^2/4 - 2 u / 25`. Subtracting it from `b - m^2` and using
  -- `p q = u^2` leaves `2 (r + u) / 25`, which is nonnegative because `r >= -u`.
  have hmargin : (u - 4 / 25) ^ 2 / 4 + 9 / 2500 <= b - m ^ 2 := by
    rw [hm, hb]
    have hq' : q = 1 - p := by linarith
    rw [hq'] at hu2
    rw [hq']
    nlinarith
  -- Step 4, the order facts. `m >= 1/4 > 0`. The margin is at least `9/2500 > 0`, so
  -- `m^2 < b`. For `b < m`: `m - b = 71/400 - 2 r / 25 >= 71/400 - 2 u / 25 >= 55/400 > 0`,
  -- using `r <= u <= 1/2`. Then `b > m^2 >= 0`.
  have hmpos : 0 < m := by rw [hm]; linarith
  have hmb : m ^ 2 < b := by nlinarith [sq_nonneg (u - 4 / 25)]
  have hbm : b < m := by rw [hm, hb]; nlinarith
  have hbpos : 0 < b := by nlinarith
  -- Step 5, the two-atom law. `m^2/b` is in `(0,1)` because `0 < m^2 < b`; `b/m` is in `(0,1)`
  -- because `0 < b < m`; and the two moment identities are field arithmetic (`b`, `m` nonzero).
  refine And.intro hmargin (And.intro hmb (And.intro hbm (And.intro ?_ (And.intro ?_ ?_))))
  . exact And.intro (by positivity) ((div_lt_one hbpos).2 hmb)
  . exact And.intro (by positivity) ((div_lt_one hmpos).2 hbm)
  . constructor
    . field_simp
    . field_simp

/-- The rank-one repair `0.03 v v*` for the unit vector `(1,-1)/sqrt 2`. -/
def jayRepair : Matrix (Fin 2) (Fin 2) Real := !![3 / 200, -3 / 200; -3 / 200, 3 / 200]

/-- The repaired second moment from the brief's check log: `[[7/80, 1/40], [1/40, 47/80]]`. -/
def jayC2rep : Matrix (Fin 2) (Fin 2) Real := !![7 / 80, 1 / 40; 1 / 40, 47 / 80]

/-- `C2' = C2 + R` with `R = (3/200) v v^T` for `v = (1,-1)` (that is `0.03 u u^T` for the unit
vector `u = v / sqrt 2`), and `R` has Rayleigh quotient exactly `0.03` along `v`. -/
theorem jay_repair_eq : jayC2rep = jayC2 + jayRepair /\
    dotProduct jayV (mulVec jayRepair jayV) = 3 / 100 * dotProduct jayV jayV := by
  constructor
  . rw [jayC2_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [jayC2rep, jayRepair]
  -- Second part: the repair is `R = 0.03 v v^T / |v|^2`, so `v^T R v = 0.03 |v|^2`; checked
  -- by direct evaluation at `v = (1,-1)`.
  . simp [jayRepair, jayV, dotProduct, mulVec, Fin.sum_univ_two]
    norm_num

/-- Necessity, as a directional inequality: any real change `D` of `C2` alone that makes the
block matrix positive semidefinite has `v . D v >= 3/50 = 0.03 |v|^2`. The operator-norm
consequence is on paper. Reason: the form of the repaired block matrix at `(-Av, v)` is
`-3/50 + v . D v`, and positive semidefiniteness makes it nonnegative. -/
theorem jay_repair_necessary (D : Matrix (Fin 2) (Fin 2) Real)
    (h : (jayBlock (jayC2 + D)).PosSemidef) :
    3 / 100 * dotProduct jayV jayV <= dotProduct jayV (mulVec D jayV) := by
  -- Evaluate the nonnegative form at the witness `(-Av, v)`.
  have h1 := h.dotProduct_mulVec_nonneg jayW
  simp only [star_trivial] at h1
  -- Expand it: only the lower-right block changes, so the form is the old value `-3/50` plus
  -- `v . D v`.
  simp [jayW, jayBlock, jayC2, jayA, jayS, jayV, dotProduct, mulVec, Fintype.sum_sum_type,
    Fin.sum_univ_two] at h1
  simp [jayV, dotProduct, mulVec, Fin.sum_univ_two]
  -- The goal is `0.06 <= v . D v` in coordinates; it follows from `0 <= -3/50 + v . D v`.
  linarith

/-- Sufficiency: with `C2' = C2 + 0.03 u u^T` for `u = (1,-1)/sqrt 2` the block matrix is
positive semidefinite. Proof
idea: complete squares against `C0 = I`. With `C2' - A^2 = [[1/40,1/40],[1/40,1/40]]` the form at
`(y, z)` equals `|y + A z|^2 + (z0 + z1)^2 / 40`, a sum of squares. -/
theorem jay_repair_posSemidef : (jayBlock jayC2rep).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  -- Symmetry of the block matrix, entry by entry (each of the four blocks is symmetric, and
  -- the two off-diagonal blocks are both `A`).
  . ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [jayBlock, jayA, jayC2rep]
  . intro x
    simp only [star_trivial]
    simp [jayBlock, jayA, jayC2rep, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two]
    -- The form is exactly the sum of the three squares given as hints (the last with weight
    -- `1/40`), so `nlinarith` only has to add them up.
    nlinarith [sq_nonneg (x (Sum.inl 0) + 1 / 4 * x (Sum.inr 0)),
      sq_nonneg (x (Sum.inl 1) + 3 / 4 * x (Sum.inr 1)),
      sq_nonneg (x (Sum.inr 0) + x (Sum.inr 1))]

/-- The cross entry `1/sqrt 40 = sqrt 10 / 20`. -/
noncomputable def jayT : Real := Real.sqrt 10 / 20

/-- `T^2 = 1/40`: `(sqrt 10)^2 = 10`, and `10 / 400 = 1/40`. Every later computation with `K`
reduces its `T^2` terms through this fact. -/
theorem jayT_sq : jayT * jayT = 1 / 40 := by
  have h := Real.mul_self_sqrt (show (0 : Real) <= 10 by norm_num)
  simp only [jayT]
  nlinarith

/-- The positive contraction `K` of the brief's check log. -/
noncomputable def jayK : Matrix (Fin 3) (Fin 3) Real :=
  !![1 / 4, 0, jayT; 0, 3 / 4, jayT; jayT, jayT, 1 / 2]

/-- Compressing `I`, `K`, `K^2` onto the first two coordinates gives `I`, `A`, `C2'`. The
`K^2` corner is `A^2 + T^2 * [[1,1],[1,1]] = A^2 + [[1,1],[1,1]]/40`, which is `C2'`. -/
theorem jayK_compress :
    (1 : Matrix (Fin 3) (Fin 3) Real).submatrix Fin.castSucc Fin.castSucc = 1 /\
    jayK.submatrix Fin.castSucc Fin.castSucc = jayA /\
    (jayK * jayK).submatrix Fin.castSucc Fin.castSucc = jayC2rep := by
  have hs := jayT_sq
  -- Three corner identities, each checked entry by entry; for `K^2` the entries involve
  -- `T * T`, which `hs` replaces by `1/40` (the `linarith` call).
  refine And.intro ?_ (And.intro ?_ ?_)
  . ext i j
    fin_cases i <;> fin_cases j <;> simp
  . ext i j
    fin_cases i <;> fin_cases j <;> simp [jayK, jayA]
  . ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jayK, jayC2rep] <;> linarith

/-- `K` is positive definite: symmetric, and its form is positive at every nonzero real vector.
Proof: write the form as a sum of three squares with positive weights (completing squares in
`x0`, then `x1`, leaving `11/30 x2^2`); the sum vanishes only when all three squares do, which
forces `x = 0`. -/
theorem jayK_posDef : jayK.PosDef := by
  have hs := jayT_sq
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  . ext i j
    fin_cases i <;> fin_cases j <;> simp [jayK]
  . intro x hx
    simp only [star_trivial]
    -- Sum-of-squares form of `x^T K x`. The two completed squares contribute `(4 + 4/3) T^2
    -- x2^2`; subtracting this from the original `x2^2 / 2` and using `T^2 = 1/40` leaves
    -- `1/2 - (16/3)/40 = 11/30`.
    have e : dotProduct x (mulVec jayK x)
        = (x 0 + 4 * jayT * x 2) ^ 2 / 4 + 3 / 4 * (x 1 + 4 / 3 * jayT * x 2) ^ 2
          + 11 / 30 * x 2 ^ 2 := by
      simp [jayK, dotProduct, mulVec, Fin.sum_univ_three]
      linear_combination (-(16 / 3) * x 2 ^ 2) * hs
    rw [e]
    -- Suppose the form is not positive. All three terms are `>= 0`, so each is `0`: first
    -- `x2 = 0`, then the two bracketed squares vanish, so `x0 = x1 = 0`; this contradicts `x != 0`.
    by_contra hle
    apply hx
    have h2 : x 2 = 0 := by
      nlinarith [sq_nonneg (x 0 + 4 * jayT * x 2), sq_nonneg (x 1 + 4 / 3 * jayT * x 2), sq_nonneg (x 2)]
    have ha : (x 0 + 4 * jayT * x 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 + 4 * jayT * x 2), sq_nonneg (x 1 + 4 / 3 * jayT * x 2), sq_nonneg (x 2)]
    have hb : (x 1 + 4 / 3 * jayT * x 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 + 4 * jayT * x 2), sq_nonneg (x 1 + 4 / 3 * jayT * x 2), sq_nonneg (x 2)]
    rw [h2] at ha hb
    have h0 : x 0 = 0 := by simpa using ha
    have h1 : x 1 = 0 := by simpa using hb
    ext i
    fin_cases i <;> simp [h0, h1, h2]

/-- `I - K` is positive definite, by the same sum-of-squares argument with the weights
`3/4`, `1/4`, `11/30` (the diagonal of `I - K` is `3/4, 1/4, 1/2`). Together with
`jayK_posDef` this says `0 < K < I`. -/
theorem jayK_one_sub_posDef : (1 - jayK).PosDef := by
  have hs := jayT_sq
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  . ext i j
    fin_cases i <;> fin_cases j <;> simp [jayK]
  . intro x hx
    simp only [star_trivial]
    -- Sum-of-squares form of `x^T (I - K) x`, with `hs` as before.
    have e : dotProduct x (mulVec (1 - jayK) x)
        = 3 / 4 * (x 0 - 4 / 3 * jayT * x 2) ^ 2 + (x 1 - 4 * jayT * x 2) ^ 2 / 4
          + 11 / 30 * x 2 ^ 2 := by
      simp [jayK, dotProduct, mulVec, Fin.sum_univ_three, Matrix.one_apply]
      linear_combination (-(16 / 3) * x 2 ^ 2) * hs
    rw [e]
    by_contra hle
    apply hx
    have h2 : x 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - 4 / 3 * jayT * x 2), sq_nonneg (x 1 - 4 * jayT * x 2), sq_nonneg (x 2)]
    have ha : (x 0 - 4 / 3 * jayT * x 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - 4 / 3 * jayT * x 2), sq_nonneg (x 1 - 4 * jayT * x 2), sq_nonneg (x 2)]
    have hb : (x 1 - 4 * jayT * x 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - 4 / 3 * jayT * x 2), sq_nonneg (x 1 - 4 * jayT * x 2), sq_nonneg (x 2)]
    rw [h2] at ha hb
    have h0 : x 0 = 0 := by simpa using ha
    have h1 : x 1 = 0 := by simpa using hb
    ext i
    fin_cases i <;> simp [h0, h1, h2]

/-- The shifted determinant of `K`: `det (K - t I) = -(t - 1/2) ((t - 1/2)^2 - 9/80)`, the
characteristic polynomial of `K` up to the sign `(-1)^3`, as an identity in `t`. With
`a = 1/4 - t`, `b = 3/4 - t`, `c = 1/2 - t`, the first two coordinates couple only through the
third, so expansion gives `a b c - (a + b) T^2`; substituting `T^2 = 1/40` gives the
factorization. -/
theorem jayK_charpoly (t : Real) :
    (jayK - diagonal (fun _ => t)).det = -(t - 1 / 2) * ((t - 1 / 2) ^ 2 - 9 / 80) := by
  have hs := jayT_sq
  -- Expand the `3 x 3` determinant by its explicit formula; the result is a polynomial in `t`
  -- and `T`, and `linear_combination (2 t - 1) * hs` supplies the single use of `T^2 = 1/40`.
  rw [det_fin_three]
  simp [jayK, diagonal]
  linear_combination (2 * t - 1) * hs

/-- Companion to `jayK_charpoly`: the shifted determinant vanishes at the three values printed
in the brief's check log, `1/2` and `1/2 +- 3 sqrt 5/20`. -/
theorem jayK_eigenvalues :
    (jayK - diagonal (fun _ => (1 / 2 : Real))).det = 0 /\
    (jayK - diagonal (fun _ => 1 / 2 + 3 * Real.sqrt 5 / 20)).det = 0 /\
    (jayK - diagonal (fun _ => 1 / 2 - 3 * Real.sqrt 5 / 20)).det = 0 := by
  have h5 := Real.mul_self_sqrt (show (0 : Real) <= 5 by norm_num)
  -- `(3 sqrt 5 / 20)^2 = 45/400 = 9/80`, the constant in the factored determinant.
  have hp : (3 * Real.sqrt 5 / 20) ^ 2 = 9 / 80 := by nlinarith
  refine And.intro ?_ (And.intro ?_ ?_)
  -- At `t = 1/2` the first factor `t - 1/2` is zero.
  . rw [jayK_charpoly]
    ring
  -- At `t = 1/2 +- 3 sqrt 5 / 20` the second factor is `(3 sqrt 5/20)^2 - 9/80 = 0`.
  . rw [jayK_charpoly]
    have e : (1 / 2 + 3 * Real.sqrt 5 / 20 - 1 / 2) ^ 2 - 9 / 80 = 0 := by
      rw [<- hp]
      ring
    rw [e, mul_zero]
  . rw [jayK_charpoly]
    have e : (1 / 2 - 3 * Real.sqrt 5 / 20 - 1 / 2) ^ 2 - 9 / 80 = 0 := by
      rw [<- hp]
      ring
    rw [e, mul_zero]

end Connections.Track1A

end
