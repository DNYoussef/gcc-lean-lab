import Mathlib

/-!
# Three snapshots that pass every scalar test but fail the joint block test (I23)

Sources.

* `Downloads/math/Physics-Applications.pdf`, page 2 ("02 / 01 / LATTICE FIELD THEORY"):
  "The model requires the block matrix with rows [C0,C1] and [C1,C2] to be positive
   semidefinite" ... "C0 = I, C1 = A = diag(1/4, 3/4), C2 = A^2 + [[1,4],[4,1]] / 100" ...
  "For any unit complex x put m = x*Ax, b = x*C2x and u = |x1x2|. Direct calculation gives
   b - m^2 >= (u - 4/25)^2/4 + 9/2500. Also A - C2 is positive definite. Thus m^2 < b < m. A
   probability measure with mass m^2/b at b/m and the remainder at zero realizes these
   moments." ... "Use v = (1,-1)/sqrt 2 and the stacked test vector (-Av,v). The block
   quadratic form is -0.03." ... "Adding 0.03 vv* to C2 is necessary in norm and sufficient.
   Form K with upper block A, bottom-right 1/2 and cross column (1,1)/sqrt 40. Its eigenvalues
   are 1/2 and 1/2 +- 3 sqrt 5/20. Compressing I, K and K^2 onto the first two coordinates
   gives exactly the repaired data."
* `Physics-Briefs.zip / Jay / Jay-Proofs.zip`, `Checks/Spectrum.log`:
  "Smallest scalar variance 9/2500 block violation -3/100" and "Repaired second moment and
   positive contraction Matrix([[7/80, 1/40], [1/40, 47/80]])", "Eigenvalues [1/2,
   1/2 - 3*sqrt(5)/20, 3*sqrt(5)/20 + 1/2]"; `Checks/Spectrum.py`:
  "assert K.is_positive_definite and (s.eye(3)-K).is_positive_definite".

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

Not formalized: the noise threshold. The exact sufficient radius on paper is
`0.03 / (1 + sqrt 5/4)^2`, approximately 0.0123429667; the source's rounded 0.012343 is slightly
above it (the source calls its value approximate and sufficient).

References (checked 2026-12-16 at the pages named).

* The Schur complement criterion for positive semidefiniteness of a 2 x 2
  block matrix, used in items 1 and 4, is classical; see R. A. Horn and
  C. R. Johnson, "Matrix Analysis", 2nd ed., Cambridge University Press,
  2012, doi:10.1017/CBO9781139020411 (publisher page; no section number is
  given because the text was not read).
* Positive semidefiniteness of this block Hankel matrix is a necessary
  moment condition. Support on a fixed interval imposes additional
  constraints. For such problems on a finite interval see S. M. Zagorodnyuk,
  "Truncated matricial moment problems on a finite interval: the operator
  approach", arXiv:0910.3882 (abstract page).
* We did not search the lattice field theory literature for this specific
  example (scalar tests passing while the block test fails).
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

theorem jayC2_eq : jayC2 = !![29 / 400, 1 / 25; 1 / 25, 229 / 400] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jayC2, jayA, jayS, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Schur complement of `C0 = I` is `C2 - A * A = S`. -/
theorem jay_schur : jayC2 - jayA * jayA = jayS := add_sub_cancel_left _ _

/-- `S (1,1) = 0.05 (1,1)`. -/
theorem jayS_eig_pos : mulVec jayS ![1, 1] = ![1 / 20, 1 / 20] := by
  ext i
  fin_cases i <;> norm_num [jayS, mulVec, dotProduct, Fin.sum_univ_two]

/-- `S (1,-1) = -0.03 (1,-1)`. -/
theorem jayS_eig_neg : mulVec jayS jayV = ![-3 / 100, 3 / 100] := by
  ext i
  fin_cases i <;> norm_num [jayS, jayV, mulVec, dotProduct, Fin.sum_univ_two]

/-- The stacked witness `(-A v, v)`. -/
def jayW : Sum (Fin 2) (Fin 2) -> Real := Sum.elim (-(mulVec jayA jayV)) jayV

/-- The block quadratic form at `(-Av, v)` is `-3/50`; with `|v|^2 = 2` this is the source's
`-0.03` for the unit vector `(1,-1)/sqrt 2`. -/
theorem jay_block_form : dotProduct jayW (mulVec (jayBlock jayC2) jayW) = -3 / 50 /\
    dotProduct jayV jayV = 2 := by
  constructor
  . simp [jayW, jayBlock, jayC2, jayA, jayS, jayV, dotProduct, mulVec, Fintype.sum_sum_type,
      Fin.sum_univ_two]
    norm_num
  . simp [jayV, dotProduct, Fin.sum_univ_two]
    norm_num

/-- The joint data fail: the real block matrix `[[I, A], [A, C2]]` is not positive
semidefinite. -/
theorem jay_block_not_posSemidef : Not (jayBlock jayC2).PosSemidef := by
  intro h
  have h1 := h.dotProduct_mulVec_nonneg jayW
  have h2 := jay_block_form.1
  simp only [star_trivial] at h1
  linarith

/-- The real part of `x* M x` for a real symmetric `2 x 2` matrix. -/
theorem herm_form_two (M : Matrix (Fin 2) (Fin 2) Real) (hM : M 1 0 = M 0 1)
    (x : Fin 2 -> Complex) :
    (dotProduct (star x) (mulVec (M.map (fun r : Real => (r : Complex))) x)).re
      = M 0 0 * Complex.normSq (x 0) + M 1 1 * Complex.normSq (x 1)
        + 2 * M 0 1 * (starRingEnd Complex (x 0) * x 1).re := by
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
  have hm : m = 1 / 4 * Complex.normSq (x 0) + 3 / 4 * Complex.normSq (x 1) := by
    simp only [m]
    rw [herm_form_two jayA (by simp [jayA])]
    simp [jayA]
  have hb : b = 29 / 400 * Complex.normSq (x 0) + 229 / 400 * Complex.normSq (x 1)
      + 2 * (1 / 25) * (starRingEnd Complex (x 0) * x 1).re := by
    simp only [b]
    rw [herm_form_two jayC2 (by rw [jayC2_eq]; simp), jayC2_eq]
    simp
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
  have hmargin : (u - 4 / 25) ^ 2 / 4 + 9 / 2500 <= b - m ^ 2 := by
    rw [hm, hb]
    have hq' : q = 1 - p := by linarith
    rw [hq'] at hu2
    rw [hq']
    nlinarith
  have hmpos : 0 < m := by rw [hm]; linarith
  have hmb : m ^ 2 < b := by nlinarith [sq_nonneg (u - 4 / 25)]
  have hbm : b < m := by rw [hm, hb]; nlinarith
  have hbpos : 0 < b := by nlinarith
  refine And.intro hmargin (And.intro hmb (And.intro hbm (And.intro ?_ (And.intro ?_ ?_))))
  . exact And.intro (by positivity) ((div_lt_one hbpos).2 hmb)
  . exact And.intro (by positivity) ((div_lt_one hmpos).2 hbm)
  . constructor
    . field_simp
    . field_simp

/-- The rank-one repair `0.03 v v*` for the unit vector `(1,-1)/sqrt 2`. -/
def jayRepair : Matrix (Fin 2) (Fin 2) Real := !![3 / 200, -3 / 200; -3 / 200, 3 / 200]

/-- The repaired second moment from `Spectrum.log`: `[[7/80, 1/40], [1/40, 47/80]]`. -/
def jayC2rep : Matrix (Fin 2) (Fin 2) Real := !![7 / 80, 1 / 40; 1 / 40, 47 / 80]

/-- `C2' = C2 + 0.03 vv*`, and the repair has Rayleigh quotient exactly `0.03` along `v`. -/
theorem jay_repair_eq : jayC2rep = jayC2 + jayRepair /\
    dotProduct jayV (mulVec jayRepair jayV) = 3 / 100 * dotProduct jayV jayV := by
  constructor
  . rw [jayC2_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [jayC2rep, jayRepair]
  . simp [jayRepair, jayV, dotProduct, mulVec, Fin.sum_univ_two]
    norm_num

/-- Necessity, as a directional inequality: any real change `D` of `C2` alone that makes the
block matrix positive semidefinite has `v . D v >= 3/50 = 0.03 |v|^2`. The operator-norm
consequence is on paper. -/
theorem jay_repair_necessary (D : Matrix (Fin 2) (Fin 2) Real)
    (h : (jayBlock (jayC2 + D)).PosSemidef) :
    3 / 100 * dotProduct jayV jayV <= dotProduct jayV (mulVec D jayV) := by
  have h1 := h.dotProduct_mulVec_nonneg jayW
  simp only [star_trivial] at h1
  simp [jayW, jayBlock, jayC2, jayA, jayS, jayV, dotProduct, mulVec, Fintype.sum_sum_type,
    Fin.sum_univ_two] at h1
  simp [jayV, dotProduct, mulVec, Fin.sum_univ_two]
  linarith

/-- Sufficiency: with `C2' = C2 + 0.03 vv*` the block matrix is positive semidefinite. -/
theorem jay_repair_posSemidef : (jayBlock jayC2rep).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  . ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [jayBlock, jayA, jayC2rep]
  . intro x
    simp only [star_trivial]
    simp [jayBlock, jayA, jayC2rep, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x (Sum.inl 0) + 1 / 4 * x (Sum.inr 0)),
      sq_nonneg (x (Sum.inl 1) + 3 / 4 * x (Sum.inr 1)),
      sq_nonneg (x (Sum.inr 0) + x (Sum.inr 1))]

/-- The cross entry `1/sqrt 40 = sqrt 10 / 20`. -/
noncomputable def jayT : Real := Real.sqrt 10 / 20

theorem jayT_sq : jayT * jayT = 1 / 40 := by
  have h := Real.mul_self_sqrt (show (0 : Real) <= 10 by norm_num)
  simp only [jayT]
  nlinarith

/-- The positive contraction `K` of `Spectrum.log`. -/
noncomputable def jayK : Matrix (Fin 3) (Fin 3) Real :=
  !![1 / 4, 0, jayT; 0, 3 / 4, jayT; jayT, jayT, 1 / 2]

/-- Compressing `I`, `K`, `K^2` onto the first two coordinates gives `I`, `A`, `C2'`. -/
theorem jayK_compress :
    (1 : Matrix (Fin 3) (Fin 3) Real).submatrix Fin.castSucc Fin.castSucc = 1 /\
    jayK.submatrix Fin.castSucc Fin.castSucc = jayA /\
    (jayK * jayK).submatrix Fin.castSucc Fin.castSucc = jayC2rep := by
  have hs := jayT_sq
  refine And.intro ?_ (And.intro ?_ ?_)
  . ext i j
    fin_cases i <;> fin_cases j <;> simp
  . ext i j
    fin_cases i <;> fin_cases j <;> simp [jayK, jayA]
  . ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jayK, jayC2rep] <;> linarith

/-- `K` is positive definite (source: `K.is_positive_definite`). -/
theorem jayK_posDef : jayK.PosDef := by
  have hs := jayT_sq
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  . ext i j
    fin_cases i <;> fin_cases j <;> simp [jayK]
  . intro x hx
    simp only [star_trivial]
    have e : dotProduct x (mulVec jayK x)
        = (x 0 + 4 * jayT * x 2) ^ 2 / 4 + 3 / 4 * (x 1 + 4 / 3 * jayT * x 2) ^ 2
          + 11 / 30 * x 2 ^ 2 := by
      simp [jayK, dotProduct, mulVec, Fin.sum_univ_three]
      linear_combination (-(16 / 3) * x 2 ^ 2) * hs
    rw [e]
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

/-- `I - K` is positive definite (source: `(s.eye(3)-K).is_positive_definite`). -/
theorem jayK_one_sub_posDef : (1 - jayK).PosDef := by
  have hs := jayT_sq
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  . ext i j
    fin_cases i <;> fin_cases j <;> simp [jayK]
  . intro x hx
    simp only [star_trivial]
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

/-- The shifted determinant of `K`: `det (K - t I) = -(t - 1/2) ((t - 1/2)^2 - 9/80)`. -/
theorem jayK_charpoly (t : Real) :
    (jayK - diagonal (fun _ => t)).det = -(t - 1 / 2) * ((t - 1 / 2) ^ 2 - 9 / 80) := by
  have hs := jayT_sq
  rw [det_fin_three]
  simp [jayK, diagonal]
  linear_combination (2 * t - 1) * hs

/-- Companion to `jayK_charpoly`: the shifted determinant vanishes at the three values printed
in `Spectrum.log`, `1/2` and `1/2 +- 3 sqrt 5/20`. -/
theorem jayK_eigenvalues :
    (jayK - diagonal (fun _ => (1 / 2 : Real))).det = 0 /\
    (jayK - diagonal (fun _ => 1 / 2 + 3 * Real.sqrt 5 / 20)).det = 0 /\
    (jayK - diagonal (fun _ => 1 / 2 - 3 * Real.sqrt 5 / 20)).det = 0 := by
  have h5 := Real.mul_self_sqrt (show (0 : Real) <= 5 by norm_num)
  have hp : (3 * Real.sqrt 5 / 20) ^ 2 = 9 / 80 := by nlinarith
  refine And.intro ?_ (And.intro ?_ ?_)
  . rw [jayK_charpoly]
    ring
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
