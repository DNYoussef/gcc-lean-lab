import Connections.Track1A.SpectralCounterexample

/-!
# I23 leftovers: the operator-norm repair and the noise radius

Extends `Connections.Track1A.SpectralCounterexample` (definitions `jayA`, `jayC2`, `jayBlock`,
`jayV`, `jayW`, `jayRepair`, `jayC2rep` and theorems `jay_repair_necessary`, `jay_repair_eq`,
`jay_repair_posSemidef` are reused, not restated). Norms on matrices are the l2 operator norm
(`open scoped Matrix.Norms.L2Operator`); vector lengths are Euclidean, `sqrt (x . x)`.

Sources (the project's private spectral-repair brief and its checking script, not published).

* The brief takes v = (1,-1)/sqrt 2 and the stacked test vector (-Av, v), on which the block
  quadratic form is -0.03. If each Cj changes by at most eps in operator norm, the witness
  changes by at most eps (1 + sqrt5/4)^2, so rejection is guaranteed for eps below 0.0123429;
  the brief calls this a sufficient bound only. It says that with C0 and C1 fixed, every repair
  of C2 has operator norm at least 0.03, and adding 0.03 vv* attains it. For perturbations
  DeltaCj the witness shift is at most maxj ||DeltaCj|| (1 + sqrt5/4)^2, using ||Av|| = sqrt5/4.
* The checking script computes the threshold exactly as 3/100 / (1 + sqrt(5/16))^2 and prints
  0.012342966664469483.

What is proved.

(a) Operator-norm repair (W1a). `jay_repair_opNorm_ge`: any real `D` such that
    `[[I, A], [A, C2 + D]]` is positive semidefinite has `||D|| >= 0.03`.
    `jay_repair_opNorm`: the rank-one repair `0.03 vv*` has `||.|| = 0.03` exactly.
    `jay_min_repair`: 0.03 is the least operator norm of such a `D` (attained).
(b) Noise radius (W1b). The perturbation class, as the source defines it: all three moments
    move, `C0 = I -> I + E0`, `C1 = A -> A + E1` (the same `E1` in both off-diagonal blocks,
    since the source's block matrix has rows `[C0, C1]` and `[C1, C2]`), `C2 -> C2 + E2`, with
    arbitrary real `2 x 2` matrices `Ej` of operator norm at most `eps`.
    `jay_witness_shift`: the witness at `(-Av, v)`, `v = (1,-1)`, moves by at most
    `eps * 2 * (1 + sqrt 5/4)^2`; dividing by `|v|^2 = 2` this is the source's bound for unit `v`.
    `jay_noise_reject`: for every `eps < 0.03 / (1 + sqrt 5/4)^2` every perturbation in the class
    leaves the block matrix not positive semidefinite.
    `jay_noise_radius_bounds`: `0.0123429 < 0.03 / (1 + sqrt 5/4)^2 < 0.012343`, so the
    source's threshold 0.0123429 is inside the proved region and its rounded 0.012343 is not.

Not proved: that `0.03 / (1 + sqrt 5/4)^2` is the largest radius with guaranteed rejection.
It is the radius certified by this one witness vector (the source calls it only a sufficient
bound); a perturbation of norm exactly this size that makes the block positive semidefinite
is not constructed, and none is claimed.

Idea of the argument. (a) The directional inequality `v . D v >= 0.03 |v|^2` (imported
`jay_repair_necessary`) plus the bound "a quadratic form is at most the operator norm times
`|v|^2`" (Cauchy-Schwarz and the definition of the operator norm) gives `||D|| >= 0.03`. The
rank-one repair `R = 0.03 v v^T` (unit `v`) has `R^T R = 0.03 R`, so by the C*-identity
`||R||^2 = ||R^T R|| = 0.03 ||R||`; since `R` has a nonzero entry its norm is positive, so
cancelling gives `||R|| = 0.03`. (b) Take the unnormalized `v = (1,-1)` and the fixed vector
`w = (-Av, v)`. The unperturbed quadratic form at `w` is `v^T (C2 - A^2) v = (-3/100) * 2 = -3/50`.
Perturbing the blocks adds four bilinear terms, each
bounded by `eps` times a product of Euclidean lengths; the lengths are `|Av| = sqrt(5/8)` and
`|v| = sqrt 2`, and the four bounds add up to `eps * 2 * (1 + sqrt5/4)^2`. If that is below
`3/50` the form is still negative at `w`, so the perturbed block matrix is not positive
semidefinite (a positive semidefinite matrix has nonnegative quadratic form everywhere).

Known or not. That a Hermitian matrix's eigenvalues move by at most the 2-norm of a Hermitian
perturbation is the classical Weyl-type bound [Higham2021]. In the symmetric case, our negative
witness also bounds the smallest eigenvalue from above through its Rayleigh quotient. The proof
estimates the quadratic form using the three separate block norms and also applies to the
nonsymmetric perturbations allowed here. We did not find the specific repair norm `0.03` or the
radius stated in the sources consulted; they belong to the example of `SpectralCounterexample`.

References.
* [Higham2021] N. J. Higham, "Eigenvalue Inequalities for Hermitian Matrices", blog post,
  9 March 2021, nhigham.com/2021/03/09/eigenvalue-inequalities-for-hermitian-matrices
  (Weyl inequalities; in the Courant-Fischer section, the bound
  max_k |lambda_k(A+B) - lambda_k(A)| <= ||B||_2; read).
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Connections.JaySkolem

open Connections.Track1A

/-- Euclidean bilinear bound: `|x . M y| <= ||M|| |x| |y|` with the l2 operator norm. -/
theorem bilin_le_opNorm {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n Real)
    (x y : n -> Real) :
    |dotProduct x (mulVec M y)|
      <= norm M * Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := by
  -- view the vectors in Euclidean space, where `sqrt (x . x)` is the norm
  set X : EuclideanSpace Real n := WithLp.toLp 2 x
  set Y : EuclideanSpace Real n := WithLp.toLp 2 y
  set W : EuclideanSpace Real n := WithLp.toLp 2 (mulVec M y)
  have hnorm : forall z : n -> Real,
      norm (WithLp.toLp 2 z : EuclideanSpace Real n) = Real.sqrt (dotProduct z z) := by
    intro z
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [dotProduct, sq]
  -- the operator norm bounds the stretch of every vector: `|M y| <= ||M|| |y|`
  have hW : norm W <= norm M * norm Y := M.l2_opNorm_mulVec Y
  have hin : inner Real X W = dotProduct x (mulVec M y) := by
    simp [X, W, PiLp.inner_apply, dotProduct, mul_comm]
  -- Cauchy-Schwarz: `|<x, M y>| <= |x| |M y|`
  have hcs := abs_real_inner_le_norm X W
  rw [hin] at hcs
  rw [hnorm x] at hcs
  rw [hnorm y] at hW
  have hx0 : 0 <= Real.sqrt (dotProduct x x) := Real.sqrt_nonneg _
  -- chain: Cauchy-Schwarz, then the operator-norm bound times `|x|`, then rearrange
  calc |dotProduct x (mulVec M y)| <= Real.sqrt (dotProduct x x) * norm W := hcs
    _ <= Real.sqrt (dotProduct x x) * (norm M * Real.sqrt (dotProduct y y)) :=
        mul_le_mul_of_nonneg_left hW hx0
    _ = norm M * Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := by ring

/-- (W1a) Any change `D` of `C2` alone that makes the block matrix positive semidefinite has
operator norm at least `0.03`. -/
theorem jay_repair_opNorm_ge (D : Matrix (Fin 2) (Fin 2) Real)
    (h : (jayBlock (jayC2 + D)).PosSemidef) : 3 / 100 <= norm D := by
  -- directional necessity: `v . D v >= 0.03 |v|^2` for `v = (1,-1)`
  have hdir := jay_repair_necessary D h
  have hb := bilin_le_opNorm D jayV jayV
  have hvv : dotProduct jayV jayV = 2 := by
    simp [jayV, dotProduct, Fin.sum_univ_two]
    norm_num
  rw [hvv] at hdir hb
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  -- combine: `0.03 * 2 <= v . D v <= |v . D v| <= ||D|| * 2`, then divide by 2
  have hle := le_trans hdir (le_abs_self _)
  have h2 : 3 / 100 * 2 <= norm D * 2 := by
    calc 3 / 100 * 2 <= |dotProduct jayV (mulVec D jayV)| := hle
      _ <= norm D * Real.sqrt 2 * Real.sqrt 2 := hb
      _ = norm D * 2 := by rw [mul_assoc, hs]
  linarith

/-- (W1a) The rank-one repair `0.03 vv*` (unit `v`) has operator norm exactly `0.03`. Proof by
the C*-identity: `R` is symmetric with `R * R = 0.03 R`, so `||R||^2 = 0.03 ||R||`. -/
theorem jay_repair_opNorm : norm jayRepair = 3 / 100 := by
  -- check `R^T R = 0.03 R` entry by entry on the four entries of the 2 x 2 matrix
  have hsq : jayRepair.conjTranspose * jayRepair = HSMul.hSMul (3 / 100 : Real) jayRepair := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jayRepair, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  -- C*-identity `||R^T R|| = ||R||^2`; with `R^T R = 0.03 R` this reads `||R||^2 = 0.03 ||R||`
  have hcs := l2_opNorm_conjTranspose_mul_self jayRepair
  rw [hsq, norm_smul] at hcs
  -- `R` is not the zero matrix (its `(0,0)` entry is nonzero), so `||R|| > 0` and we may cancel
  have hne : Not (jayRepair = 0) := by
    intro h0
    have := congrFun (congrFun h0 0) 0
    simp [jayRepair] at this
  have hpos : 0 < norm jayRepair := norm_pos_iff.2 hne
  have habs : norm (3 / 100 : Real) = 3 / 100 := by norm_num
  rw [habs] at hcs
  -- `||R|| (||R|| - 0.03) = 0` with `||R|| > 0` forces `||R|| = 0.03`
  rcases mul_eq_zero.1 (show norm jayRepair * (norm jayRepair - 3 / 100) = 0 by
      linear_combination -1 * hcs) with h | h
  . linarith
  . linarith

/-- (W1a) `0.03` is the least operator norm of a change of `C2` alone that restores block
positivity, and the rank-one repair attains it. -/
theorem jay_min_repair :
    IsLeast { r : Real | exists D : Matrix (Fin 2) (Fin 2) Real,
      (jayBlock (jayC2 + D)).PosSemidef /\ norm D = r } (3 / 100) := by
  constructor
  -- membership: the rank-one repair is admissible and has norm 0.03
  . refine Exists.intro jayRepair (And.intro ?_ jay_repair_opNorm)
    rw [<- jay_repair_eq.1]
    exact jay_repair_posSemidef
  -- lower bound: any admissible `D` has norm at least 0.03 by `jay_repair_opNorm_ge`
  . intro r hr
    have hD := hr.choose_spec
    rw [<- hD.2]
    exact jay_repair_opNorm_ge _ hD.1

/-- The block matrix after perturbing all three moments, in the source's layout
`[[C0, C1], [C1, C2]]` with `C0 = I + E0`, `C1 = A + E1`, `C2 = jayC2 + E2`. -/
def jayBlockPert (E0 E1 E2 : Matrix (Fin 2) (Fin 2) Real) :
    Matrix (Sum (Fin 2) (Fin 2)) (Sum (Fin 2) (Fin 2)) Real :=
  fromBlocks (1 + E0) (jayA + E1) (jayA + E1) (jayC2 + E2)

/-- `-(A v)` for `v = (1,-1)`, the top half of the witness `jayW`. -/
def jayNegAv : Fin 2 -> Real := ![-1 / 4, 3 / 4]

/-- The perturbed witness splits into the unperturbed value `-3/50` and four bilinear terms. -/
theorem jay_witness_expand (E0 E1 E2 : Matrix (Fin 2) (Fin 2) Real) :
    dotProduct jayW (mulVec (jayBlockPert E0 E1 E2) jayW)
      = -3 / 50 + (dotProduct jayNegAv (mulVec E0 jayNegAv)
        + dotProduct jayNegAv (mulVec E1 jayV) + dotProduct jayV (mulVec E1 jayNegAv)
        + dotProduct jayV (mulVec E2 jayV)) := by
  simp [jayW, jayBlockPert, jayC2, jayA, jayS, jayV, jayNegAv, dotProduct, mulVec,
    Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]
  -- both sides are explicit polynomials in the entries of `E0, E1, E2`; `ring` matches them
  -- (the unperturbed part evaluates to `-3/50`, the rest is the four bilinear terms)
  ring

/-- `sqrt (5/8) * sqrt 2 = sqrt 5 / 2`, i.e. `|Av| |v| = (sqrt 5/4) * 2` for `v = (1,-1)`. -/
theorem jay_sqrt_prod : Real.sqrt (5 / 8) * Real.sqrt 2 = Real.sqrt 5 / 2 := by
  -- combine into one root: `sqrt (5/8 * 2) = sqrt (5/4) = sqrt 5 / sqrt 4 = sqrt 5 / 2`
  rw [<- Real.sqrt_mul (by norm_num)]
  rw [show (5 / 8 : Real) * 2 = 5 / 4 by norm_num, Real.sqrt_div' 5 (by norm_num : (0 : Real) <= 4)]
  rw [show (4 : Real) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- (W1b) The quadratic form at the fixed witness `(-Av, v)`, `v = (1,-1)`, changes by at most
`eps * 2 * (1 + sqrt 5/4)^2` when each `Ej` has operator norm at most `eps`. For the unit vector
`v/sqrt 2`: scaling the whole stacked vector by `1/sqrt 2` scales the quadratic form by the
square of that factor, so the form and the bound are halved, which is the source's
`|Delta witness| <= eps (1 + sqrt5/4)^2`. -/
theorem jay_witness_shift (E0 E1 E2 : Matrix (Fin 2) (Fin 2) Real) (eps : Real)
    (h0 : norm E0 <= eps) (h1 : norm E1 <= eps) (h2 : norm E2 <= eps) :
    |dotProduct jayW (mulVec (jayBlockPert E0 E1 E2) jayW) - (-3 / 50)|
      <= eps * (2 * (1 + Real.sqrt 5 / 4) ^ 2) := by
  rw [jay_witness_expand]
  -- squared lengths: `|Av|^2 = 5/8` and `|v|^2 = 2`
  have haa : dotProduct jayNegAv jayNegAv = 5 / 8 := by
    simp [jayNegAv, dotProduct, Fin.sum_univ_two]
    norm_num
  have hvv : dotProduct jayV jayV = 2 := by
    simp [jayV, dotProduct, Fin.sum_univ_two]
    norm_num
  -- bound the absolute value of each bilinear term by `||E|| * |x| * |y|`, so the four bounds
  -- can be added after the triangle inequality
  have b0 := bilin_le_opNorm E0 jayNegAv jayNegAv
  have b1 := bilin_le_opNorm E1 jayNegAv jayV
  have b2 := bilin_le_opNorm E1 jayV jayNegAv
  have b3 := bilin_le_opNorm E2 jayV jayV
  rw [haa] at b0 b1 b2
  rw [hvv] at b1 b2 b3
  -- write `p = |Av|`, `q = |v|`; the products `p*p, p*q, q*q` are the needed constants
  set p := Real.sqrt (5 / 8)
  set q := Real.sqrt 2
  have hpp : p * p = 5 / 8 := Real.mul_self_sqrt (by norm_num)
  have hqq : q * q = 2 := Real.mul_self_sqrt (by norm_num)
  have hpq : p * q = Real.sqrt 5 / 2 := jay_sqrt_prod
  have hp0 : 0 <= p := Real.sqrt_nonneg _
  have hq0 : 0 <= q := Real.sqrt_nonneg _
  have hpq0 : 0 <= p * q := mul_nonneg hp0 hq0
  have hpp0 : 0 <= p * p := mul_nonneg hp0 hp0
  have hqq0 : 0 <= q * q := mul_nonneg hq0 hq0
  -- use `||E_j|| <= eps` inside each of the four bounds (all lengths are nonnegative)
  have c0 : norm E0 * p * p <= eps * (p * p) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h0 hpp0
  have c1 : norm E1 * p * q <= eps * (p * q) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hpq0
  have c2 : norm E1 * q * p <= eps * (p * q) := by
    rw [mul_assoc, mul_comm q p]; exact mul_le_mul_of_nonneg_right h1 hpq0
  have c3 : norm E2 * q * q <= eps * (q * q) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h2 hqq0
  -- the four bounds add up to `eps * (p*p + 2 p*q + q*q)`; with `p*p = 5/8`, `p*q = sqrt5/2`,
  -- `q*q = 2` the bracket is `5/8 + sqrt 5 + 2 = 2 (1 + sqrt5/4)^2`, using `sqrt 5 * sqrt 5 = 5`
  have hsum : eps * (p * p) + eps * (p * q) + eps * (p * q) + eps * (q * q)
      = eps * (2 * (1 + Real.sqrt 5 / 4) ^ 2) := by
    have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    rw [hpp, hqq, hpq]
    linear_combination (-(eps / 8)) * h5
  -- cancel the unperturbed value `-3/50`, leaving the four terms
  rw [show -3 / 50 + (dotProduct jayNegAv (mulVec E0 jayNegAv)
        + dotProduct jayNegAv (mulVec E1 jayV) + dotProduct jayV (mulVec E1 jayNegAv)
        + dotProduct jayV (mulVec E2 jayV)) - -3 / 50
      = dotProduct jayNegAv (mulVec E0 jayNegAv)
        + dotProduct jayNegAv (mulVec E1 jayV) + dotProduct jayV (mulVec E1 jayNegAv)
        + dotProduct jayV (mulVec E2 jayV) by ring]
  rw [<- hsum]
  -- triangle inequality, applied three times to the four-term sum, then add the four bounds
  calc _ <= |dotProduct jayNegAv (mulVec E0 jayNegAv)|
        + |dotProduct jayNegAv (mulVec E1 jayV)| + |dotProduct jayV (mulVec E1 jayNegAv)|
        + |dotProduct jayV (mulVec E2 jayV)| := by
        have t1 := abs_add_le (dotProduct jayNegAv (mulVec E0 jayNegAv)
          + dotProduct jayNegAv (mulVec E1 jayV) + dotProduct jayV (mulVec E1 jayNegAv))
          (dotProduct jayV (mulVec E2 jayV))
        have t2 := abs_add_le (dotProduct jayNegAv (mulVec E0 jayNegAv)
          + dotProduct jayNegAv (mulVec E1 jayV)) (dotProduct jayV (mulVec E1 jayNegAv))
        have t3 := abs_add_le (dotProduct jayNegAv (mulVec E0 jayNegAv))
          (dotProduct jayNegAv (mulVec E1 jayV))
        linarith
    _ <= _ := by linarith

/-- The source's radius `0.03 / (1 + sqrt 5/4)^2` (exactly `3/100 / (1 + sqrt(5/16))^2`). -/
def jayNoiseRadius : Real := 3 / 100 / (1 + Real.sqrt 5 / 4) ^ 2

/-- Defining relation of the radius: multiplying it back by `(1 + sqrt 5/4)^2` gives `0.03`. -/
theorem jayNoiseRadius_mul : jayNoiseRadius * (1 + Real.sqrt 5 / 4) ^ 2 = 3 / 100 := by
  have hk : 0 < (1 + Real.sqrt 5 / 4) ^ 2 := by positivity
  -- the denominator is positive, so `x / k * k = x`
  simp only [jayNoiseRadius]
  field_simp

/-- (W1b) Guaranteed rejection: if every moment `Cj` (`j = 0, 1, 2`) moves by a real matrix of
operator norm at most `eps < 0.03 / (1 + sqrt 5/4)^2`, the perturbed block matrix is still not
positive semidefinite (the witness `(-Av, v)` stays negative). -/
theorem jay_noise_reject (E0 E1 E2 : Matrix (Fin 2) (Fin 2) Real) (eps : Real)
    (heps : eps < jayNoiseRadius)
    (h0 : norm E0 <= eps) (h1 : norm E1 <= eps) (h2 : norm E2 <= eps) :
    Not (jayBlockPert E0 E1 E2).PosSemidef := by
  -- suppose the perturbed block matrix were positive semidefinite; its form at `w` is >= 0
  intro hpsd
  have hnn := hpsd.dotProduct_mulVec_nonneg jayW
  simp only [star_trivial] at hnn
  -- the form at `w` is within `eps * 2 * k` of `-3/50`, with `k = (1 + sqrt5/4)^2`
  have hs := jay_witness_shift E0 E1 E2 eps h0 h1 h2
  have hk : 0 < (1 + Real.sqrt 5 / 4) ^ 2 := by positivity
  have hr := jayNoiseRadius_mul
  -- `eps < radius` gives `eps * k < 0.03`
  have hlt : eps * (1 + Real.sqrt 5 / 4) ^ 2 < 3 / 100 := by
    rw [<- hr]
    exact mul_lt_mul_of_pos_right heps hk
  -- upper side of the shift bound: form <= -3/50 + 2 eps k < 0, contradicting form >= 0
  have hup := (abs_le.1 hs).2
  linarith

/-- (W1b) Numerical bracket for the radius: `0.0123429 < 0.03/(1 + sqrt 5/4)^2 < 0.012343`. -/
theorem jay_noise_radius_bounds : 0.0123429 < jayNoiseRadius /\ jayNoiseRadius < 0.012343 := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h50 : 0 <= Real.sqrt 5 := Real.sqrt_nonneg 5
  -- two-sided rational bounds on `sqrt 5` from `sqrt 5 * sqrt 5 = 5` and `sqrt 5 >= 0`:
  -- the two rational endpoints and `sqrt 5` are nonnegative, so squaring preserves their order;
  -- the lower endpoint squared is below 5 and the upper endpoint squared is above 5
  have hlo : 2.2360679 < Real.sqrt 5 := by nlinarith
  have hhi : Real.sqrt 5 < 2.236068 := by nlinarith
  have hk : 0 < (1 + Real.sqrt 5 / 4) ^ 2 := by positivity
  have hr := jayNoiseRadius_mul
  constructor
  -- lower bracket: with `k = (1 + sqrt 5/4)^2 > 0`, multiply by `k` and use the upper bound on
  -- `sqrt 5` to show `0.0123429 * k < 0.03`
  . apply lt_of_mul_lt_mul_right _ (le_of_lt hk)
    rw [hr]
    nlinarith
  -- upper bracket: use the lower bound on `sqrt 5` to show `0.03 < 0.012343 * k`
  . apply lt_of_mul_lt_mul_right _ (le_of_lt hk)
    rw [hr]
    nlinarith

end Connections.JaySkolem

end
