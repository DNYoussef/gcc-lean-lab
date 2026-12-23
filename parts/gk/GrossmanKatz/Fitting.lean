import GrossmanKatz.Base

/-!
# Geometry, centroids and least squares

Each axis has its own scale. Distances are
encoded on the second axis. Losses are the sums of *decoded* squared residuals.
Since the square root is strictly increasing on nonnegative reals, the strict order of
these losses is the strict order of the generated deviations (`deviation`, the encoded
square root of the total loss; it decodes to the square root of the loss).
A scale is a bijection from the real numbers to the values on an axis; `alpha.symm` and
`beta.symm` read real coordinates.

The sample is indexed by any finite type. Repeated abscissas are allowed.
Two distinct abscissas suffice for uniqueness of the fitted curve within the family of generated
straight lines.

## What this file proves

Geometry. Put the point (x, y) of A x B at the complex number whose real part is the coordinate
of x under `alpha` and whose imaginary part is the coordinate of y under `beta` (`plane`). The
distance of two points is the ordinary Euclidean distance of their images, encoded back into B
(`distance`). Decoded with `beta.symm` it is an ordinary Euclidean metric; the file states this
with the zero, sum and order of B (`distance_eq_zero_iff`, `distance_comm`, `distance_triangle`).
It is unchanged when both points are moved by the same generated translation
(`distance_translate`), and two lines through a point whose coordinate slopes multiply to -1
obey Pythagoras (`pythagoras`).

Centroids. The centroid has the mean of the decoded inputs and the mean of the decoded outputs
as its coordinates. For a nonempty sample, `scatter_identity` says that the sum of squared
decoded distances from a
point p to the sample equals the same sum at the centroid plus (sample size) times the squared
decoded distance from p to the centroid. `centroid_strict_min` follows: for a nonempty sample
the centroid is the only point minimising that sum.

Least squares in real coordinates. `slope` is the sum of products of centred inputs and
outputs divided by the sum of squared centred inputs, and `intercept` makes the line pass
through the two means. With two distinct inputs, `normal_equations` shows that the residuals
sum to zero and are orthogonal to the inputs, `sse_identity` splits the loss of any trial line
(m, c) into the loss of the fitted line plus a sum of squares, and `sse_strict_min` reads off
that the fitted line is the only minimiser.

Transport to generated arithmetics. A generated line is `uniform alpha beta m c`, a real
line in coordinates. Its loss is the real loss of the decoded data (`loss_uniform`), so, when
two inputs differ, the best generated line is the real fit, encoded back (`fitted_isBest`,
`existsUnique_best`).
`isBest_iff_coord` says more generally that being best in a family is the same as being
best for the decoded data in the decoded family. The two classical cases are the exponential
model (identity input, geometric output) and the power model (both geometric), `exponential_fit`
and `bigeometric_fit`. They minimise squared logarithms of ratios (`loss_geometric`), not
squared errors of the raw values.

Trend for equally spaced data. For n + 1 grid points with n > 0 and a nonzero step, the least
squares slope is a weighted arithmetic average of the n adjacent slopes. The weight of gap i is
(i + 1)(n - i), the number of pairs of sample points on opposite sides of that gap
(`slope_eq_weighted_trend`). The proof combines the normal equations with summation by parts
(`gapWeight_sum`).
`no_symmetric_trend` shows that on the four-point unit grid no rule M(a, b, c) of the three
adjacent differences that is unchanged by swapping a and b can give the fitted slope for
every sample.

## How the route compares with the literature

Statement. [GrossmanKatz1972], Section 10.2, pp. 75-78, defines distance by encoding
the Euclidean distance in decoded coordinates. Section 10.4, pp. 79-80, gives the best
fit in an arbitrary family by decoding the data and family, fitting and encoding.
Compare `isBest_iff_coord`. The point of means lies on the fitted line. Specific
minimization statements for centroids appear in Section 7.2 of [Grossman1979],
pp. 67-68, and [Grossman1983], p. 80. Their Sections 8.3-8.4, pp. 72-74 and 86-88
respectively, give the exponential and power fits. Both take logs of the outputs.
Only the power fit also takes logs of the inputs.
The result `scatter_identity` is the discrete form of
the parallel axis theorem (Huygens-Steiner) as stated in [WikiParallelAxis2026], which gives it for
a continuous body and in matrix form for particles; the proof is the same: expand the square
about the centroid and note that the cross term is a multiple of a sum of deviations from the
centroid, which is zero. [WikiSimpleReg2026] gives the slope as a ratio of centred sums, the
intercept that puts the line through the point of means. [WikiOLS2026] derives the normal
equations by calculus and proves minimality by completing the square in matrix form (section
"Derivation without calculus"). Here `normal_equations` is checked
directly from the explicit coefficients, and `sse_identity` expands the loss at a trial line
about the fitted line and kills the two cross terms with the two normal equations. That is
the scalar counterpart of the matrix completion of the square, so we call it a variant of the
published route, not a new one.

[GrossmanKatz1972], Section 10.5, p. 81, asks for a trend giving the least-squares
slope on equally spaced data. Under the grid conditions above, `slope_eq_weighted_trend`
gives one using position-dependent weights. On four unit-spaced points,
`no_symmetric_trend` rules out a rule for all outputs invariant under interchange
of the first two adjacent slopes.

Compare [Ding2024], Theorem 2.1 in Problem 2.2. For at least two observations with
pairwise distinct inputs the fitted slope averages all pairwise slopes with weights
proportional to squared input differences. With ties but positive input spread one can omit
pairs with equal inputs. They contribute zero to both the sum of cross products of
differences and the sum of squared input differences.
On a grid with nonzero step, the slope between points p < q is the
mean of the q - p adjacent slopes between them, so its squared-distance weight contributes to
each of those slopes in proportion to q - p. For gap i, summing over p <= i < q gives
(i + 1)(n - i)(n + 1) / 2, and the common factor (n + 1) / 2 cancels when the weights are
normalized, leaving the weights used here. This last step is our calculation.
The cited exercise asks for a proof. Here the proof starts from the normal equations
and sums by parts. For this grid the fitted slope is thus a weighted average of
adjacent slopes. We make no priority claim for the identity.
In the passages consulted, [Kostinski2025] gives the slope as a combination of the
output values with coefficients linear in position; `gapWeight_sum` shows how linear
coefficients arise here, by subtracting the weights on the two sides of each point.
[WikiSumByParts2026] states the identity behind `gapWeight_sum`. We did not find a statement
like `no_symmetric_trend` in the sources consulted.

## References

* [GrossmanKatz1972] M. Grossman and R. Katz, Non-Newtonian Calculus, Lee Press, 1972,
  fourth printing, 1978, ISBN 0912938013.
* [Grossman1979] Michael Grossman, The First Nonlinear System of Differential and Integral
  Calculus, Mathco, first printing, 1979.
* [Grossman1983] Michael Grossman, Bigeometric Calculus: A System with a Scale-Free Derivative,
  Archimedes Foundation, first printing, 1983.
* [Ding2024] P. Ding, "Linear Model and Extensions", arXiv:2401.00649v2 (2025),
  Section 2.3, Problem 2.2, Theorem 2.1, printed p. 10 (pairwise slopes).
* [Kostinski2025] A. Kostinski, G. Ierley and S. Kostinski, "Least Squares as Random Walks",
  arXiv:2503.20965 (2025), equations 7 to 12 (slope for equally spaced inputs from a walk).
* [WikiParallelAxis2026] Wikipedia, "Parallel axis theorem" (sections on polar moment of inertia and
  the moment of inertia matrix; opened 2026-12).
* [WikiSimpleReg2026] Wikipedia, "Simple linear regression" (opened 2026-12).
* [WikiOLS2026] Wikipedia, "Proofs involving ordinary least squares" (opened 2026-12).
* [WikiSumByParts2026] Wikipedia, "Summation by parts", section Statement (opened 2026-12).
-/

noncomputable section
open Finset
namespace GK.Fit

variable {A B ι : Type*} (α : Scale A) (β : Scale B)

section Geometry

/-- Use the complex plane as a Euclidean coordinate space. The point `(x, y)` goes to the complex
number with real part the coordinate of `x` under `alpha` and imaginary part the coordinate of
`y` under `beta`. The real and imaginary parts recover the two decoded coordinates, and the norm
of a difference of two such numbers is the Euclidean distance of the points. -/
def plane (p : A × B) : ℂ := ⟨α.symm p.1, β.symm p.2⟩

/-- `plane` is one-to-one: the complex number gives back both decoded coordinates, and decoding
is injective because `alpha.symm` and `beta.symm` are bijections. -/
theorem plane_injective : Function.Injective (plane α β) := by
  intro p q h
  exact Prod.ext (α.symm.injective (congrArg Complex.re h))
    (β.symm.injective (congrArg Complex.im h))

/-- The distance of two points: the Euclidean distance of their images under `plane`, encoded
into `B`. To read it as a real number apply `beta.symm`. -/
def distance (p q : A × B) : B := β (dist (plane α β p) (plane α β q))

/-- Pythagoras in coordinates: the distance is the encoding of the square root of the sum of the
squared differences of decoded inputs and of decoded outputs. -/
theorem distance_formula (p q : A × B) :
    distance α β p q = β (Real.sqrt ((α.symm p.1 - α.symm q.1)^2 +
      (β.symm p.2 - β.symm q.2)^2)) := by
  simp [distance, dist_eq_norm, Complex.norm_def, Complex.normSq_apply, plane, sq]

/-- The decoded distance squared is the sum of the squared decoded coordinate differences. The
square root and the square cancel because a sum of two squares is nonnegative
(`Real.sq_sqrt`). This formula lets `scatter_identity` split its sum into one sum per
coordinate. -/
theorem distance_sq (p q : A × B) :
    (β.symm (distance α β p q))^2 =
      (α.symm p.1 - α.symm q.1)^2 + (β.symm p.2 - β.symm q.2)^2 := by
  rw [distance_formula, Equiv.symm_apply_apply, Real.sq_sqrt (by positivity)]

/-- A decoded distance is nonnegative, because it is a norm. -/
theorem distance_nonneg (p q : A × B) : 0 ≤ β.symm (distance α β p q) := by
  simp only [distance, Equiv.symm_apply_apply]
  exact dist_nonneg

/-- The distance of two points is the zero `beta 0` of `B` exactly when the points coincide: the
norm of a difference vanishes only for equal vectors, and `plane` is injective. -/
theorem distance_eq_zero_iff (p q : A × B) :
    distance α β p q = β 0 ↔ p = q := by
  -- encoded values agree iff the real values agree; dist = 0 iff the two plane points agree
  rw [distance, β.injective.eq_iff, dist_eq_zero, (plane_injective α β).eq_iff]

/-- The distance is symmetric, since the Euclidean distance is. -/
theorem distance_comm (p q : A × B) : distance α β p q = distance α β q p := by
  rw [distance, distance, dist_comm]

/-- Triangle inequality: the decoded distance from `p` to `r` is at most the decoded sum of the
distances from `p` to `q` and from `q` to `r` (the sum taken in the arithmetic of `B`, that is, as
real numbers after decoding). It is the triangle inequality for complex numbers. -/
theorem distance_triangle (p q r : A × B) :
    β.symm (distance α β p r) ≤ β.symm (add β (distance α β p q) (distance α β q r)) := by
  simp only [distance, add, Equiv.symm_apply_apply]
  exact dist_triangle _ _ _

/-- Translation by `v`: add the first components in the arithmetic of `A` and the second in that
of `B`. In decoded coordinates this adds the vector of `v` to the vector of `p`. -/
def translate (v p : A × B) : A × B := (add α p.1 v.1, add β p.2 v.2)

/-- In the plane, a generated translation is ordinary vector addition. -/
@[simp] theorem plane_translate (v p : A × B) :
    plane α β (translate α β v p) = plane α β p + plane α β v := by
  apply Complex.ext <;> simp [plane, translate, add]

/-- Moving both points by the same translation leaves the distance unchanged: the difference of
the two plane points is the same, so the norm is (`dist_add_right`). -/
theorem distance_translate (v p q : A × B) :
    distance α β (translate α β v p) (translate α β v q) = distance α β p q := by
  simp only [distance, plane_translate, dist_add_right]

/-- Translating twice by the same vector `v`, from `p` to `q` and from `q` to `r`, gives one
displacement of twice that vector. In real coordinates, if `V` is the decoded vector of `v`, the
step lengths are |V| and |V| and the full length is |2 V| = 2 |V|. Encoding this equality gives
the statement: the distance from `p` to `q` plus the distance from `q` to `r`, added in `B`,
equals the distance from `p` to `r`. -/
theorem translate_twice (v p : A × B) :
    let q := translate α β v p
    let r := translate α β v q
    add β (distance α β p q) (distance α β q r) = distance α β p r := by
  simp only [distance, add, plane_translate, dist_eq_norm, Equiv.symm_apply_apply]
  -- in the decoded plane the three differences are -V, -V and -2 V, where V is the coordinate
  -- vector of v (pure vector algebra)
  rw [show plane α β p - (plane α β p + plane α β v) = -plane α β v by abel,
      show plane α β p + plane α β v - (plane α β p + plane α β v + plane α β v)
        = -plane α β v by abel,
      show plane α β p - (plane α β p + plane α β v + plane α β v)
        = -(2 * plane α β v) by ring]
  -- the norm of -v is |v| and the norm of -(2 v) is 2 |v| (the norm is homogeneous), so both
  -- sides are 2 |v|; the last `ring` closes |v| + |v| = 2 * |v|
  simp [norm_mul]
  ring

/-- Point on the generated line of coordinate slope m through p: moving the decoded input by `t`
moves the decoded output by `m * t`. -/
def offset (p : A × B) (m t : ℝ) : A × B :=
  (α (α.symm p.1 + t), β (β.symm p.2 + m * t))

/-- The point `offset p m t` lies on the generated line `uniform alpha beta m c` with
`c = y - m * x`, where `x`, `y` are the decoded coordinates of `p`. That line passes through `p`
(t = 0) and has coordinate slope `m`. -/
theorem offset_uniform (p : A × B) (m t : ℝ) :
    uniform α β m (β.symm p.2 - m * α.symm p.1) (offset α β p m t).1 =
      (offset α β p m t).2 := by
  -- unfold; the line value decodes to m (x + t) + (y - m x), which equals y + m t (the decoded
  -- output of the offset point) after cancelling m x
  simp only [uniform, lift, offset, Equiv.symm_apply_apply]
  congr 1
  ring

/-- Pythagoras for lines through p with negative reciprocal slopes in coordinates. If `q` is on
the line of coordinate slope `m` through `p` and `r` is on the line of slope `n` through `p`,
with `m * n = -1`, then (distance p q)^2 + (distance p r)^2 = (distance q r)^2, with the squares
and the sum taken in the arithmetic of `B`. Reason: the displacement vectors are (s, m s) and
(t, n t), whose dot product s t (1 + m n) is zero. -/
theorem pythagoras (p : A × B) {m n : ℝ} (h : m * n = -1) (s t : ℝ) :
    let q := offset α β p m s
    let r := offset α β p n t
    add β (mul β (distance α β p q) (distance α β p q))
      (mul β (distance α β p r) (distance α β p r)) =
      mul β (distance α β q r) (distance α β q r) := by
  -- decode: the generated sum and product become + and * of real numbers, and `distance_sq`
  -- writes each squared decoded distance as a sum of squared coordinate differences
  simp only [add, mul, Equiv.symm_apply_apply, ← sq, distance_sq, offset]
  -- two encoded numbers are equal when the real numbers are, which leaves a real identity
  apply β.injective.eq_iff.mpr
  -- left side minus right side is 2 s t (1 + m n), which vanishes because m n = -1;
  -- `linear_combination` checks that this difference is 2 s t times (m n - (-1))
  linear_combination (2 * s * t) * h

end Geometry

variable [Fintype ι]

section Center

/-- The arithmetic mean of the values of `z`: their sum divided by the number of indices (zero
for an empty index type, by Lean's convention for division). -/
def mean (z : ι → ℝ) : ℝ := (∑ i, z i) / Fintype.card ι

/-- The deviation of the `i`-th value from the mean. -/
def center (z : ι → ℝ) (i : ι) : ℝ := z i - mean z

/-- The sum of squared deviations from the mean. Dividing it by the sample size gives the variance
of the equally weighted data when the sample is nonempty. -/
def spread (z : ι → ℝ) : ℝ := ∑ i, (center z i)^2

/-- If two values of `z` differ, the spread is positive. It is a sum of squares, each at least
zero, so it is positive as soon as one term is positive. -/
theorem spread_pos {z : ι → ℝ} (hz : ∃ i j, z i ≠ z j) : 0 < spread z := by
  obtain ⟨i, j, hij⟩ := hz
  apply sum_pos' (fun _ _ => sq_nonneg _)
  -- the values z i and z j differ, so they cannot both equal the mean: if z i is the mean, then
  -- z j is not, and otherwise z i already is not
  by_cases hi : z i = mean z
  · exact ⟨j, mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr (hi ▸ hij.symm))⟩
  · exact ⟨i, mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩

/-- The centroid of the sample: the encoded mean of the decoded inputs paired with the encoded
mean of the decoded outputs. -/
def centroid (x : ι → A) (y : ι → B) : A × B :=
  (α (mean (α.symm ∘ x)), β (mean (β.symm ∘ y)))

/-- The sum of the squared decoded distances from `p` to the sample points `(x i, y i)`. -/
def scatter (x : ι → A) (y : ι → B) (p : A × B) : ℝ :=
  ∑ i, (β.symm (distance α β p (x i, y i)))^2

variable [Nonempty ι]

/-- The mean times the count is the sum. This proof uses nonemptiness to cancel the count. -/
theorem mean_mul_card (z : ι → ℝ) : mean z * Fintype.card ι = ∑ i, z i :=
  div_mul_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne'

/-- For a nonempty sample, deviations from the mean sum to zero: the sum of the values minus the
count times the mean is
zero. This cancels the cross term in `sum_sq_shift`; the regression loss decomposition later
also needs the input-weighted normal equation. -/
theorem sum_center (z : ι → ℝ) : ∑ i, center z i = 0 := by
  simp only [center, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_comm, mean_mul_card, sub_self]

/-- For a nonempty sample, adding a constant `t` to every value adds `t` to the mean. -/
theorem mean_shift (z : ι → ℝ) (t : ℝ) : mean (fun i => z i + t) = mean z + t := by
  -- multiply both sides by the (nonzero) count, which turns the means into sums
  apply mul_right_cancel₀ (Nat.cast_pos.mpr (Fintype.card_pos (α := ι)) : 0 < (Fintype.card ι : ℝ)).ne'
  simp only [mean_mul_card, add_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- For a nonempty sample, translating every sample point by `v` translates the centroid by `v`:
the means of the decoded coordinates shift by the decoded coordinates of `v` (`mean_shift`). -/
theorem centroid_translate (x : ι → A) (y : ι → B) (v : A × B) :
    centroid α β (fun i => add α (x i) v.1) (fun i => add β (y i) v.2) =
      translate α β v (centroid α β x y) := by
  simp only [centroid, translate, add, Function.comp_def, Equiv.symm_apply_apply, mean_shift]

/-- One-dimensional parallel axis theorem (Huygens-Steiner): the sum of (t - z_i)^2 equals the
sum of (mean - z_i)^2 plus the count times (t - mean)^2. Needs a nonempty index type only through
`sum_center`. -/
theorem sum_sq_shift (z : ι → ℝ) (t : ℝ) :
    ∑ i, (t - z i)^2 = (∑ i, (mean z - z i)^2) + Fintype.card ι * (t - mean z)^2 := by
  calc
    -- write t - z_i = (mean - z_i) + (t - mean) and expand the square; since mean - z_i is
    -- minus the deviation, the cross term is minus 2 (t - mean) times the deviation
    _ = ∑ i, ((mean z - z i)^2 + (t - mean z)^2 - (2 * (t - mean z)) * center z i) := by
      apply sum_congr rfl
      intro i _
      unfold center
      ring
    -- split the sum into its three parts; the cross term is a constant times the sum of the
    -- deviations, which is zero (`sum_center`); the middle term is constant, so it sums to count
    -- times (t - mean)^2
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_center]
      simp [nsmul_eq_mul]

/-- For a nonempty sample, the excess over the scatter at the centroid equals the sample size times
the
squared decoded distance to the centroid. This is the parallel axis theorem for equal masses: the
squared distances split into a horizontal and a vertical part, and each part is handled by
`sum_sq_shift`. -/
theorem scatter_identity (x : ι → A) (y : ι → B) (p : A × B) :
    scatter α β x y p = scatter α β x y (centroid α β x y) +
      Fintype.card ι * (β.symm (distance α β p (centroid α β x y)))^2 := by
  -- the squared distances are sums of horizontal and vertical squared differences
  -- (`distance_sq`), so the sum splits into one sum per axis
  simp only [scatter, distance_sq, sum_add_distrib, centroid, Equiv.symm_apply_apply]
  rw [show (∑ i, (α.symm p.1 - α.symm (x i))^2) =
        _ from sum_sq_shift (α.symm ∘ x) (α.symm p.1),
      show (∑ i, (β.symm p.2 - β.symm (y i))^2) =
        _ from sum_sq_shift (β.symm ∘ y) (β.symm p.2)]
  -- the two axis identities add up to the claim; `ring` regroups the terms
  simp only [Function.comp_apply]
  ring

/-- For a nonempty sample, every point other than the centroid has a strictly larger sum of
squared decoded distances. By `scatter_identity` the excess is the sample size times a positive square. -/
theorem centroid_strict_min (x : ι → A) (y : ι → B) {p : A × B}
    (h : p ≠ centroid α β x y) :
    scatter α β x y (centroid α β x y) < scatter α β x y p := by
  -- p differs from the centroid, so their distance is not zero
  have hn : β.symm (distance α β p (centroid α β x y)) ≠ 0 := by
    intro he
    apply h
    rw [← distance_eq_zero_iff α β]
    exact β.symm_apply_eq.mp he
  -- the excess is (count) * (nonzero distance)^2, a positive number
  rw [scatter_identity α β x y p]
  exact lt_add_of_pos_right _ (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (sq_pos_of_ne_zero hn))

end Center

section Regression

/-- Slope and intercept of the fitted straight line, in real coordinates.
The fit is unique when the sample has two distinct input coordinates. The slope is the sum of
products of centred inputs and outputs divided by the sum of squared centred inputs. With two
distinct inputs and the same normalisation in both sums this is covariance over input variance;
for zero input spread Lean returns zero by its convention for division. -/
def slope (x y : ι → ℝ) : ℝ := (∑ i, center x i * center y i) / spread x

/-- The intercept that makes the fitted line pass through the point of means. -/
def intercept (x y : ι → ℝ) : ℝ := mean y - slope x y * mean x

/-- The signed error of the line `m * t + c` at the `i`-th sample point: prediction minus value. -/
def residual (x y : ι → ℝ) (m c : ℝ) (i : ι) : ℝ := m * x i + c - y i

/-- The sum of squared residuals of the line `m * t + c`. -/
def sse (x y : ι → ℝ) (m c : ℝ) : ℝ := ∑ i, (residual x y m c i)^2

/-- At the fitted coefficients the residual is slope times the centred input minus the centred
output. Substituting `c = ybar - m * xbar` gives `m x + c - y = m (x - xbar) - (y - ybar)`. -/
theorem residual_center (x y : ι → ℝ) (i : ι) :
    residual x y (slope x y) (intercept x y) i =
      slope x y * center x i - center y i := by
  -- unfold the three definitions; the claim is a polynomial identity in the real values
  unfold residual intercept center
  ring

/-- For a nonempty sample, the residuals of the fitted line sum to zero. By `residual_center`
each residual is a combination of two centred values, and centred values sum to zero
(`sum_center`). -/
theorem sum_residual [Nonempty ι] (x y : ι → ℝ) :
    ∑ i, residual x y (slope x y) (intercept x y) i = 0 := by
  simp only [residual_center, sum_sub_distrib, ← mul_sum, sum_center, mul_zero, sub_zero]

/-- Both normal equations, including the equation for the slope: the residuals sum to zero and
the residuals weighted by the inputs sum to zero. The proof uses two distinct input values to make
the spread positive, so that the division in the slope formula can be undone. -/
theorem normal_equations {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y : ι → ℝ) :
    (∑ i, residual x y (slope x y) (intercept x y) i) = 0 ∧
    (∑ i, x i * residual x y (slope x y) (intercept x y) i) = 0 := by
  -- two distinct inputs exist, so the index type is nonempty
  letI : Nonempty ι := ⟨hx.choose⟩
  -- the first equation is `sum_residual`; only the second is left
  refine ⟨sum_residual x y, ?_⟩
  -- write x_i = (x_i - xbar) + xbar. Then x_i r_i = slope (x_i - xbar)^2 - (x_i - xbar)(y_i - ybar)
  -- + xbar r_i, using the formula of `residual_center`
  calc
    _ = ∑ i, ((slope x y * (center x i)^2 - center x i * center y i) +
        mean x * residual x y (slope x y) (intercept x y) i) := by
      apply sum_congr rfl
      intro i _
      rw [residual_center]
      unfold center
      ring
    -- sum the three parts: the xbar r_i part is zero by the first equation, and what remains
    -- is slope * spread minus the sum of products of centred values, which is zero because
    -- that is the definition of the slope (division by the positive spread undone)
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_residual,
        mul_zero, add_zero]
      change slope x y * spread x - _ = 0
      rw [slope, div_mul_cancel₀ _ (spread_pos hx).ne', sub_self]

/-- Orthogonal decomposition of the loss at arbitrary trial coefficients, for a sample with two
distinct input values: the loss of the line
(m, c) is the loss of the fitted line plus the sum of squares of the difference of the two lines
at the inputs. The residual of (m, c) is the fitted residual plus that difference, and the
cross terms vanish by the two normal equations (the residual vector is orthogonal to the
constants and to the inputs), as in Pythagoras. -/
theorem sse_identity {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y : ι → ℝ) (m c : ℝ) :
    sse x y m c = sse x y (slope x y) (intercept x y) +
      ∑ i, ((m - slope x y) * x i + (c - intercept x y))^2 := by
  obtain ⟨h₁, h₂⟩ := normal_equations hx y
  let r := residual x y (slope x y) (intercept x y)
  -- residual(m, c) = r_i + d_i with d_i = (m - slope) x_i + (c - intercept); expand the square:
  -- r_i^2 + d_i^2 + 2 (m - slope) x_i r_i + 2 (c - intercept) r_i
  calc
    _ = ∑ i, ((r i)^2 + ((m - slope x y) * x i + (c - intercept x y))^2 +
        (2 * (m - slope x y)) * (x i * r i) + (2 * (c - intercept x y)) * r i) := by
      unfold sse
      apply sum_congr rfl
      intro i _
      dsimp only [r, residual]
      ring
    -- sum term by term; the two cross-term sums are constants times the sums in the normal
    -- equations, so both are zero, leaving the loss of the fitted line plus the sum of d_i^2
    _ = _ := by
      dsimp only [r]
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
        h₁, h₂, mul_zero, mul_zero, add_zero, add_zero]
      rfl

/-- The explicit coefficients uniquely minimize squared residuals: with two distinct inputs,
every other pair (m, c) has a strictly larger sum of squared residuals. By `sse_identity` the
excess is a sum of squares, and it is positive because the difference of the two lines cannot
vanish at two distinct inputs unless the lines coincide. -/
theorem sse_strict_min {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y : ι → ℝ) {m c : ℝ}
    (h : (m, c) ≠ (slope x y, intercept x y)) :
    sse x y (slope x y) (intercept x y) < sse x y m c := by
  rw [sse_identity hx y m c]
  apply lt_add_of_pos_right
  -- a sum of squares is positive if one term is, so it suffices to find an input where the
  -- difference of the two lines is not zero
  apply sum_pos' (fun _ _ => sq_nonneg _)
  have exists_ne : ∃ i, (m - slope x y) * x i + (c - intercept x y) ≠ 0 := by
    -- suppose the difference vanishes at every input, in particular at the two distinct inputs
    -- x_i, x_j. Subtracting gives (m - slope)(x_i - x_j) = 0, so the slopes agree; then the
    -- difference at x_i forces the intercepts to agree, contradicting (m, c) != fitted pair
    by_contra! he
    obtain ⟨i, j, hij⟩ := hx
    have hmul : (m - slope x y) * (x i - x j) = 0 := by
      rw [mul_sub]
      linarith only [he i, he j]
    have hm := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hij))
    have hc : c = intercept x y := by
      simpa [hm, sub_eq_zero] using he i
    exact h (Prod.ext hm hc)
  obtain ⟨i, hi⟩ := exists_ne
  exact ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩

end Regression

section Generated

/-- Squared output errors, summed in output coordinates: the sum of the squares of the real
differences between the decoded value of `h` at the input and the decoded observation. -/
def loss (x : ι → A) (y : ι → B) (h : A → B) : ℝ :=
  ∑ i, (β.symm (h (x i)) - β.symm (y i))^2

/-- The generated deviation of `h` from the data: the encoded square root of the loss. -/
def deviation (x : ι → A) (y : ι → B) (h : A → B) : B :=
  β (Real.sqrt (loss β x y h))

/-- Comparing generated deviations in the order of `B` is the same as comparing losses: the
square root is strictly increasing on nonnegative reals, and a loss is a sum of squares. -/
theorem deviation_lt_iff (x : ι → A) (y : ι → B) (f g : A → B) :
    lt β (deviation β x y f) (deviation β x y g) ↔ loss β x y f < loss β x y g := by
  have h (u : A → B) : 0 ≤ loss β x y u := sum_nonneg fun _ _ => sq_nonneg _
  simp only [lt, deviation, Equiv.symm_apply_apply, Real.sqrt_lt_sqrt_iff (h f)]

/-- `f` is the unique best fit in the family `S`: `f` belongs to `S` and every other member of
`S` has a strictly larger loss. -/
def IsBest (x : ι → A) (y : ι → B) (S : Set (A → B)) (f : A → B) : Prop :=
  f ∈ S ∧ ∀ g ∈ S, g ≠ f → loss β x y f < loss β x y g

/-- A best fit is unique: if `f` and `g` were different best fits, each would have strictly
smaller loss than the other. -/
theorem IsBest.unique {x : ι → A} {y : ι → B} {S : Set (A → B)} {f g : A → B}
    (hf : IsBest β x y S f) (hg : IsBest β x y S g) : f = g := by
  by_contra h
  exact lt_asymm (hf.2 g hg.1 (Ne.symm h)) (hg.2 f hf.1 h)

/-- Computing the loss of the coordinate function `coord alpha beta h` on the decoded data with
identity scales gives the loss of `h`. -/
theorem loss_coord (x : ι → A) (y : ι → B) (h : A → B) :
    loss classical (α.symm ∘ x) (β.symm ∘ y) (coord α β h) = loss β x y h := by
  simp [loss]

/-- The exact transformation principle, even for nonlinear families. `f` is the unique best fit
in `S` for the data exactly when its coordinate function is the unique best fit in the image
family `coord '' S` for the decoded data with identity scales. Both directions use `loss_coord`
to preserve the loss. Forward, distinct coordinate functions must come from distinct original
functions. Backward, injectivity of `coord` transfers family membership and ensures that
distinct original functions have distinct images. -/
theorem isBest_iff_coord (x : ι → A) (y : ι → B) (S : Set (A → B)) (f : A → B) :
    IsBest β x y S f ↔ IsBest classical (α.symm ∘ x) (β.symm ∘ y)
      (coord α β '' S) (coord α β f) := by
  -- `coord` has the left inverse `lift`, so it is injective
  have hi : Function.Injective (coord α β) :=
    Function.LeftInverse.injective (lift_coord α β)
  -- forward direction: f best in S gives coord f best in the image. A member of the image is
  -- coord g with g in S, and it differs from coord f only if g differs from f
  constructor
  · intro hf
    refine ⟨Set.mem_image_of_mem _ hf.1, ?_⟩
    rintro _ ⟨g, hg, rfl⟩ hn
    rw [loss_coord, loss_coord]
    exact hf.2 g hg (fun h => hn (congrArg (coord α β) h))
  -- backward direction: coord f lies in the image, so coord f = coord g with g in S, hence
  -- f = g is in S by injectivity; any other g in S has a different image, and the losses match
  · intro hf
    obtain ⟨g, hg, e⟩ := hf.1
    refine ⟨hi e ▸ hg, ?_⟩
    intro g hg hn
    rw [← loss_coord α β x y f, ← loss_coord α β x y g]
    exact hf.2 _ (Set.mem_image_of_mem _ hg) (fun h => hn (hi h))

/-- The family of generated straight lines: the functions `uniform alpha beta m c` for real `m`
and `c`, whose coordinate function is `t |-> m * t + c`. -/
def family : Set (A → B) := {h | ∃ m c : ℝ, h = uniform α β m c}

/-- Explicit least-squares estimate in the family of generated lines: the generated line whose
coefficients are the real least squares slope and intercept of the decoded data. -/
def fitted (x : ι → A) (y : ι → B) : A → B :=
  uniform α β (slope (α.symm ∘ x) (β.symm ∘ y)) (intercept (α.symm ∘ x) (β.symm ∘ y))

/-- The loss of the generated line `uniform alpha beta m c` is the real sum of squared residuals
of the line `m * t + c` on the decoded data. -/
theorem loss_uniform (x : ι → A) (y : ι → B) (m c : ℝ) :
    loss β x y (uniform α β m c) = sse (α.symm ∘ x) (β.symm ∘ y) m c := by
  simp [loss, sse, residual, uniform, lift]

/-- With two distinct inputs, `fitted` is the unique best fit in the family of generated lines.
Every generated line is `uniform m c`; its loss is the real `sse` (`loss_uniform`), and
`sse_strict_min` says the real fit beats every other pair (m, c). -/
theorem fitted_isBest {x : ι → A} (hx : ∃ i j, x i ≠ x j) (y : ι → B) :
    IsBest β x y (family α β) (fitted α β x y) := by
  -- the fitted function is itself a generated line, so it belongs to the family
  refine ⟨⟨_, _, rfl⟩, ?_⟩
  -- take any other generated line, with coefficients (m, c)
  rintro _ ⟨m, c, rfl⟩ hn
  obtain ⟨i, j, hij⟩ := hx
  -- the decoded inputs still have two distinct values, because decoding is injective
  have hd : ∃ i j, (α.symm ∘ x) i ≠ (α.symm ∘ x) j :=
    ⟨i, j, fun h => hij (α.symm.injective h)⟩
  -- both losses are real sums of squared residuals; apply the real uniqueness theorem. Its
  -- hypothesis is that (m, c) is not the fitted pair, which holds because the line is not
  -- the fitted function
  rw [fitted, loss_uniform, loss_uniform]
  apply sse_strict_min hd
  intro he
  apply hn
  rw [fitted, (Prod.mk.inj he).1, (Prod.mk.inj he).2]

/-- With two distinct inputs there is exactly one best generated line: `fitted` is one, and any
best fit equals it by `IsBest.unique`. -/
theorem existsUnique_best {x : ι → A} (hx : ∃ i j, x i ≠ x j) (y : ι → B) :
    ∃! h, IsBest β x y (family α β) h := by
  have h := fitted_isBest α β hx y
  exact ⟨_, h, fun _ hg => IsBest.unique β hg h⟩

/-- The fitted generated line passes through the centroid: its value at the first coordinate of
the centroid is the second. In coordinates this is the real statement that the line through
the point of means has intercept (mean y) minus slope times (mean x). -/
theorem fitted_centroid (x : ι → A) (y : ι → B) :
    fitted α β x y (centroid α β x y).1 = (centroid α β x y).2 := by
  -- unfold; the claim is slope * xbar + (ybar - slope * xbar) = ybar
  simp only [fitted, uniform, lift, centroid, intercept, Equiv.symm_apply_apply]
  congr 1
  ring

/-- For a nonempty sample, the decoded residuals of the fitted generated line sum to zero. This
is `sum_residual` for the decoded data. -/
theorem fitted_sum_residual [Nonempty ι] (x : ι → A) (y : ι → B) :
    ∑ i, (β.symm (fitted α β x y (x i)) - β.symm (y i)) = 0 := by
  simpa only [fitted, uniform, lift, Equiv.symm_apply_apply, residual, Function.comp_apply]
    using sum_residual (α.symm ∘ x) (β.symm ∘ y)

/-- The objective with geometric output is a sum of squared log ratios: the decoded difference of
two positive numbers `u`, `v` is `log u - log v = log (u / v)`. -/
theorem loss_geometric (x : ι → A) (y : ι → Pos) (f : A → Pos) :
    loss geometric x y f = ∑ i, Real.log ((f (x i)).val / (y i).val) ^ 2 := by
  unfold loss
  apply sum_congr rfl
  intro i _
  rw [Real.log_div (f (x i)).property.ne' (y i).property.ne']
  rfl

/-- For a nonempty sample with geometric output, the fitted values and the observations have ratios
whose ordinary
product is 1: the logarithms of the ratios sum to zero (`fitted_sum_residual`), and the
exponential turns that sum into a product. -/
theorem fitted_ratio_product [Nonempty ι] (x : ι → A) (y : ι → Pos) :
    ∏ i, ((fitted α geometric x y (x i)).val / (y i).val) = 1 := by
  have h := congrArg Real.exp (fitted_sum_residual α geometric x y)
  rw [Real.exp_sum, Real.exp_zero] at h
  -- each factor exp(log f - log y) is f / y for positive numbers
  exact Eq.trans (prod_congr rfl (fun i _ => by
    rw [geometric_symm, geometric_symm, Real.exp_sub,
        Real.exp_log (fitted α geometric x y (x i)).property, Real.exp_log (y i).property])) h

/-- With identity input and geometric output, the generated line is the exponential curve
`exp (m * t + c)`, by definition of the generators. -/
theorem exponential_model (m c t : ℝ) :
    (uniform classical geometric m c t).val = Real.exp (m * t + c) := rfl

/-- With geometric input and output, the generated line is the power law `exp c * t ^ m`, because
`exp (m * log t + c) = exp c * t ^ m` for `t > 0`. -/
theorem power_model (m c : ℝ) (t : Pos) :
    (uniform geometric geometric m c t).val = Real.exp c * (t.val ^ m) := by
  -- t ^ m = exp (log t * m) for t > 0; combine the two exponentials, then reorder the sum and
  -- the product to match the generated formula
  rw [Real.rpow_def_of_pos t.property, ← Real.exp_add, add_comm, mul_comm (Real.log t.val)]
  rfl

/-- For two distinct real inputs and positive outputs, the best exponential curve in the sense of
squared log ratios is the one given by the fitted line to `log y` against `x`. -/
theorem exponential_fit {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y : ι → Pos) :
    IsBest geometric x y (family classical geometric) (fitted classical geometric x y) :=
  fitted_isBest classical geometric hx y

/-- For two distinct positive inputs and positive outputs, the best power law in the sense of
squared log ratios is the one given by the fitted line to `log y` against `log x`. -/
theorem bigeometric_fit {x : ι → Pos} (hx : ∃ i j, x i ≠ x j) (y : ι → Pos) :
    IsBest geometric x y (family geometric geometric) (fitted geometric geometric x y) :=
  fitted_isBest geometric geometric hx y

end Generated

section Trend

/-!
## A weighted trend for equispaced data

This section builds a trend that recovers the classical least-squares slope on an
equally spaced grid. Allowing a weighted arithmetic average of successive
slopes gives an explicit solution. The weights depend only on position and
sample size. Here n denotes the number of gaps, so there are n + 1 samples.
-/

variable {n : ℕ}

/-- The number of sample pairs spanning gap i: among the points 0, ..., n, the left member of a
pair on opposite sides of the gap can be any of the i + 1 points up to i and the right member any
of the n - i points after it. -/
def gapWeight (i : Fin n) : ℝ := (i.val + 1 : ℝ) * (n - (i.val : ℝ))

/-- Every gap weight is positive: `i + 1 > 0` and `n - i > 0` because `i < n`. -/
theorem gapWeight_pos (i : Fin n) : 0 < gapWeight i := by
  unfold gapWeight
  exact mul_pos (by positivity) (sub_pos.mpr (by exact_mod_cast i.isLt))

/-- With at least one gap the total weight is positive (a sum of positive terms over a nonempty
index set). It is the denominator of the weighted average below. -/
theorem gapWeight_sum_pos (hn : 0 < n) : 0 < ∑ i : Fin n, gapWeight i :=
  sum_pos (fun i _ => gapWeight_pos i) ⟨⟨0, hn⟩, mem_univ _⟩

/-- Discrete summation by parts. The weighted sum of adjacent differences of `z` equals the sum
of `(2 j - n) * z j` over the points. An interior value `z j` has sign plus in gap `j - 1`
(weight `j (n + 1 - j)`) and sign minus in gap `j` (weight `(j + 1)(n - j)`), and
`j (n + 1 - j) - (j + 1)(n - j) = 2 j - n`. For `n > 0`, each end point lies in only one gap;
the weight formula gives zero for the missing gap, so the same formula holds there and the end
coefficients are `-n` (at `j = 0`) and `n` (at `j = n`). No separate boundary terms remain. For
`n = 0` there are no gaps and the sole point has coefficient zero. See [WikiSumByParts2026]. -/
theorem gapWeight_sum (z : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, gapWeight i * (z i.succ - z i.castSucc) =
      ∑ j : Fin (n + 1), (2 * (j.val : ℝ) - n) * z j := by
  -- left j: the contribution of z j as the upper end of its gap (gap j - 1). It is zero at j = 0.
  let left : Fin (n + 1) → ℝ :=
    fun j => (j.val : ℝ) * ((n : ℝ) + 1 - j.val) * z j
  -- right j: the contribution of z j as the lower end of its gap (gap j). It is zero at j = n.
  let right : Fin (n + 1) → ℝ :=
    fun j => ((j.val : ℝ) + 1) * ((n : ℝ) - j.val) * z j
  calc
    -- split the weighted sum into the part with z (i + 1) and the part with z i; shifting the
    -- index shows the first equals the sum of `left` (its j = 0 term is zero) and the second the
    -- sum of `right` (its j = n term is zero)
    _ = (∑ j, left j) - (∑ j, right j) := by
      rw [Fin.sum_univ_succ left, Fin.sum_univ_castSucc right]
      simp only [left, right, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Fin.val_last,
        sub_self, mul_zero, add_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one,
        Fin.coe_castSucc]
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      unfold gapWeight
      ring
    _ = _ := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      dsimp only [left, right]
      ring

/-- The equally spaced inputs `a, a + d, ..., a + n d`. -/
def grid (n : ℕ) (a d : ℝ) (i : Fin (n + 1)) : ℝ := a + d * i.val

/-- With at least one gap and a nonzero step, the first and last grid points differ. -/
theorem grid_distinct (hn : 0 < n) (a : ℝ) {d : ℝ} (hd : d ≠ 0) :
    ∃ i j, grid n a d i ≠ grid n a d j := by
  refine ⟨0, Fin.last n, ?_⟩
  simp [grid, hd, hn.ne']

/-- On the grid, the difference of consecutive residuals of the line (m, c) is `m d` minus the
difference of consecutive outputs; the intercept cancels and the inputs differ by `d`. -/
theorem grid_residual_diff (a d : ℝ) (y : Fin (n + 1) → ℝ) (m c : ℝ) (i : Fin n) :
    residual (grid n a d) y m c i.succ - residual (grid n a d) y m c i.castSucc =
      m * d - (y i.succ - y i.castSucc) := by
  simp only [residual, grid, Fin.val_succ, Nat.cast_add, Nat.cast_one, Fin.coe_castSucc]
  ring

/-- The weighted arithmetic average of adjacent slopes equals the slope of
the unique least-squares line. The grid may increase or decrease. Hypotheses: at least one
gap (`0 < n`) and a nonzero step `d`. The weights are the numbers `gapWeight i` of sample pairs
spanning each gap, and the adjacent slopes are `(y (i + 1) - y i) / d`.
The proof: the fitted residuals `r` satisfy both normal equations. Summing the residual
differences with the gap weights, `gapWeight_sum` turns the sum into `sum (2 j - n) r j`. Since
`x_j = a + d j`, we have `d (2 j - n) = 2 x_j - (2 a + d n)`, so `d` times the sum is a
combination of `sum x_j r_j` and `sum r_j`, and both vanish by the normal equations. On the
other hand each residual difference is `m d` minus the output difference
(`grid_residual_diff`), so the vanishing says that `m d` times the total weight equals the
weighted sum of output differences. Dividing by the nonzero step `d` and the positive total
weight gives the weighted mean of the adjacent slopes. -/
theorem slope_eq_weighted_trend (hn : 0 < n) (a : ℝ) {d : ℝ} (hd : d ≠ 0)
    (y : Fin (n + 1) → ℝ) :
    slope (grid n a d) y =
      (∑ i : Fin n, gapWeight i * ((y i.succ - y i.castSucc) / d)) /
      (∑ i : Fin n, gapWeight i) := by
  let x := grid n a d
  let m := slope x y
  let c := intercept x y
  let r := residual x y m c
  obtain ⟨h₀, h₁⟩ := normal_equations (grid_distinct hn a hd) y
  -- step 1: the gap-weighted sum of residual differences is zero. By summation by parts it is
  -- sum (2 j - n) r_j; multiplying by d (nonzero) gives d (2 j - n) = 2 x_j - (2 a + d n)
  have hr : (∑ i : Fin n, gapWeight i * (r i.succ - r i.castSucc)) = 0 := by
    rw [gapWeight_sum]
    apply mul_left_cancel₀ hd
    rw [mul_zero, mul_sum]
    calc
      _ = ∑ j, (2 * (x j * r j) - (2 * a + d * n) * r j) := by
        apply sum_congr rfl
        intro j _
        dsimp only [x, grid]
        ring
      -- split: 2 times the sum of x_j r_j (zero by the second normal equation) minus a constant
      -- times the sum of r_j (zero by the first)
      _ = 0 := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
        change 2 * (∑ j, grid n a d j * r j) - (2 * a + d * n) * (∑ j, r j) = 0
        rw [show (∑ j, grid n a d j * r j) = 0 from h₁,
            show (∑ j, r j) = 0 from h₀]
        ring
  -- step 2: clear the (positive) total weight, so the goal is slope * (sum of weights) =
  -- weighted sum of adjacent slopes; move everything to one side as a sum of differences
  apply (eq_div_iff (gapWeight_sum_pos hn).ne').mpr
  rw [mul_sum, ← sub_eq_zero, ← sum_sub_distrib]
  -- multiply by d and compare with the zero sum `hr`, term by term
  apply mul_left_cancel₀ hd
  rw [mul_zero, mul_sum, ← hr]
  apply sum_congr rfl
  intro i _
  dsimp only [r, x, m, c]
  -- write w for the gap weight and delta for the output difference; each residual difference is
  -- m d - delta, and `field_simp` clears the division by d, leaving the identity
  -- d (m w - w (delta / d)) = w (m d - delta)
  rw [grid_residual_diff]
  field_simp

end Trend

/-- The first two slopes cannot be interchanged freely. Thus no symmetric
function of the three consecutive slopes recovers every four-point fit.
The samples (0,1,1,1) and (0,0,1,1) give slopes 3/10 and 4/10. The statement is for the unit
grid 0, 1, 2, 3 and for any rule `M` of the three adjacent differences. It is stronger than its
name: `M` is only asked to be symmetric in its first two arguments. -/
theorem no_symmetric_trend :
    ¬ ∃ M : ℝ → ℝ → ℝ → ℝ, (∀ a b c, M a b c = M b a c) ∧
        ∀ y : Fin 4 → ℝ, M (y 1 - y 0) (y 2 - y 1) (y 3 - y 2) =
          slope (grid 3 0 1) y := by
  rintro ⟨M, hsym, h⟩
  -- sample 1: y = (0, 1, 1, 1), with adjacent differences (1, 0, 0)
  have h₁ := h (fun i => if i.val = 0 then 0 else 1)
  -- sample 2: y = (0, 0, 1, 1), with adjacent differences (0, 1, 0)
  have h₂ := h (fun i => if i.val < 2 then 0 else 1)
  -- for three gaps the weights are 3, 4, 3; the fitted slope is the weighted average of the
  -- differences (the grid is unit, so d = 1)
  rw [slope_eq_weighted_trend (by decide) _ one_ne_zero] at h₁ h₂
  -- evaluate the weighted averages: sample 1 gives M 1 0 0 = 3 / 10 and sample 2 gives
  -- M 0 1 0 = 4 / 10
  norm_num [Fin.sum_univ_three, gapWeight, Fin.val_succ, Fin.coe_castSucc] at h₁ h₂
  norm_num (config := { decide := true }) at h₁ h₂
  -- symmetry in the first two arguments gives M 1 0 0 = M 0 1 0, so 3 / 10 = 4 / 10 follows,
  -- which `linarith` sees is false
  rw [hsym] at h₁
  linarith

end GK.Fit
