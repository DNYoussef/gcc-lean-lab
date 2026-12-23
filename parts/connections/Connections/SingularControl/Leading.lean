import Connections.SingularControl.Frame
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean leading law

`leadingLaw_euclidean`: for every `k >= 1` and every command `x`, `d^(k+2)`
times the infimum of the Euclidean speeds that realize `x` tends to
`sqrt 3888 * |stress x|` as `d -> 0+`. This theorem supplies the hypothesis `LeadingLaw` of
`Connections.SingularControl.Frame` for the Euclidean norm, so the three scaled cost limits
(`row_sum_euclidean`, `row_first_euclidean`, `row_second_euclidean`) need no separate leading-law
assumption.

An explicit velocity repairs only the five rows incident to joint 0. Scaling by
the contact cubic clears the variable denominator in Cramer's formulas. A moving
vector perpendicular to all rigid motions gives the lower bound.

The project's private notes state a matrix limit. Here is its relation to the
scalar law on paper. Write `m = k + 2`, `G = R R^T` and `stress x = sigma^T x`.
For `d > 0` the map R is onto. By the least-norm formula below, the square of
the scaled speed is the quadratic form of `d^(2m) G^-1`. Its limit for every
`x` is `3888 (stress x)^2`. Values on the basis vectors give the diagonal.
The value on `e_i + e_j` minus the two diagonal values gives twice entry `i,j`.
Thus the matrix converges to `3888 sigma sigma^T`. Conversely, the matrix limit
gives the speed limit by taking square roots. Lean proves the scalar form
without assuming the infimum is attained.

`k = 0` is left out because the proof takes continuity of the offset from a lemma
stated for `k >= 1`; the law is neither claimed nor refuted there.

## What is proved, in plain words

The frame is a spatial bar framework with 12 joints and 30 bars (24 face bars and six braces).
A velocity assigns 3 numbers to each joint, so it has 36 coordinates. The rate map `R(d)` sends a
velocity to 30 numbers, one per bar; each is half the instantaneous rate of change of that bar's
squared length. For `d > 0` on the path used here the framework is infinitesimally rigid and
isostatic: `R(d)` is onto, and its kernel is the six-dimensional space spanned by the three
translations and three rotations. So every command `x` (a wanted vector of 30 bar rates) is realized
by many velocities. `minNorm` is the infimum of the Euclidean norms of velocities that realize `x`;
it is a number, not a velocity, and measures the least required speed. At
`d = 0` the frame is singular: `stress` annihilates `R(0)` (`stress_frame`), so `R(0)` is not onto.
The theorem says that `d^(k+2) * minNorm` tends to `sqrt 3888 * |stress x|`. When `stress x` is
not zero this means `minNorm` is asymptotic to `sqrt 3888 * |stress x| * d^(-(k+2))`. When
`stress x = 0`, the leading law alone gives only smaller order than `d^(-(k+2))`.
For brace commands, `row_first_euclidean` and `row_second_euclidean` determine
the speed order after the respective cancellations if the corresponding scaled
squared-cost limit is positive.

## Idea of the argument

Two bounds with the same limit, then the squeeze theorem.

* Upper bound (an explicit cheap competitor). Take a velocity `z` realizing the command at one fixed
  rigid placement. At the placement for parameter `d`, only the five bars through joint 0 change
  (`residual`). The velocity `correction` repairs those five rates after they are scaled by the
  contact cubic. Its 2 x 2 linear system has determinant `cubic / 10` (`correction_spec`); multiplying
  the desired rates by `cubic` cancels the placement-dependent denominator in Cramer's rule, leaving
  polynomials with rational coefficients. On the path `cubic = d^(k+2)` for `d >= 0`. The result
  `lift k z d` realizes `d^(k+2)` times the command for `d > 0`,
  is continuous at `d = 0`, and its value at `d = 0` is `stress x` times a fixed vector `dual 0 0`
  of length `sqrt 3888`.
* Lower bound (a moving test vector). For each `d > 0`, `dual` is perpendicular to every
  infinitesimal rigid motion. For `d > 0`, two velocities with the same rate differ by a rigid
  motion, since their difference has zero rate and the placement is infinitesimally rigid; so they
  have the same inner product with `dual`. If `dual` is not zero, Cauchy-Schwarz bounds the length of
  every such velocity below by the absolute value of that inner product divided by the length of
  `dual`. Use `lift` in this quotient. Both bounds concern the command `d^(k+2) * x`, whose least
  required speed is `d^(k+2) * minNorm` for the original command. The limiting lift is
  `stress x * dual 0 0`, so the quotient tends to `|stress x| * |dual 0 0|`, the upper bound's limit.

The proof never computes a singular value, a pseudoinverse or an expansion of the inverse of `R R^T`.

## Is it known, and how does the route compare

The exact statement (rate `d^-(k+2)` and constant `sqrt 3888 * |stress x|` for this frame, when
`stress x` is not zero): we did not find this stated in the sources consulted. Its ingredients are
standard.

* For a surjective rate map `R` the shortest velocity realizing `x` is `R^T (R R^T)^-1 x`. The usual
  proof is orthogonality. Write the displayed solution as `R^T a`. Every other solution is
  `R^T a + h` with `R h = 0`, and the inner product of `R^T a` with `h` equals that of `a` with
  `R h`, which is zero. By Pythagoras the squared norm grows by `|h|^2` [Boyd2007, slides 8-4 to 8-6].
* An equilibrium stress assigns a weight to each bar and annihilates the rate map, so it is a left
  null vector [ConnellyGortler2015, Prop. 2.2]. A first-order flex is blocked if some equilibrium
  stress (which may depend on the flex) has positive pairing with the squared relative velocities of
  the bar endpoints. Second-order rigidity requires every nontrivial first-order flex to be blocked
  [ConnellyGortler2015, Thm. 2.5].
* When a matrix is perturbed to one of higher rank, the pseudoinverse can have unbounded norm even
  though the perturbation is small [Xu2018, example (1.9)]. The Wedin-type estimates quoted there
  bound the difference of two pseudoinverses using their norms [Xu2018, (1.2), (1.3)]; these
  estimates alone do not determine the leading coefficient for this rank-changing path.

Route. The closest published treatment of pseudoinverses near a rank drop that we read is
[AvrachenkovLasserre2013, preprint, Theorem 7]. For a real analytic family `A(z)` with real
entries and real parameter, the Moore-Penrose inverse has a Laurent expansion near zero
on a punctured interval. The proof writes it as the group inverse of `A(z)^T A(z)` times `A(z)^T` and
applies their Laurent-series theorem for group inverses (Theorem 6); a reduction process then computes
the coefficients. Theorem 7 is an existence statement for the whole expansion.
For a simple pole, [FranchiParuolo2016, Section 2.1] also explains how to
recover the coefficient in the original coordinates. In the real case take an
analytic square matrix A(z) invertible near zero except at zero, with A(0)
nonzero and singular. Let U and V have orthonormal columns spanning its left
and right nullspaces, respectively. If `B = U^T A'(0) V` is invertible, the
coefficient of `z^(-1)` in the inverse of A(z) is `V B^(-1) U^T`.
Both published arguments work with Laurent coefficients. This proof instead obtains the scalar limit
from the norm of an explicit competing velocity and a Cauchy-Schwarz lower bound with an explicit test
vector. The perpendicularity step uses the same kernel orthogonality as [Boyd2007].

## References

* [AvrachenkovLasserre2013] K. E. Avrachenkov and J. B. Lasserre, "Analytic perturbation of generalized
  inverses", Linear Algebra and its Applications 438, 1793-1813, 2013,
  doi:10.1016/j.laa.2011.10.037. Numbering follows the June 5, 2011
  preprint, Section 6, Theorems 6 and 7, pp. 16-17, equations (30)-(31).
  https://www.academia.edu/16847087/Analytic_perturbation_of_generalized_inverses
* [Boyd2007] S. Boyd, EE263, lecture 8, Stanford University, Autumn 2007-08.
  Slides 8-4 to 8-6. https://see.stanford.edu/materials/lsoeldsee263/08-min-norm.pdf
* [ConnellyGortler2015] R. Connelly and S. J. Gortler, "Prestress stability of triangulated convex
  polytopes and universal second-order rigidity", arXiv:1510.04185v3, 2017.
  Section 2.1, Proposition 2.2 and Theorem 2.5, pp. 5-6. https://arxiv.org/pdf/1510.04185v3
* [FranchiParuolo2016] M. Franchi and P. Paruolo, "Inverting a matrix function around a singularity
  via local rank factorization", SIAM J. Matrix Anal. Appl. 37(2), 774-797, 2016,
  doi:10.1137/140999839. Section 2.1, pp. 777-778, (2.3)-(2.7) and the display for B0.
  https://iris.uniroma1.it/bitstream/11573/868120/3/Franchi_Inverting-a-matrix_2016.pdf#page=4
* [Xu2018] X. Xu, "On the perturbation of the Moore-Penrose inverse of a matrix",
  arXiv:1809.00203v1, pp. 2-3. https://arxiv.org/pdf/1809.00203v1
-/

noncomputable section
namespace Connections.SingularControl.Frame

open Filter Topology CrossMath CrossMath.Rigidity CrossMath.Struts Observations.Joint

/-- Joint velocities as a Euclidean space: 12 joints times 3 coordinates, with the usual
norm `sqrt (sum of squares of the 36 entries)`. This is the norm in which `minNorm` is measured. -/
abbrev Velocity := EuclideanSpace Real (Prod (Fin 12) (Fin 3))

/-- The Euclidean norm is part of `Velocity`. This map converts a velocity `v` indexed by pairs into
the joint-by-coordinate table `z i j = v (i, j)` of `Sites 12 3`. -/
def euclideanEquiv : LinearEquiv (RingHom.id Real) Velocity (Sites 12 3) where
  toFun v i j := v (i,j)
  invFun z := WithLp.toLp 2 (fun ij => z ij.1 ij.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Euclidean

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

/-- Coefficient of `r` in the combination `j` of `mode_spec`. With `B`, `C`, `D` it forms the 2 x 2
matrix `[[A, B], [C, D]]` acting on `(r, t)`; its determinant is `cubic / 10` (see `correction_spec`). -/
private def A (u d : Real) := u - 9*d/2 - 9
/-- Coefficient of `t` in the combination `j` of `mode_spec` (an entry of the 2 x 2 matrix above). -/
private def B (u : Real) := 2*u
/-- Coefficient of `r` in the combination `l` of `mode_spec`, after removing the `p, q, s` part. -/
private def C (u d : Real) := 11*d^2/4 - 11*d*u/4 + 63*d/10 - 21*u/10 + 18/5
/-- Coefficient of `t` in the combination `l` of `mode_spec`, after removing the `p, q, s` part. -/
private def D (u d : Real) := d^2 - d*u - 4*u/5

/-- Five free parameters after the fixed rows, translated to center the limit.
This five-parameter family of velocities has zero rate on the 25 bars away from joint 0; on the five
bars through joint 0 (bars 0, 4, 16, 20, 24) it lifts the vector `rows p q s j l` of `mode_spec`.
* When `r = t = 0` the parameters `p, q, s` are the joint-0 velocity. At the singular placement they
  give bars 0, 4, 16, 24 the contributions `-2p+q+s`, `2p+q+s`, `-p+2q-s`, `4q`. The shifted
  placement adds the common term `u*p+2*d*q+d*s`.
* The `r, t` terms move other joints and adjust joint 0, so that their additional contribution to
  those four bars is the same number. Subtracting the row of bar 24 from the rows of bars 0, 4, 16
  gives three difference equations in `p, q, s`; subtracting the first from the second gives `4p`,
  and the determinant of all three is `-20` (coefficient rows `(-2,-3,1)`, `(2,-3,1)`, `(-1,-2,-1)`),
  which is where the denominators 20 and 4 come from.
* The offset `l` is added on all five affected bars, and `j` is an additional offset on bar 20. Once
  the differences determine `p, q, s`, the two remaining equations relate `j` and `l` to `r, t`.
* At a regular placement on the path with `d > 0`, any two velocities with the same rates differ by a
  rigid motion. At `u = d = p = q = s = r = 0`, applying `euclideanEquiv.symm` to `mode` gives
  `(-t/18) * dual 0 0`. This direction has zero rate at the singular placement and is perpendicular to
  every rigid motion by `orthogonal`, so the limit in `correction_zero` carries no rigid motion. -/
private def mode (u d p q s r t : Real) : Sites 12 3 :=
  ![![p - (3*d+2)*r/4, q - (8*u-9*d-18)*r/20 - u*t/5,
      s - (24*u-37*d-74)*r/20 - (3*u-5*d-5)*t/5],
    ![0,0,-t], ![0,0,r+t], ![0,0,-t], ![0,r+t,r],
    ![r/2,-3*r/2-t,r/2], ![0,t,0], ![r/2,r/2-t,r/2],
    ![2*r+t,-r,r], ![r+t,0,r], ![r-t,r,0], ![-t,0,0]]

/-- A vector of 30 bar rates that is zero except at bars 0, 4, 16, 20, 24, the five bars through
joint 0 (bars `(0,4), (0,6), (0,8), (0,10), (0,2)`). Its five entries are linear in `p q s j l`.
If two placements differ only at joint 0, applying the difference of their rate maps to the same
velocity gives a vector supported on these five rows; `P, Q, S, J, L` recover the five parameters. -/
private def rows (p q s j l : Real) : Fin 30 -> Real :=
  ![-2*p+q+s+l,0,0,0,2*p+q+s+l,0,0,0,0,0,0,0,0,0,0,0,
    -p+2*q-s+l,0,0,0,p+2*q-s+l+j,0,0,0,4*q+l,0,0,0,0,0]

/-- Displace joint 0 by `(u, 2d, d)` from `(0, 2, 1)` in the singular frame.
The rate of `mode u d p q s r t` at this placement is
`rows p q s (A r + B t) (u p + 2 d q + d s + C r + D t)`. Row differences recover `p, q, s`. After
subtracting `u p + 2 d q + d s` from `l`, the remaining two equations determine `r, t` uniquely when
the determinant is nonzero. The proof checks the 30 rows one at a time; the proof
substitutes the bar and velocity coordinates one row at a time with `simp`, then uses `ring` for the
remaining polynomial identities. -/
private theorem mode_spec (u d p q s r t : Real) :
    rigidity (shift u (2*d) d) bars (mode u d p q s r t) =
      rows p q s (A u d*r + B u*t) (u*p + 2*d*q + d*s + C u d*r + D u d*t) := by
  funext i
  simp only [rig_apply]
  fin_cases i <;> simp [rate, Fin.sum_univ_three, shift, bars, mode, rows, A, B, C, D] <;> ring

/-- The test vector of the lower bound: 36 numbers depending on `u` and `d`, written joint by joint.
It is perpendicular to every rigid motion of the placement (`orthogonal`). At `u = d = 0`,
`correction_zero` says that the correction is the stress pairing of the residual times this vector. -/
private def dual (u d : Real) : Velocity :=
  euclideanEquiv.symm ![![0,0,-18], ![0,0,18], ![-9*u,-18*d,-18], ![9*u,18*d,18],
    ![0,-18,0], ![0,18,0], ![0,-18,0], ![0,18,0],
    ![-18,0,0], ![-18,0,0], ![18,0,0], ![18,0,0]]

/-- `dual u d` is perpendicular to every infinitesimal rigid motion (three translations, three
rotations) of the
placement with joint 0 displaced by `(u, 2d, d)` from its original position
`(0, 2, 1)`. The inner product is a linear form in the six motion
parameters `q`, and every coefficient is zero. -/
private theorem orthogonal (u d : Real) (q : Fin 6 -> Real) :
    inner Real (dual u d) (euclideanEquiv.symm (spaceMotion (shift u (2*d) d) q)) = 0 := by
  -- Expand the inner product as a sum over joints and coordinates. After substitution of the
  -- rigid-motion formula, `ring` verifies that the coefficient of each motion parameter is zero.
  simp [dual, euclideanEquiv, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
    spaceMotion, shift, RCLike.inner_apply]
  ring

/-- At `u = d = 0` the test vector has squared length 3888: each of the 12 joints carries exactly one
entry equal to plus or minus 18, and `12 * 18^2 = 3888`. -/
private theorem dual_sq : norm (dual 0 0) ^ 2 = 3888 := by
  norm_num [dual, euclideanEquiv, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_succ]

/-- Inverse of `rows` for the parameter `p`: `rows` has `x 4 - x 0 = 4 p`. -/
private def P (x : Fin 30 -> Real) := (x 4 - x 0)/4
/-- Inverse of `rows` for `q`. Subtract row 24 from rows 0, 4, 16 and call the differences `a, b, c`.
Then `b - a = 4p`, `a + b = -6q + 2s` and `c + p = -2q - s`, so `(a+b) + 2(c+p) = -10 q`.
Substituting `p = (b-a)/4` gives the formula below. -/
private def Q (x : Fin 30 -> Real) := (-x 0 - 3*x 4 - 4*x 16 + 8*x 24)/20
/-- Inverse of `rows` for `s`: with the differences `a, b` of `Q`, `a + b = -6q + 2s`, so
`s = (a+b)/2 + 3q`; substituting the formula for `q` gives the expression below. -/
private def S (x : Fin 30 -> Real) := (7*x 0 + x 4 - 12*x 16 + 4*x 24)/20
/-- Inverse of `rows` for `j`: `x 20 - x 16 = 2 p + j`, hence `j = x 20 - x 16 - 2 p`. -/
private def J (x : Fin 30 -> Real) := x 20 - x 16 - 2*P x
/-- Inverse of `rows` for `l`: `x 24 = 4 q + l`, hence `l = x 24 - 4 q`. -/
private def L (x : Fin 30 -> Real) := x 24 - 4*Q x

/-- What must be repaired when a velocity `z`, a lift for the fixed regular placement
`placement 1 1 1`, is used at the shifted placement `shift u (2d) d`: the difference of the two rate
maps applied to `z`. Only joint 0 differs between the two placements, so only five bars can differ. -/
private def residual (z : Sites 12 3) (u d : Real) :=
  rigidity (placement 1 1 1) bars z - rigidity (shift u (2*d) d) bars z

/-- The residual has the `rows` shape: `rows (P x) (Q x) (S x) (J x) (L x) = x`. -/
private theorem recover (z : Sites 12 3) (u d : Real) :
    let x := residual z u d
    rows (P x) (Q x) (S x) (J x) (L x) = x := by
  intro x
  -- On the five affected rows, substituting `P, Q, S, J, L` recovers the original entries. On every
  -- other row the left side is zero and the residual is a rate minus itself.
  funext i
  fin_cases i <;> simp [rows, P, Q, S, J, L] <;>
    first | ring1 | (simp only [x, residual, Pi.sub_apply]; exact (sub_self _).symm)

/-- For a command of the `rows` shape the stress pairing is `2 J + 5 L`. The weighted face rows
(bars 0, 4, 16, 20, weight 2) contribute `12 q + 8 l + 2 j`, since their `p` and `s` terms cancel.
The brace, bar 24, has weight -3 and contributes `-12 q - 3 l`. The sum is `2 j + 5 l`. -/
private theorem pairing (x : Fin 30 -> Real) (h : rows (P x) (Q x) (S x) (J x) (L x) = x) :
    stress x = 2*J x + 5*L x := by
  conv => lhs; rw [<- h]
  simp [stress, rows]
  ring

/-- Displace joint 0 by `(u, 2d, d)` from `(0, 2, 1)` in the singular frame.
This velocity has rate `m = cubic u (2d) d` times `rows p q s j l`.
It uses ten times the usual Cramer numerators for the last two parameters, since the
determinant of the 2 x 2 system is `m / 10`. The resulting polynomial formula also works at `m = 0`. -/
private def correction (u d p q s j l : Real) :=
  let h := l - u*p - 2*d*q - d*s
  let m := cubic u (2*d) d
  mode u d (m*p) (m*q) (m*s) (10*(D u d*j - B u*h)) (10*(A u d*h - C u d*j))

/-- The correction realizes `cubic * (rows p q s j l)`. The determinant identity
`10 * (A D - B C) = cubic` is what lets the numerators carry the factor `cubic` in place of a
division. -/
private theorem correction_spec (u d p q s j l : Real) :
    rigidity (shift u (2*d) d) bars (correction u d p q s j l) =
      HSMul.hSMul (cubic u (2*d) d) (rows p q s j l) := by
  -- `h` is the right side of the second equation after subtracting the `p, q, s` contribution;
  -- `r` and `t` are ten times the usual Cramer numerators.
  let m := cubic u (2*d) d
  let h := l - u*p - 2*d*q - d*s
  let r := 10*(D u d*j - B u*h)
  let t := 10*(A u d*h - C u d*j)
  have det : 10*(A u d*D u d - B u*C u d) = m := by
    unfold m A B C D cubic
    ring
  -- First equation: `A r + B t = m j`. The `h` terms cancel and what remains is `j` times the
  -- determinant identity.
  have hj : A u d*r + B u*t = m*j := by
    unfold r t
    linear_combination j*det
  -- Second equation. The determinant identity gives `C r + D t = m h`. Adding
  -- `u (m p) + 2 d (m q) + d (m s)` gives `m l` by the definition of `h`.
  have hl : u*(m*p) + 2*d*(m*q) + d*(m*s) + C u d*r + D u d*t = m*l := by
    unfold r t
    unfold h
    linear_combination (l - u*p - 2*d*q - d*s)*det
  change rigidity _ _ (mode u d (m*p) (m*q) (m*s) r t) = HSMul.hSMul m _
  -- `mode_spec` gives `rows` with the combinations `j`, `l`; `hj` and `hl` replace them by `m j` and `m l`.
  -- The two sides are then `rows (m p) (m q) (m s) (m j) (m l)` and `m` times `rows p q s j l`.
  rw [mode_spec, hj, hl]
  funext i
  fin_cases i <;> simp [rows] <;> ring

/-- At `u = d = 0` the correction of a residual `x` is `stress x` times `dual 0 0`. -/
private theorem correction_zero (x : Fin 30 -> Real)
    (h : rows (P x) (Q x) (S x) (J x) (L x) = x) :
    euclideanEquiv.symm (correction 0 0 (P x) (Q x) (S x) (J x) (L x)) =
      HSMul.hSMul (stress x) (dual 0 0) := by
  -- At `u = d = 0` the scaled `p, q, s` parameters and `r` vanish. The remaining parameter is
  -- `t = -18 (2 J + 5 L) = -18 stress x`. Since the `t` mode there is `(-t/18) * dual 0 0`, the
  -- correction equals `stress x * dual 0 0`.
  rw [pairing x h, dual, <- map_smul]
  apply congrArg euclideanEquiv.symm
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [correction, cubic, A, B, C, D, mode] <;> ring

/-- If each of the seven input functions is continuous at zero, the resulting velocity is continuous
there, since each velocity entry is polynomial in those inputs. -/
private theorem mode_cont {u d p q s r t : Real -> Real}
    (hu : ContinuousAt u 0) (hd : ContinuousAt d 0)
    (hp : ContinuousAt p 0) (hq : ContinuousAt q 0) (hs : ContinuousAt s 0)
    (hr : ContinuousAt r 0) (ht : ContinuousAt t 0) :
    ContinuousAt (fun x => mode (u x) (d x) (p x) (q x) (s x) (r x) (t x)) 0 := by
  unfold mode
  repeat' first | apply ContinuousAt.matrixVecCons | fun_prop

/-- The correction depends continuously on `d` at 0, if the offset `u` and the residual do. -/
private theorem correction_cont {u : Real -> Real} {x : Real -> Fin 30 -> Real}
    (hu : ContinuousAt u 0) (hx : ContinuousAt x 0) :
    ContinuousAt (fun d => correction (u d) d (P (x d)) (Q (x d)) (S (x d))
      (J (x d)) (L (x d))) 0 := by
  unfold correction
  simp only [A, B, C, D, cubic, J, L, P, Q, S]
  apply mode_cont
  all_goals
    repeat' first
      | exact hu
      | exact continuousAt_id
      | exact continuousAt_const
      | exact continuousAt_pi.mp hx _
      | apply ContinuousAt.add
      | apply ContinuousAt.sub
      | apply ContinuousAt.mul
      | apply ContinuousAt.neg

/-- If `u` is continuous at zero, then `dual (u d) d` is continuous there. Each coordinate is
polynomial in `u d` and `d`, and the coordinate identification is continuous. -/
private theorem dual_cont {u : Real -> Real} (hu : ContinuousAt u 0) :
    ContinuousAt (fun d => dual (u d) d) 0 := by
  unfold dual
  refine euclideanEquiv.symm.toLinearMap.continuous_of_finiteDimensional.continuousAt.comp (f := fun d : Real => _) ?_
  repeat' first | apply ContinuousAt.matrixVecCons | fun_prop

/-- The first coordinate of joint 0, `offset k d = direction k 1 d * d`; the placement
`placement k 1 d` is `shift (offset k d) (2*d) d`. For `d >= 0`, `prescribe` gives
`cubic (offset k d) (2*d) d = d^(k+2)`. -/
private def offset (k : Nat) (d : Real) := direction k 1 d * d

/-- The explicit cheap competitor. For `d > 0` it realizes `d^(k+2) * x`, where `x` is the rate of
`z` at the fixed placement: the lift `d^(k+2) z` is right for the fixed placement, and the correction
adds `d^(k+2)` times the five-row residual to its rate at the shifted placement. -/
private def lift (k : Nat) (z : Velocity) (d : Real) : Velocity :=
  let u := offset k d
  let x := residual (euclideanEquiv z) u d
  HSMul.hSMul (d^(k+2)) z +
    euclideanEquiv.symm (correction u d (P x) (Q x) (S x) (J x) (L x))

/-- For `d > 0`, `lift k z d` has rate `d^(k+2)` times the command `rateMap 1 1 z`. -/
private theorem lift_spec (k : Nat) (z : Velocity) {d : Real} (hd : 0 < d) :
    rateMap euclideanEquiv k d (lift k z d) = HSMul.hSMul (d^(k+2)) (rateMap euclideanEquiv 1 1 z) := by
  let u := offset k d
  let x := residual (euclideanEquiv z) u d
  -- For `d > 0` the contact cubic along the path equals `d^(k+2)`, by `prescribe`; this is the scale
  -- factor of the lift.
  have hm : cubic u (2*d) d = d^(k+2) := by
    simpa [u, offset] using prescribe k zero_le_one hd.le
  -- Rate of the lift = rate of `d^(k+2) z` plus rate of the correction, by linearity.
  unfold lift
  dsimp only
  rw [map_add, map_smul]
  change HSMul.hSMul (d^(k+2)) (rigidity (shift u (2*d) d) bars (euclideanEquiv z)) +
    rigidity (shift u (2*d) d) bars
      (euclideanEquiv (euclideanEquiv.symm (correction u d (P x) (Q x) (S x) (J x) (L x)))) =
      HSMul.hSMul (d^(k+2)) (rigidity (placement 1 1 1) bars (euclideanEquiv z))
  -- The correction contributes `cubic = d^(k+2)` times the residual, and the residual is the difference
  -- of the two rate maps on `z`, so the two terms combine to `d^(k+2)` times the fixed-placement rate.
  rw [euclideanEquiv.apply_symm_apply, correction_spec, hm, recover (euclideanEquiv z) u d, <- smul_add]
  unfold residual
  congr 1
  abel

/-- At `d = 0` the competitor equals `stress x` times `dual 0 0`, where `x` is the rate of `z` at the
fixed placement. Together with `lift_cont` this identifies its limit. -/
private theorem lift_zero (k : Nat) (z : Velocity) :
    lift k z 0 = HSMul.hSMul (stress (rateMap euclideanEquiv 1 1 z)) (dual 0 0) := by
  -- At `d = 0`: `d^(k+2) = 0`, the offset is 0 and the shifted placement is the singular frame.
  simp only [lift, offset, mul_zero, zero_pow (by omega : k+2 = 0 -> False),
    zero_smul, zero_add]
  rw [correction_zero _ (recover (euclideanEquiv z) 0 0)]
  -- The stress kills the singular frame's rate map (`stress_frame`), so the stress of the residual is the
  -- stress of the command itself.
  simp only [residual, mul_zero, origin, map_sub, stress_frame, sub_zero]
  rfl

/-- The competitor is continuous at `d = 0`, given continuity of the offset. -/
private theorem lift_cont (k : Nat) (z : Velocity) (hu : ContinuousAt (offset k) 0) :
    ContinuousAt (lift k z) 0 := by
  -- The residual is continuous in `d`: the rate map is polynomial in the placement and the placement is
  -- continuous in `d`.
  have hx : ContinuousAt (fun d => residual (euclideanEquiv z) (offset k d) d) 0 := by
    apply continuousAt_const.sub
    apply continuousAt_pi.mpr
    intro i
    have hc : Continuous (fun p : Sites 12 3 => rigidity p bars (euclideanEquiv z) i) := by
      simp only [rig_apply, rate, Fin.sum_univ_three]
      fun_prop
    have hs : ContinuousAt (fun d => shift (offset k d) (2*d) d) 0 := by
      unfold shift
      repeat' first | apply ContinuousAt.matrixVecCons | fun_prop
    exact hc.continuousAt.comp hs
  exact (ContinuousAt.smul (by fun_prop : ContinuousAt (fun d : Real => d^(k+2)) 0)
    continuousAt_const).add
    (euclideanEquiv.symm.toLinearMap.continuous_of_finiteDimensional.continuousAt.comp
      (correction_cont hu hx))

/-- Lower bound. Take `d > 0` and a test vector `dual = dual (offset k d) d` of positive norm. Then
`|<dual, w>| / |dual|` is at most the infimum of the norms of velocities with the same rate as `w`.
Any other such `v` differs from `w` by a rigid motion, so their inner products with `dual` agree;
Cauchy-Schwarz bounds that common absolute inner product by `|dual| * |v|`. -/
private theorem lower (k : Nat) {d : Real} (hd : 0 < d) (w : Velocity)
    (hn : 0 < norm (dual (offset k d) d)) :
    |inner Real (dual (offset k d) d) w| / norm (dual (offset k d) d) <=
      minNorm (rateMap euclideanEquiv k d) (rateMap euclideanEquiv k d w) := by
  -- To bound the infimum from below, bound every admissible `v` from below.
  apply le_minNorm (Exists.intro w rfl)
  intro v hv
  -- For `d > 0` the placement is rigid (`branch`): the only first-order flexes are rigid motions.
  have hrig : SpaceRigid (placement k 1 d) bars := (branch k zero_le_one hd).mpr one_pos
  -- `w - v` has zero rate, so it lies in the kernel of the rate map; being in the kernel of a rigid
  -- placement, it is a rigid motion `spaceMotion q`.
  have hker : Membership.mem (LinearMap.ker (rigidity (placement k 1 d) bars)) (euclideanEquiv (w - v)) := by
    change rateMap euclideanEquiv k d (w - v) = 0
    rw [map_sub, hv, sub_self]
  refine Exists.elim (hrig hker) fun q hq => ?_
  -- The test vector is perpendicular to that rigid motion, so `<dual, w - v> = 0`.
  have ho := orthogonal (offset k d) d q
  change inner Real _ (euclideanEquiv.symm (spaceMotion (placement k 1 d) q)) = 0 at ho
  rw [hq, euclideanEquiv.symm_apply_apply, inner_sub_right, sub_eq_zero] at ho
  -- Replace `<dual, w>` by `<dual, v>`; the goal becomes `|<dual, v>| / |dual| <= |v|`, which is
  -- Cauchy-Schwarz.
  rw [ho]
  field_simp
  simpa [mul_comm] using abs_real_inner_le_norm (dual (offset k d) d) v

end Euclidean
open Euclidean

/-- The Euclidean leading law: for every `k >= 1` and every command `x`, `d^(k+2)` times the infimum
of the Euclidean norms of velocities realizing `x` tends to `sqrt 3888 * |stress x|` as `d -> 0+`.
Proof: squeeze between the explicit competitor `lift` (upper bound) and the duality bound `lower` with
the moving test vector `dual` (lower bound). Both bounds have the same limit, also when `stress x = 0`,
where it is 0. -/
theorem leadingLaw_euclidean (k : Nat) (hk : 0 < k) : LeadingLaw euclideanEquiv k := by
  intro x
  -- Every command `x` is the rate of some `z` at the fixed regular placement.
  refine Exists.elim (rateMap_surjective euclideanEquiv 1 one_pos x) fun z hz => ?_
  subst x
  -- For `k >= 1`, `hasDerivAt_direction` gives continuity of `direction k 1` at zero. Multiplying by
  -- the continuous function `d` gives continuity of the offset.
  have hu : ContinuousAt (offset k) 0 :=
    (hasDerivAt_direction hk).continuousAt.mul continuousAt_id
  have hw := (lift_cont k z hu).tendsto
  have hb := (dual_cont hu).tendsto
  rw [lift_zero] at hw
  simp only [offset, mul_zero] at hb
  have hn : norm (dual 0 0) = Real.sqrt 3888 := by
    rw [<- dual_sq, Real.sqrt_sq (norm_nonneg _)]
  have hp : 0 < norm (dual 0 0) := by rw [hn]; positivity
  -- Upper-bound side: `|lift d| -> |stress x| * sqrt 3888`.
  have hi := hw.norm
  rw [norm_smul, Real.norm_eq_abs, hn, mul_comm] at hi
  -- The test vector tends to `dual 0 0`, whose norm is positive, so the denominator stays positive
  -- near zero and the quotient tends to `|stress x| * |dual 0 0|^2 / |dual 0 0| = |stress x| * sqrt 3888`.
  have lo := (hb.inner hw).abs.div hb.norm hp.ne'
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, abs_mul,
    abs_of_nonneg (sq_nonneg (norm (dual 0 0))), show forall a : Real,
      a * norm (dual 0 0)^2 / norm (dual 0 0) = norm (dual 0 0) * a from
      fun a => by field_simp, hn] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (lo.mono_left nhdsWithin_le_nhds) (hi.mono_left nhdsWithin_le_nhds) ?_ ?_
  -- Lower side: apply `lower` to the competitor, then use that the least norm scales with the command
  -- (`minNorm_smul`): the competitor realizes `d^(k+2)` times the command.
  . filter_upwards [self_mem_nhdsWithin,
      (hb.norm.eventually (Ioi_mem_nhds hp)).filter_mono nhdsWithin_le_nhds] with d hd hn'
    have hd' : 0 < d := hd
    have h := lower k hd' (lift k z d) hn'
    rw [lift_spec k z hd', minNorm_smul (rateMap_surjective euclideanEquiv k hd')
      (pow_ne_zero _ hd'.ne'), abs_of_pos (pow_pos hd' _)] at h
    exact h
  -- Upper side: the competitor is one admissible lift, so the infimum is at most its norm.
  . filter_upwards [self_mem_nhdsWithin] with d hd
    have hd' : 0 < d := hd
    have h := minNorm_le (lift_spec k z hd')
    rw [minNorm_smul (rateMap_surjective euclideanEquiv k hd') (pow_ne_zero _ hd'.ne'),
      abs_of_pos (pow_pos hd' _)] at h
    exact h

/-- For `k >= 1` as `d -> 0+`, `d^(2*(k+2)) * cost` tends to `34992 * (cmdS y)^2`. Here `cost` is the
infimum of squared Euclidean speeds, and `cmdS y` is the sum of the six brace rates. The preceding
leading law supplies the hypothesis of `Frame.row_sum`. -/
theorem row_sum_euclidean (k : Nat) (hk : 0 < k) (y : Fin 6 -> Real) :
    Tendsto (fun d => d ^ (2 * (k + 2)) * cost (rateMap euclideanEquiv k d) (cmd y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (34992 * cmdS y ^ 2)) :=
  row_sum euclideanEquiv k (leadingLaw_euclidean k hk) y

/-- For `k >= 1` and `cmdS y = 0`, as `d -> 0+`, `d^(2*(k+1)) * cost` tends to `3888 * (cmdF y)^2`.
The zero sum cancels the leading stress term. -/
theorem row_first_euclidean (k : Nat) (hk : 0 < k) (y : Fin 6 -> Real)
    (hS : cmdS y = 0) :
    Tendsto (fun d => d ^ (2 * (k + 1)) * cost (rateMap euclideanEquiv k d) (cmd y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (3888 * cmdF y ^ 2)) :=
  row_first euclideanEquiv k hk (leadingLaw_euclidean k hk) y hS

/-- For `k >= 1` and `cmdS y = cmdF y = 0`, as `d -> 0+`, `d^(2*k) * cost` tends to
`3888 * (gammaK k)^2 * (cmdDelta y)^2`. The two conditions cancel the first two stress terms, and
`cmdDelta y` is half the difference `y 5 - y 4`. -/
theorem row_second_euclidean (k : Nat) (hk : 0 < k) (y : Fin 6 -> Real)
    (hS : cmdS y = 0) (hF : cmdF y = 0) :
    Tendsto (fun d => d ^ (2 * k) * cost (rateMap euclideanEquiv k d) (cmd y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (3888 * gammaK k ^ 2 * cmdDelta y ^ 2)) :=
  row_second euclideanEquiv k hk (leadingLaw_euclidean k hk) y hS hF

end Connections.SingularControl.Frame
