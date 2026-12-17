import Connections.SingularControl.Regimes
import Observations.OrderLimit

/-!
# The command classification on the source frame (I03)

Source ("the source" below): the project's private notes on sticky-sphere
rigidity (not published). They claim that commands on the six braces split
into four classes by how fast the minimum kinematic cost grows as the moved
joint approaches the singular frame. This file instantiates the lemmas of
`Connections.SingularControl.Regimes` on the repository's own objects:

* rate map: `CrossMath.Rigidity.rigidity (Observations.Joint.placement k 1 d)
  CrossMath.Struts.bars`, the 30 x 36 rate matrix (half the derivative of
  each squared bar length) of the frame `CrossMath.Struts.frame 0` with joint
  0 moved by `(xi d * d, 2 d, d)`, `xi = Observations.Joint.direction k 1`;
* commands: `cmd y = (0_24, y)`, a rate on each of the six braces only;
* stress: `stress`, 2 on the 24 face bars and -3 on the six braces.

Velocities live in any real normed space `V` identified with `Sites 12 3` by
a linear equivalence `e`. Every theorem below holds for whatever norm `V`
carries, with the hypothesis `LeadingLaw` read in that norm. For `k >= 1`,
the source's Euclidean matrix limit implies `LeadingLaw` when `e` preserves
the coordinate Euclidean norm. `Connections.SingularControl.Leading` proves
`LeadingLaw` in that norm for every `k >= 1`; changing the norm can change
its coefficient (so it can then be false).

## Hypothesis kept

`LeadingLaw e k`: for every vector `x` of 30 bar rates,
`d^(k+2) * minNorm (rateMap e k d) x -> sqrt 3888 * |stress x|`, with `d -> 0+` here and
in every limit below. It follows from the source's step 1 (lim d^(2m) G(d)^-1 = 3888 sigma
sigma^T, G = R R^T) in the Euclidean norm: there the shortest lift of `x` is
`R^T G^-1 x`, of squared norm `x^T G^-1 x`, so the scaled matrix limit gives
`3888 (stress x)^2` and its square root gives the norm limit. This file does not prove it;
`leadingLaw_euclidean` in `Connections.SingularControl.Leading` does, for the
Euclidean norm and `k >= 1`.

## What is proved, with no other hypothesis

* `stress_frame`: `stress` annihilates the rate map at `d = 0`.
* `rateMap_surjective`: the rate map is onto for every `d > 0` (from
  `Observations.Joint.branch` and `CrossMath.Rigidity.space_isostatic`).
* `rateMap_split`: `R(d) = R(0) + d T(xi d)` exactly, `T(x)` the rate map
  of the displacement `(x, 2, 1)` of joint 0.
* `hasDerivAt_direction`: for `k >= 1`, `xi` has derivative `dirSlope k` at 0.
* Explicit lifts, checked row by row against the rate matrix. Number the braces 0 to 5,
  let `e_j` be the unit coordinate vectors and `f_j = e_0 - e_j`:
  `zeroSumLift_spec` (every zero-sum command), `probeLift_spec` and
  `probeLift1_spec` (the second-order representative
  `q = f4 - f5 + (2 s/3) f2`), `staticLift_spec` with `tangent_staticLift`
  (the basis `f1`, `f3`, `f4 + f5` of the bounded commands have lifts annihilated
  by `T(x)` for every `x`, hence exact for every `d`).
* Stress pairings: `stress_tangent_zeroSumLift` (gives `F`),
  `stress_unit_probeLift`, `stress_tangent_probeLift1`, and `gammaK_eq`
  (gives the source's `gamma_1 = 1277 sqrt 85 / 17340` and
  `gamma_k = 21 sqrt 85 / 289` for `k >= 2`).

## The classification (under `LeadingLaw`)

With `S = sum y`, `F = (-3 y2 + s (y4 - y5))/2`, `Delta = (y5 - y4)/2`,
`s = sqrt (45/17)` and `m = k + 2`:

* `row_sum`: `d^(2m) cost -> 34992 S^2` for every command;
* `row_first`: if `k >= 1` and `S = 0`, `d^(2m-2) cost -> 3888 F^2`;
* `row_second`: if `k >= 1` and `S = F = 0`, `d^(2m-4) cost -> 3888 gamma_k^2 Delta^2`;
* `row_bounded`: if `S = F = Delta = 0`, `cost <= |lift|^2` for every `d`,
  with no use of `LeadingLaw`.

Each of the first three rows is a scaled limit. It gives growth of the
cost exactly like `d^-(2m)`, `d^-(2m-2)` or `d^-(2m-4)` when its limiting
coefficient is positive (S, F or Delta nonzero); when the coefficient is 0
it says only that the cost is of smaller order, and the next row applies.
For `k >= 1` the cases are exhaustive: the first nonzero entry among S, F
and Delta picks the row, and if all three vanish `row_bounded` applies.
Lean states the four rows one by one; there is no single combined theorem.
`minNorm` and `cost` are infima; that they are attained is not used.

## The idea of the argument

The nonzero functional `stress` annihilates the rate matrix at `d = 0` (`stress_frame`).
So if a fixed command `r` had lifts of bounded norm as `d -> 0+`, then `stress r` would be
`d` times a bounded quantity, hence 0. For brace commands `stress (cmd y) = -3 S`
(`stress_cmd`). Under `LeadingLaw`, `row_sum` gives the scaled cost limit for every brace
command; if `S` is nonzero the leading term is `34992 S^2 d^(-2m)`.

For `k >= 1` and `S = 0` we pick an explicit exact lift `z0` of the command for the frame at `d = 0`
(`zeroSumLift_spec`). Because `R(d) = R(0) + d T(xi d)` (`rateMap_split`), the same `z0`
leaves the residual `-d T(xi d) z0`, which is of order `d`. Its stress pairing divided by `d`
tends to `-F` (`stress_tangent_zeroSumLift`), and under `LeadingLaw` the size of `F` decides
the next growth rate (`row_first`).
When `F = 0` as well, split `y` into `Delta * probeCmd s` and a remainder with a static lift
(`row_second`). Take the combined base lift `w0` and add `d w1`, where `R(0) w1 = -T(s) w0`
(`probeLift1_spec`). The residual divided by `d^2` is
`-((T(xi d) - T(s)) w0 / d + T(xi d) w1)`: the first term comes from the derivative of the
direction `xi`, the second from the correction lift. Their limiting stress pairing has
magnitude `gamma_k * |Delta|` (`gammaK_eq`). When also `Delta = 0`, a lift that is exact for
every `d` exists (`tangent_staticLift`), so the cost stays bounded (`row_bounded`).
The abstract limit lemmas (`first_cancellation`, `second_cancellation` in `Regimes`) apply
`LeadingLaw` to the residual vectors divided by `d` or `d^2`, which converge, and the
triangle inequality for `minNorm` controls the error of replacing a moving residual by its
limit; the bounded lift contributes nothing after scaling. This file supplies the explicit
lifts, the pairings and the checks that the hypotheses of those lemmas hold.
The lift tables were found with a computer algebra system and are checked bar by bar in
Lean. The proof of `gammaK_eq` evaluates the slope separately for `k = 1` and `k >= 2`,
simplifies with `s^2 = 45/17` and takes an absolute value.

## How the route compares with the literature

The ingredients are standard. A stress is a left null vector of the rigidity matrix. In
[ConnellyGortler2015] (Section 2.1, Theorem 2.5, read there) second-order rigidity holds
exactly when every nontrivial first-order flex is blocked by an equilibrium stress, that is,
some stress has positive quadratic form on it.
For a full-row-rank matrix `A`, the Euclidean shortest solution of `A z = r` is
`A^T (A A^T)^-1 r`; it is perpendicular to the kernel, so adding a nonzero kernel vector
makes it longer [Boyd2012]. For a real-analytic family of real matrices with `d` real, the
pseudoinverse has a Laurent expansion near `d = 0` [AvrachenkovLasserre2013] (Theorem 7 of
the preprint); the frame's leading coefficient still needs a calculation.
Our route does not expand the pseudoinverse. `row_sum` squares the leading norm limit directly;
`row_first` and `row_second` use explicit lifts and the stress pairings of the residuals;
`row_bounded` uses one exact lift.
For a bar framework, Theorem 2.5 of [ConnellyGortler2015] tests each nontrivial first-order
flex by asking whether some equilibrium stress gives a positive weighted sum of squared
relative joint velocities. Here the stress is fixed and is applied to the residual bar rates
of a prescribed command. We did not find the four-class cost law for this frame stated in
the sources consulted, and no published proof of it was read.

## References

* [AvrachenkovLasserre2013] K. E. Avrachenkov and J. B. Lasserre, "Analytic perturbation of
  generalized inverses", Linear Algebra and its Applications 438, 1793-1813, 2013,
  doi:10.1016/j.laa.2011.10.037.
* [Boyd2012] S. Boyd, "Least-norm solutions of underdetermined equations", lecture 8 of EE263,
  Stanford University, Autumn 2012-13 (lecture notes).
* [ConnellyGortler2015] R. Connelly and S. J. Gortler, "Prestress stability of triangulated
  convex polytopes and universal second-order rigidity", arXiv:1510.04185.
-/

noncomputable section

namespace Connections.SingularControl.Frame

open Filter Topology CrossMath CrossMath.Rigidity CrossMath.Struts Observations.Joint

/-! ## Commands, stress and the conditions -/

/-- The command `(0_24, y)`: zero rate on the 24 face bars, `y` on the six braces. -/
def cmd : Rate (Fin 6 -> Real) (Fin 30 -> Real) where
  toFun y := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    y 0, y 1, y 2, y 3, y 4, y 5]
  map_add' y z := by funext b; fin_cases b <;> simp
  map_smul' c y := by funext b; fin_cases b <;> simp

/-- The source's singular stress: 2 on the 24 face bars, -3 on the six braces. -/
def stress : Rate (Fin 30 -> Real) Real where
  toFun r := 2 * (r 0 + r 1 + r 2 + r 3 + r 4 + r 5 + r 6 + r 7 + r 8 + r 9 + r 10 + r 11 +
      r 12 + r 13 + r 14 + r 15 + r 16 + r 17 + r 18 + r 19 + r 20 + r 21 + r 22 + r 23) -
    3 * (r 24 + r 25 + r 26 + r 27 + r 28 + r 29)
  map_add' r q := by simp only [Pi.add_apply]; ring
  map_smul' c r := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The limiting direction coordinate `s = sqrt (45/17)`. -/
def xi0 : Real := Real.sqrt (45 / 17)

/-- The sum `S` of the six brace rates, with `stress (cmd y) = -3 S` (`stress_cmd`). If a
fixed brace command has lifts whose norms stay bounded as `d -> 0+`, then `S = 0`. -/
def cmdS (y : Fin 6 -> Real) : Real := y 0 + y 1 + y 2 + y 3 + y 4 + y 5

/-- The first-order coefficient `F = (-3 y2 + s (y4 - y5)) / 2` of a zero-sum command: the
stress pairing of `T(s)` applied to `zeroSumLift y` (`stress_tangent_zeroSumLift` at
`x = s`). For `k >= 1` the residual divided by `d` has limiting stress pairing `-F`. -/
def cmdF (y : Fin 6 -> Real) : Real := (-3 * y 2 + xi0 * (y 4 - y 5)) / 2

/-- The second-order coordinate `Delta = (y5 - y4) / 2` of a command with `S = F = 0`. -/
def cmdDelta (y : Fin 6 -> Real) : Real := (y 5 - y 4) / 2

/-- The source's `gamma_k`. -/
def gammaK (k : Nat) : Real :=
  if k = 1 then 1277 * Real.sqrt 85 / 17340 else 21 * Real.sqrt 85 / 289

/-- The source's representative `q = f4 - f5 + (2x/3) f2`, `fj = e0 - ej`. -/
def probeCmd (x : Real) : Fin 6 -> Real := ![2 * x / 3, 0, -(2 * x / 3), 0, -1, 1]

/-- `s = sqrt (45/17)` is positive. -/
theorem xi0_pos : 0 < xi0 := Real.sqrt_pos.mpr (by norm_num)

/-- `s ^ 2 = 45/17`, the defining relation of `s`. -/
theorem xi0_sq : xi0 ^ 2 = 45 / 17 := Real.sq_sqrt (by norm_num)

/-- `sqrt 85 = 17 s / 3`: indeed `(17 s / 3)^2 = 289 * (45/17) / 9 = 85`. It converts the
source's `gamma_k`, written with `sqrt 85`, into a multiple of `s`. -/
theorem sqrt85 : Real.sqrt 85 = 17 * xi0 / 3 := by
  have h : (85 : Real) = (17 * xi0 / 3) ^ 2 := by
    rw [div_pow, mul_pow, xi0_sq]; norm_num
  -- t = 17 s / 3 > 0, so sqrt (t^2) = |t| = t
  rw [h, Real.sqrt_sq (by have := xi0_pos; positivity)]

/-- The stress of a brace command is `-3 S`: the 24 face entries are 0 and the six braces
carry weight -3. -/
theorem stress_cmd (y : Fin 6 -> Real) : stress (cmd y) = -3 * cmdS y := by
  simp [stress, cmd, cmdS]

/-! ## The frame's rate map -/

/-- Joint 0 at `(x, 2, 1)`, every other joint at the origin. -/
def tangentSites (x : Real) : Sites 12 3 :=
  ![![x, 2, 1], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
    ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]

/-- Joint 0 at `(1, 0, 0)`, every other joint at the origin. -/
def unitSites : Sites 12 3 :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0],
    ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]

/-- For a bar `b` with end points `i` and `j`, row `b` applied to the velocity `z` is
`(p_i - p_j) . (z_i - z_j)`: half the derivative at `t = 0` of the squared bar length along
the placement `p + t z`. This is `rate`, so the statement holds by definition. -/
theorem rig_apply (p z : Sites 12 3) (b : Fin 30) :
    rigidity p bars z b = rate p z (bars b).1 (bars b).2 := rfl

/-- The rate matrix is linear in the placement. -/
theorem rigidity_add_smul (p q : Sites 12 3) (c : Real) :
    rigidity (p + HSMul.hSMul c q) bars = rigidity p bars + HSMul.hSMul c (rigidity q bars) := by
  -- compare the two linear maps at each velocity z and bar b. The row is a dot product of a
  -- position difference and a velocity difference, so it distributes over p + c q
  refine LinearMap.ext fun z => funext fun b => ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, rig_apply, rate, Fin.sum_univ_three]
  ring

/-- The moved placement is the singular frame plus `d` times the displacement
`(xi d, 2, 1)` of joint 0: the shift `(xi d * d, 2 d, d)` is `d` times `(xi d, 2, 1)`. -/
theorem placement_split (k : Nat) (d : Real) :
    placement k 1 d = frame 0 + HSMul.hSMul d (tangentSites (direction k 1 d)) := by
  -- check each of the 12 x 3 coordinates; only joint 0 differs, and there it is arithmetic
  funext i j
  fin_cases i <;> fin_cases j <;> simp [placement, shift, frame, tangentSites] <;> ring

/-- The displacement `(x, 2, 1)` is `(0, 2, 1)` plus `x` times `(1, 0, 0)`; `x` enters
linearly. -/
theorem tangentSites_split (x : Real) :
    tangentSites x = tangentSites 0 + HSMul.hSMul x unitSites := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [tangentSites, unitSites]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
  (e : LinearEquiv (RingHom.id Real) V (Sites 12 3))

/-- The source's `R(d)` on velocities in `V`. -/
def rateMap (k : Nat) (d : Real) : Rate V (Fin 30 -> Real) :=
  (rigidity (placement k 1 d) bars).comp e.toLinearMap

/-- `R(0)`, the rate map of the singular frame. -/
def baseMap : Rate V (Fin 30 -> Real) := (rigidity (frame 0) bars).comp e.toLinearMap

/-- `T(x)`, the rate map of the displacement `(x, 2, 1)` of joint 0. -/
def tangentMap (x : Real) : Rate V (Fin 30 -> Real) :=
  (rigidity (tangentSites x) bars).comp e.toLinearMap

/-- Exactly `R(d) = R(0) + d T(xi d)`: the rate map is linear in the placement
(`rigidity_add_smul`) and the placement splits as in `placement_split`. -/
theorem rateMap_split (k : Nat) (d : Real) :
    rateMap e k d = baseMap e + HSMul.hSMul d (tangentMap e (direction k 1 d)) := by
  unfold rateMap baseMap tangentMap
  rw [placement_split, rigidity_add_smul, LinearMap.add_comp, LinearMap.smul_comp]

/-- `T(x) v = T(0) v + x * (rate of v at the unit displacement)`: `T` is affine in `x`
(`tangentSites_split`). -/
theorem tangentMap_apply (x : Real) (v : V) :
    tangentMap e x v = tangentMap e 0 v + HSMul.hSMul x (rigidity unitSites bars (e v)) := by
  unfold tangentMap
  rw [tangentSites_split x, rigidity_add_smul]
  rfl

/-- For every `d > 0` every command of 30 bar rates is reachable. The moved frame is
first-order rigid (`branch`), and with 36 coordinates, 30 bars and 6 rigid motions the
bar count is exact, so the rate matrix has rank 30 (`space_isostatic`). Hence `minNorm` and
`cost` are the infimum over a nonempty set. -/
theorem rateMap_surjective (k : Nat) {d : Real} (hd : 0 < d) :
    Function.Surjective (rateMap e k d) := by
  have hrig : SpaceRigid (placement k 1 d) bars := (branch k zero_le_one hd).mpr one_pos
  have h := (space_isostatic _ _ hrig (by norm_num)).1
  have htop : LinearMap.range (rigidity (placement k 1 d) bars) = Top.top :=
    Submodule.eq_top_of_finrank_eq (by rw [h]; simp)
  exact (LinearMap.range_eq_top.mp htop).comp e.surjective

/-- Surjectivity holds for all small positive `d`, the form in which `Regimes` uses it. -/
theorem eventually_surjective (k : Nat) :
    Filter.Eventually (fun d => Function.Surjective (rateMap e k d)) (nhdsWithin 0 (Set.Ioi 0)) := by
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact rateMap_surjective e k hd

/-- `stress` lies in the left null space of `R(0)`: the weighted sum of all 30 bar rates of
the singular frame vanishes for every velocity `z` (uniqueness is not proved here). In the
weighted sum the coefficient of each joint velocity is the stress-weighted sum of the
incident bar vectors, an equilibrium condition; the row expansion checks that it is zero at
every joint. -/
theorem stress_frame (z : Sites 12 3) : stress (rigidity (frame 0) bars z) = 0 := by
  simp only [stress, LinearMap.coe_mk, AddHom.coe_mk, rig_apply, rate, Fin.sum_univ_three]
  simp [frame, bars]
  ring

/-! ## The path direction and its slope -/

/-- For `k >= 1`, this is `xi'(0)`. The factor `0 ^ (k - 1)` is 1 for `k = 1` and 0 for
`k >= 2`. -/
def dirSlope (k : Nat) : Real :=
  ((45 + (k : Real) * 0 ^ (k - 1)) * 34 - 90 * 45) / 34 ^ 2 / (2 * xi0)

/-- At `d = 0` the path direction is `s`, since `(90 + 0)/(34 + 0) = 45/17`; needs `0 < k`
so that `0 ^ k = 0`. -/
theorem direction_zero {k : Nat} (hk : 0 < k) : direction k 1 0 = xi0 := by
  unfold direction xi0
  rw [zero_pow hk.ne']
  norm_num

/-- For `k >= 1`, `xi = sqrt (n / q)` is differentiable at 0 with derivative `dirSlope k`,
where `n = 90 + 45 d + d^k` and `q = 34 + 45 d`. The quotient rule uses `n'(0) = 45 + k 0^(k-1)`,
`q'(0) = 45` and `q(0) = 34`; the square-root rule uses `(n/q)(0) = 45/17 > 0`. -/
theorem hasDerivAt_direction {k : Nat} (hk : 0 < k) :
    HasDerivAt (direction k 1) (dirSlope k) 0 := by
  have hn : HasDerivAt (fun d : Real => 90 + 45 * d + 1 * d ^ k)
      (45 * 1 + 1 * ((k : Real) * 0 ^ (k - 1))) 0 :=
    (((hasDerivAt_id' (0 : Real)).const_mul 45).const_add 90).add
      ((hasDerivAt_pow k (0 : Real)).const_mul 1)
  have hd : HasDerivAt (fun d : Real => 34 + 45 * d) (45 * 1) 0 :=
    ((hasDerivAt_id' (0 : Real)).const_mul 45).const_add 34
  have hq := (hn.div hd (by norm_num)).sqrt (by norm_num [Pi.div_apply, zero_pow hk.ne'])
  -- match the derivative given by the rules with `dirSlope`; n(0) = 90, q(0) = 34
  refine hq.congr_deriv ?_
  simp only [Pi.div_apply, zero_pow hk.ne']
  have h0 : ((90 : Real) + 45 * 0 + 1 * 0) / (34 + 45 * 0) = 45 / 17 := by norm_num
  rw [h0]
  unfold dirSlope xi0
  ring

/-- For `k >= 1` and fixed `v`, `T(xi d) v -> T(s) v` as `d -> 0+`. The direction `xi d` tends
to `s` (`tangent_limit`) and `T(x) v` is affine in `x`. It is the continuity hypothesis of
`first_cancellation` and `second_cancellation`. -/
theorem tangentMap_tendsto {k : Nat} (hk : 0 < k) (v : V) :
    Tendsto (fun d => tangentMap e (direction k 1 d) v) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (tangentMap e xi0 v)) := by
  have h := ((tangent_limit hk 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : Real)))).smul_const
    (rigidity unitSites bars (e v))
  rw [tangentMap_apply e xi0 v]
  exact (tendsto_const_nhds.add h).congr fun d => (tangentMap_apply e (direction k 1 d) v).symm

/-- For `k >= 1` and fixed `v`, the difference quotient `(T(xi d) v - T(s) v) / d` tends to
`xi'(0)` times the unit-displacement rate of `v`. For `v` the base lift this limit is the
`tau1` of `second_cancellation`. -/
theorem tangentMap_slope {k : Nat} (hk : 0 < k) (v : V) :
    Tendsto (fun d => HSMul.hSMul (Inv.inv d)
        (tangentMap e (direction k 1 d) v - tangentMap e xi0 v))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (HSMul.hSMul (dirSlope k) (rigidity unitSites bars (e v)))) := by
  have hs := (hasDerivAt_direction hk).tendsto_slope_zero_right
  -- by `tangentMap_apply` the difference T(xi t) v - T(s) v is (xi t - s) times a fixed vector
  refine (hs.smul_const (rigidity unitSites bars (e v))).congr fun t => ?_
  rw [zero_add, direction_zero hk, tangentMap_apply e (direction k 1 t) v,
    tangentMap_apply e xi0 v, smul_eq_mul, mul_smul, sub_smul]
  congr 1
  abel

/-! ## Explicit lifts (found with a computer algebra system, checked here row by row) -/

/-- A velocity of the 12 joints: a table of rational combinations of `y 1, ..., y 5` (it
ignores `y 0`) found by computer algebra. At the singular placement it realizes the brace
command obtained from `y` by subtracting `S(y)` from coordinate 0, which has sum zero; for a
zero-sum `y` that is `y` itself (`zeroSumLift_spec`). -/
def zeroSumLift (y : Fin 6 -> Real) : Sites 12 3 :=
  ![![3*y 1/8 + 3*y 2/16 + 3*y 3/16 + y 4/4 + y 5/8, -y 1/8 - 3*y 2/16 - y 3/16 - y 4/8 - y 5/8, y 1/8 - 3*y 2/16 + y 3/16 + y 5/8],
    ![y 1/8 + y 2/16 + y 3/16 + y 4/8, y 1/8 - y 2/16 + y 3/16, -3*y 1/8 + y 2/16 - 3*y 3/16 - y 4/8],
    ![3*y 1/8 + 3*y 2/16 + 3*y 3/16 + y 4/4 + y 5/8, y 1/8 + y 2/16 + 3*y 3/16 + y 4/8 + y 5/8, y 1/8 + y 2/16 - 3*y 3/16 + y 5/8],
    ![y 1/8 + y 2/16 + y 3/16 + y 4/8, -y 1/8 - y 2/16 + y 3/16, -3*y 1/8 - 3*y 2/16 + y 3/16 - y 4/8],
    ![y 1/4 + y 2/4 + y 3/8 + y 4/8 + y 5/8, y 1/4 + y 3/8 - y 4/8 + y 5/8, -y 1/2 - y 2/4 - y 3/4 - y 4/4 - y 5/8],
    ![y 1/4 + y 2/8 + y 3/4 + y 4/8 + y 5/8, -y 1/4 - y 2/8 + y 4/8 - y 5/8, -y 1/2 - y 2/4 - y 3/4 - y 4/4 - y 5/8],
    ![y 1/4 + y 3/8 + y 4/8 + y 5/8, y 1/4 + y 3/8 + y 4/8 - y 5/8, y 5/8],
    ![y 1/4 + y 2/8 + y 4/8 + y 5/8, -y 1/4 - y 2/8 - y 4/8 + y 5/8, y 5/8],
    ![y 1 + y 2/2 + y 3/2 + y 4/2 + y 5/2, 0, -y 1/4 - y 2/8 - y 3/8],
    ![0, 0, -y 1/4 - y 2/8 - y 3/8 - y 4/4],
    ![0, 0, y 5/4],
    ![0, 0, 0]]

/-- Lifts of the bounded directions `-y1 f1 - y3 f3 - y4 (f4 + f5)`, `fj = e0 - ej`: these
are the commands with `y2 = 0`, `y4 = y5`, `S = 0` (`staticLift_spec`). The lift is
annihilated by `T(x)` for every `x` (`tangent_staticLift`), so it lifts the command exactly
for every `d`. -/
def staticLift (y : Fin 6 -> Real) : Sites 12 3 :=
  ![![-y 1/2 - y 3/4 - y 4/2, -y 1/2 - y 3/4 - y 4, y 4/4],
    ![-y 1/2 - y 3/4 - y 4/2, -y 4/4, y 1/2 + y 3/4 + y 4],
    ![-y 1/2 - y 3/4 - y 4/2, -y 1/4 - y 4/2, -y 1/2 - y 3/2 - 3*y 4/4],
    ![-y 1/2 - y 3/4 - y 4/2, -y 1/4 - y 4/4, y 3/4],
    ![-y 1/2 - y 3/4 - y 4/2, -y 1/2 - y 3/4 - y 4, y 4/4],
    ![-y 1/2 - y 3/8 - y 4/2, y 3/8, -y 1/4 - y 3/8 - y 4/4],
    ![-y 1/2 - y 3/4 - y 4/2, -y 1/2 - y 3/4 - y 4, y 4/4],
    ![-y 1/2 - 3*y 3/8 - y 4/2, y 3/8, -y 1/4 - y 3/8 - y 4/4],
    ![-y 1/2 - y 3/4 - y 4/2, -y 1/2 - y 3/4 - y 4, y 4/4],
    ![-y 1 - y 3/2 - y 4, 0, 0],
    ![-y 1/2 - y 3/4 - y 4/2, -y 1/2 - y 3/4 - y 4, y 4/4],
    ![0, 0, 0]]

/-- The first-order lift `z0` of `probeCmd x`. -/
def probeLift (x : Real) : Sites 12 3 :=
  ![![-x/8 - 1/8, x/8, x/8 + 1/8],
    ![-x/24 - 1/8, x/24, 1/8 - x/24],
    ![-x/8 - 1/8, -x/24, 1/8 - x/24],
    ![-x/24 - 1/8, x/24, x/8 + 1/8],
    ![-x/6, 1/4, x/6 + 1/8],
    ![-x/12, x/12 - 1/4, x/6 + 1/8],
    ![0, -1/4, 1/8],
    ![-x/12, x/12 + 1/4, 1/8],
    ![-x/3, 0, x/12],
    ![0, 0, x/12 + 1/4],
    ![0, 0, 1/4],
    ![0, 0, 0]]

/-- The second-order lift `z1`: `R(0) z1 = -T(s) z0` at `x = s`. -/
def probeLift1 (x : Real) : Sites 12 3 :=
  ![![55/408 - x/24, 2/17 - x/8, -x/24 - 35/408],
    ![2/17, 2/51, -10/51],
    ![10/51, 2/17, -2/51],
    ![2/17, 2/51, -2/51],
    ![8/51, 0, -16/51],
    ![4/51, 4/17, -8/51],
    ![8/51, 8/51, 0],
    ![4/51, -4/51, 0],
    ![0, 16/51, -4/17],
    ![0, 0, -4/17],
    ![0, 0, 0],
    ![0, 0, 0]]

/-- The vector with `R(0) (probeLift1 x) + T(x) (probeLift x) = (x^2 - 45/17) * probeDefect`
(`probeLift1_spec`); the sum vanishes at `x = s`. -/
def probeDefect : Fin 30 -> Real :=
  ![1/24, 0, 0, 0, -1/8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5/24, 0, 0, 0, -1/8, 0, 0, 0,
    0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 4000000

/-- The lift `zeroSumLift y` of a zero-sum command is exact for the singular frame: its 30
bar rates are `(0_24, y)`. Checked bar by bar; each row is a linear identity in the entries
of `y`, closed by `simp` and `linarith`; `S = 0` recovers the omitted rate
`y0 = -(y1 + y2 + y3 + y4 + y5)`. -/
theorem zeroSumLift_spec (y : Fin 6 -> Real) (hS : cmdS y = 0) :
    rigidity (frame 0) bars (zeroSumLift y) = cmd y := by
  unfold cmdS at hS
  funext b
  simp only [rig_apply]
  fin_cases b <;> simp [rate, Fin.sum_univ_three, frame, bars, zeroSumLift, cmd] <;>
    linarith

/-- For every `y`, `stress (T(x) (zeroSumLift y)) = (-3 y2 + x (y4 - y5)) / 2`. At `x = s`
this is `F`. For a zero-sum command and `x = xi d` it is the negative of the stress pairing of
the residual divided by `d`. Verified by writing out the 30 bar rates and collecting terms
with `ring`. -/
theorem stress_tangent_zeroSumLift (x : Real) (y : Fin 6 -> Real) :
    stress (rigidity (tangentSites x) bars (zeroSumLift y)) = (-3 * y 2 + x * (y 4 - y 5)) / 2 := by
  simp only [stress, LinearMap.coe_mk, AddHom.coe_mk, rig_apply, rate, Fin.sum_univ_three]
  simp [tangentSites, bars, zeroSumLift]
  ring

/-- For `y2 = 0`, `y4 = y5` and `S = 0` the lift `staticLift y` is exact at `d = 0`: its
rates are `(0_24, y)`. A row-by-row check. The table uses only `y1`, `y3` and `y4`; the
hypotheses supply `y2 = 0`, `y5 = y4` and `y0 = -y1 - y3 - 2 y4`. -/
theorem staticLift_spec (y : Fin 6 -> Real) (h2 : y 2 = 0) (h45 : y 4 = y 5)
    (hS : cmdS y = 0) : rigidity (frame 0) bars (staticLift y) = cmd y := by
  unfold cmdS at hS
  funext b
  simp only [rig_apply]
  fin_cases b <;> simp [rate, Fin.sum_univ_three, frame, bars, staticLift, cmd] <;>
    linarith

/-- For the fixed velocity `staticLift y`, the displacement `(x, 2, 1)` of joint 0 adds zero
to every bar rate, for every `x`. Each bar row `(a_i - a_j) . (z_i - z_j)` is a polynomial
identity in `x` and `y`, verified by `ring`. So `R(d)` and `R(0)` give the same rates on this
lift for every `d`, which is why such commands have a `d`-independent lift. -/
theorem tangent_staticLift (x : Real) (y : Fin 6 -> Real) :
    rigidity (tangentSites x) bars (staticLift y) = 0 := by
  funext b
  simp only [Pi.zero_apply, rig_apply]
  fin_cases b <;> simp [rate, Fin.sum_univ_three, tangentSites, bars, staticLift] <;>
    ring

/-- `staticLift y` is also annihilated by the unit displacement `(1, 0, 0)` of joint 0, the
part of `T(x)` that depends on `x` (`tangentMap_apply`). -/
theorem unit_staticLift (y : Fin 6 -> Real) : rigidity unitSites bars (staticLift y) = 0 := by
  funext b
  simp only [Pi.zero_apply, rig_apply]
  fin_cases b <;> simp [rate, Fin.sum_univ_three, unitSites, bars, staticLift]

/-- `probeLift x` realizes `probeCmd x` at `d = 0`. This command has `S = 0`, `Delta = 1` and `F = x - s`,
so the representative for the second-order row is `probeCmd s`. A row-by-row `ring` check. -/
theorem probeLift_spec (x : Real) : rigidity (frame 0) bars (probeLift x) = cmd (probeCmd x) := by
  funext b
  simp only [rig_apply]
  fin_cases b <;> simp [rate, Fin.sum_univ_three, frame, bars, probeLift, cmd,
    probeCmd] <;> ring

/-- The correction lift: `R(0) z1 + T(x) z0 = (x^2 - 45/17) * probeDefect`, with
`z0 = probeLift x` and `z1 = probeLift1 x`. At `x = s` the right side is 0, so
`R(0) z1 = -T(s) z0`, and adding `d z1` cancels the first-order term `-d T(s) z0` of the
residual. Checked bar by bar with `ring`. -/
theorem probeLift1_spec (x : Real) :
    rigidity (frame 0) bars (probeLift1 x) + rigidity (tangentSites x) bars (probeLift x) =
      HSMul.hSMul (x ^ 2 - 45 / 17) probeDefect := by
  funext b
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rig_apply]
  fin_cases b <;> simp [rate, Fin.sum_univ_three, frame, tangentSites, bars,
    probeLift, probeLift1, probeDefect] <;> ring

/-- The stress pairing of the unit-displacement rate of `probeLift x` is `-1`, for every `x`.
Multiplying it by `xi'(0)` gives the slope contribution `-xi'(0)` of the probe. -/
theorem stress_unit_probeLift (x : Real) :
    stress (rigidity unitSites bars (probeLift x)) = -1 := by
  simp only [stress, LinearMap.coe_mk, AddHom.coe_mk, rig_apply, rate, Fin.sum_univ_three]
  simp [unitSites, bars, probeLift]
  ring

/-- The stress pairing of `T(x)` with the second lift `probeLift1 x`:
`-5 x^2/24 - 14 x/17 + 75/136`. Explicit expansion of the 30 bar rates; `ring` closes it. -/
theorem stress_tangent_probeLift1 (x : Real) :
    stress (rigidity (tangentSites x) bars (probeLift1 x)) =
      -5 * x ^ 2 / 24 - 14 * x / 17 + 75 / 136 := by
  simp only [stress, LinearMap.coe_mk, AddHom.coe_mk, rig_apply, rate, Fin.sum_univ_three]
  simp [tangentSites, bars, probeLift1]
  ring

/-- The second-order stress coefficient: `|-xi'(0) + stress(T(s) z1)| = gamma_k`, for `k >= 1`,
where `gamma_1 = 1277 sqrt 85 / 17340` and `gamma_k = 21 sqrt 85 / 289` for `k >= 2`. The slope
`xi'(0)` is `dirSlope k`, which depends on `k` only through `k = 1` or `k >= 2`. -/
theorem gammaK_eq {k : Nat} (hk : 0 < k) :
    |-(dirSlope k) + (-5 * xi0 ^ 2 / 24 - 14 * xi0 / 17 + 75 / 136)| = gammaK k := by
  -- the pairing is a rational multiple of s once s^2 = 45/17 is used; then take the
  -- absolute value and rewrite sqrt 85 as 17 s / 3
  have hx := xi0_pos
  have hs := xi0_sq
  rcases Nat.lt_or_ge k 2 with h | h
  -- k = 1: the numerator derivative is 46, so dirSlope 1 = -(21131/52020) s
  . obtain rfl : k = 1 := by omega
    have hd : dirSlope 1 = -(21131 / 52020) * xi0 := by
      unfold dirSlope
      rw [div_div, div_eq_iff (by positivity)]
      norm_num
      linear_combination (-(21131 / 52020 * 2312)) * hs
    have hv : -(dirSlope 1) + (-5 * xi0 ^ 2 / 24 - 14 * xi0 / 17 + 75 / 136) =
        -(21709 / 52020 * xi0) := by
      rw [hd]; linear_combination (-5 / 24) * hs
    rw [hv, abs_neg, abs_of_pos (by positivity), gammaK, if_pos rfl, sqrt85]
    ring
  -- k >= 2: 0^(k-1) = 0, so dirSlope k = -(7/17) s and the pairing is -(7/17) s
  . have hd : dirSlope k = -(7 / 17) * xi0 := by
      unfold dirSlope
      rw [zero_pow (by omega), div_div, div_eq_iff (by positivity)]
      norm_num
      linear_combination (-(7 / 17 * 2312)) * hs
    have hv : -(dirSlope k) + (-5 * xi0 ^ 2 / 24 - 14 * xi0 / 17 + 75 / 136) =
        -(7 / 17 * xi0) := by
      rw [hd]; linear_combination (-5 / 24) * hs
    rw [hv, abs_neg, abs_of_pos (by positivity), gammaK, if_neg (by omega), sqrt85]
    ring

/-! ## The four rows -/

/-- The source's step 1, a hypothesis in this file, where the norm is arbitrary.
For the Euclidean norm and `k >= 1` it is `leadingLaw_euclidean` in
`Connections.SingularControl.Leading`; for another norm it may be false. -/
def LeadingLaw (k : Nat) : Prop :=
  forall x : Fin 30 -> Real, Tendsto (fun d => d ^ (k + 2) * minNorm (rateMap e k d) x)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 3888 * |stress x|))

/-- If `R(d)` is onto for all small `d > 0` and `d^n * minNorm -> L`, then
`d^(2n) * cost -> L^2` as `d -> 0+`. Surjectivity makes the command reachable, so
`cost = minNorm^2` (`cost_eq_sq`), and squaring is continuous. -/
theorem cost_limit {R : Real -> Rate V (Fin 30 -> Real)} {r : Fin 30 -> Real} {n : Nat}
    {L : Real}
    (hsurj : Filter.Eventually (fun d => Function.Surjective (R d)) (nhdsWithin 0 (Set.Ioi 0)))
    (h : Tendsto (fun d => d ^ n * minNorm (R d) r) (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) :
    Tendsto (fun d => d ^ (2 * n) * cost (R d) r) (nhdsWithin 0 (Set.Ioi 0)) (nhds (L ^ 2)) := by
  refine (h.pow 2).congr' ?_
  filter_upwards [hsurj] with d hd
  rw [cost_eq_sq (hd r), mul_pow, <- pow_mul, mul_comm n 2]

/-- Row 1: under `LeadingLaw`, the cost of any brace command `y`, multiplied by `d^(2m)`,
tends to `34992 S^2` as `d -> 0+`, where `m = k + 2`. Squaring the norm limit gives
`3888 * (-3 S)^2 = 34992 S^2`, since `stress (cmd y) = -3 S`. -/
theorem row_sum (k : Nat) (hlead : LeadingLaw e k) (y : Fin 6 -> Real) :
    Tendsto (fun d => d ^ (2 * (k + 2)) * cost (rateMap e k d) (cmd y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (34992 * cmdS y ^ 2)) := by
  have h := cost_limit (eventually_surjective e k) (hlead (cmd y))
  rw [stress_cmd, mul_pow, Real.sq_sqrt (by norm_num), sq_abs] at h
  convert h using 2
  ring

/-- Row 2: for `k >= 1`, under `LeadingLaw` and `S = 0`, the cost multiplied by `d^(2m-2)`
(`m = k + 2`, so the power is `2 (k + 1)`) tends to `3888 F^2` as `d -> 0+`. The lift
`zeroSumLift y` leaves a residual which, divided by `d` and paired with the stress, tends to
`-F`.
`first_cancellation` gives the scaled norm limit `sqrt 3888 * |F|`, and `cost_limit`
squares it. -/
theorem row_first (k : Nat) (hk : 0 < k) (hlead : LeadingLaw e k) (y : Fin 6 -> Real)
    (hS : cmdS y = 0) :
    Tendsto (fun d => d ^ (2 * (k + 1)) * cost (rateMap e k d) (cmd y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (3888 * cmdF y ^ 2)) := by
  have hz0 : baseMap e (e.symm (zeroSumLift y)) = cmd y := by
    show rigidity (frame 0) bars (e (e.symm (zeroSumLift y))) = cmd y
    rw [e.apply_symm_apply]
    exact zeroSumLift_spec y hS
  have h1 := first_cancellation (m := k + 2) (by omega) (eventually_surjective e k) hlead
    (rateMap_split e k) (tangentMap_tendsto e hk (e.symm (zeroSumLift y))) hz0
  have hv : stress (tangentMap e xi0 (e.symm (zeroSumLift y))) = cmdF y := by
    show stress (rigidity (tangentSites xi0) bars (e (e.symm (zeroSumLift y)))) = cmdF y
    rw [e.apply_symm_apply, stress_tangent_zeroSumLift]
    rfl
  have h2 := cost_limit (eventually_surjective e k) h1
  rw [hv, mul_pow, Real.sq_sqrt (by norm_num), sq_abs, show k + 2 - 1 = k + 1 by omega] at h2
  exact h2

/-- Row 3: for `k >= 1`, under `LeadingLaw` and `S = F = 0`, the cost multiplied by
`d^(2m-4) = d^(2k)` tends to `3888 gamma_k^2 Delta^2` as `d -> 0+`, `Delta = (y5 - y4)/2`.
Split `y` into `Delta * probeCmd s` and a remainder `y'` with a static lift. Adding `d` times
the correction lift cancels the first-order residual of the probe. `second_cancellation`
gives `d^(m-2) * minNorm -> sqrt 3888 * gamma_k * |Delta|`, and squaring gives the cost
limit. -/
theorem row_second (k : Nat) (hk : 0 < k) (hlead : LeadingLaw e k) (y : Fin 6 -> Real)
    (hS : cmdS y = 0) (hF : cmdF y = 0) :
    Tendsto (fun d => d ^ (2 * k) * cost (rateMap e k d) (cmd y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (3888 * gammaK k ^ 2 * cmdDelta y ^ 2)) := by
  set D := cmdDelta y with hD
  set y' : Fin 6 -> Real := y - HSMul.hSMul D (probeCmd xi0) with hy'
  -- since F = 0, y2 = -2 s Delta / 3, so subtracting Delta * probeCmd s makes y'2 = 0. The
  -- definition of Delta gives y'4 = y'5. The probe has coordinate sum zero, so S(y') = 0.
  have hy2 : y' 2 = 0 := by
    simp only [hy', hD, cmdDelta, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, probeCmd]
    unfold cmdF at hF
    simp
    linear_combination (-2 / 3) * hF
  have hy45 : y' 4 = y' 5 := by
    simp only [hy', hD, cmdDelta, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, probeCmd]
    simp
    ring
  have hyS : cmdS y' = 0 := by
    unfold cmdS at hS
    simp only [cmdS, hy', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, probeCmd]
    simp
    linear_combination hS
  -- w0 realizes y at d = 0. Adding d w1 cancels the first-order residual, because
  -- R(0) w1 = -T(s) w0
  set w0 : Sites 12 3 := HSMul.hSMul D (probeLift xi0) + staticLift y' with hw0
  set w1 : Sites 12 3 := HSMul.hSMul D (probeLift1 xi0) with hw1
  have hz0 : baseMap e (e.symm w0) = cmd y := by
    show rigidity (frame 0) bars (e (e.symm w0)) = cmd y
    rw [e.apply_symm_apply, hw0, map_add, map_smul, probeLift_spec,
      staticLift_spec y' hy2 hy45 hyS, hy', map_sub, map_smul]
    abel
  have hz1 : baseMap e (e.symm w1) = -(tangentMap e xi0 (e.symm w0)) := by
    show rigidity (frame 0) bars (e (e.symm w1)) =
      -(rigidity (tangentSites xi0) bars (e (e.symm w0)))
    have h := probeLift1_spec xi0
    rw [xi0_sq, sub_self, zero_smul] at h
    rw [e.apply_symm_apply, e.apply_symm_apply, hw1, hw0, map_add, map_smul, map_smul,
      tangent_staticLift, add_zero, eq_neg_iff_add_eq_zero, <- smul_add, h, smul_zero]
  have h1 := second_cancellation (m := k + 2) (by omega) (eventually_surjective e k) hlead
    (rateMap_split e k) (tangentMap_slope e hk (e.symm w0))
    (tangentMap_tendsto e hk (e.symm w1)) hz0 hz1
  -- the static lift contributes zero (`unit_staticLift`). The direction change contributes
  -- -Delta * dirSlope k, and the correction contributes Delta * stress (T(s) (probeLift1 s))
  have hv : stress (HSMul.hSMul (dirSlope k) (rigidity unitSites bars (e (e.symm w0))) +
      tangentMap e xi0 (e.symm w1)) =
      D * (-(dirSlope k) + (-5 * xi0 ^ 2 / 24 - 14 * xi0 / 17 + 75 / 136)) := by
    show stress (HSMul.hSMul (dirSlope k) (rigidity unitSites bars (e (e.symm w0))) +
      rigidity (tangentSites xi0) bars (e (e.symm w1))) = _
    rw [e.apply_symm_apply, e.apply_symm_apply, hw0, hw1]
    simp only [map_add, map_smul, unit_staticLift, add_zero, smul_eq_mul,
      stress_unit_probeLift, stress_tangent_probeLift1]
    ring
  -- the absolute stress pairing is gamma_k * |Delta| (`gammaK_eq`); square the norm limit
  have h2 := cost_limit (eventually_surjective e k) h1
  rw [hv, mul_pow, Real.sq_sqrt (by norm_num), abs_mul, mul_pow, gammaK_eq hk, sq_abs,
    show k + 2 - 2 = k by omega] at h2
  convert h2 using 2
  ring

/-- Row 4: a command with `S = F = Delta = 0` has an exact lift independent of
`d`, so its cost stays bounded for every `d`. No leading law is used. The bound is
`cost <= |e.symm (staticLift y)|^2`, the squared norm of that fixed lift, for every real `d`. -/
theorem row_bounded (k : Nat) (y : Fin 6 -> Real) (hS : cmdS y = 0) (hF : cmdF y = 0)
    (hD : cmdDelta y = 0) (d : Real) :
    cost (rateMap e k d) (cmd y) <= norm (e.symm (staticLift y)) ^ 2 := by
  -- S = F = Delta = 0 give y4 = y5 and y2 = 0, the conditions for `staticLift`
  have h45 : y 4 = y 5 := by unfold cmdDelta at hD; linarith
  have h2 : y 2 = 0 := by
    unfold cmdF at hF
    rw [h45, sub_self, mul_zero, add_zero] at hF
    linarith
  -- the lift is exact for this d: R(d) = R(0) + d T(xi d), the T part kills staticLift
  have hr : rateMap e k d (e.symm (staticLift y)) = cmd y := by
    rw [rateMap_split, LinearMap.add_apply, LinearMap.smul_apply]
    show rigidity (frame 0) bars (e (e.symm (staticLift y))) +
      HSMul.hSMul d (rigidity (tangentSites (direction k 1 d)) bars (e (e.symm (staticLift y)))) =
        cmd y
    rw [e.apply_symm_apply, tangent_staticLift, smul_zero, add_zero, staticLift_spec y h2 h45 hS]
  -- cost = minNorm^2 and 0 <= minNorm <= |lift|, so minNorm^2 <= |lift|^2
  rw [cost_eq_sq (Exists.intro _ hr)]
  nlinarith [minNorm_nonneg (rateMap e k d) (cmd y), minNorm_le hr]

end Connections.SingularControl.Frame
