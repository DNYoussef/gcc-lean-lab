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
  0 moved by `(xi d, 2 d, d)`, `xi = Observations.Joint.direction k 1`;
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

`LeadingLaw e k`: for every command `x`,
`d^(k+2) * minNorm (rateMap e k d) x -> sqrt 3888 * |stress x|`.
It follows from the source's step 1 (lim d^(2m) G(d)^-1 = 3888 sigma
sigma^T, G = R R^T) in the Euclidean norm. This file does not prove it;
`leadingLaw_euclidean` in `Connections.SingularControl.Leading` does, for the
Euclidean norm and `k >= 1`.

## What is proved, with no other hypothesis

* `stress_frame`: `stress` annihilates the rate map at `d = 0`.
* `rateMap_surjective`: the rate map is onto for every `d > 0` (from
  `Observations.Joint.branch` and `CrossMath.Rigidity.space_isostatic`).
* `rateMap_split`: `R(d) = R(0) + d T(xi d)` exactly, `T(x)` the rate map
  of the displacement `(x, 2, 1)` of joint 0.
* `hasDerivAt_direction`: `xi` has derivative `dirSlope k` at 0.
* Explicit lifts, checked row by row against the rate matrix:
  `zeroSumLift_spec` (every zero-sum command), `probeLift_spec` and
  `probeLift1_spec` (the second-order representative
  `q = f4 - f5 + (2 s/3) f2`), `staticLift_spec` with `tangent_staticLift`
  (the three bounded directions `f1`, `f3`, `f4 + f5` have lifts annihilated
  by `T(x)` for every `x`, hence exact for every `d`).
* Stress pairings: `stress_tangent_zeroSumLift` (gives `F`),
  `stress_unit_probeLift`, `stress_tangent_probeLift1`, and `gammaK_eq`
  (gives the source's `gamma_1 = 1277 sqrt 85 / 17340` and
  `gamma_k = 21 sqrt 85 / 289` for `k >= 2`).

## The classification (under `LeadingLaw`)

With `S = sum y`, `F = (-3 y2 + s (y4 - y5))/2`, `Delta = (y5 - y4)/2`,
`s = sqrt (45/17)` and `m = k + 2`:

* `row_sum`: `d^(2m) cost -> 34992 S^2` for every command;
* `row_first`: if `S = 0`, `d^(2m-2) cost -> 3888 F^2`;
* `row_second`: if `S = F = 0`, `d^(2m-4) cost -> 3888 gamma_k^2 Delta^2`;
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

def cmdS (y : Fin 6 -> Real) : Real := y 0 + y 1 + y 2 + y 3 + y 4 + y 5

def cmdF (y : Fin 6 -> Real) : Real := (-3 * y 2 + xi0 * (y 4 - y 5)) / 2

def cmdDelta (y : Fin 6 -> Real) : Real := (y 5 - y 4) / 2

/-- The source's `gamma_k`. -/
def gammaK (k : Nat) : Real :=
  if k = 1 then 1277 * Real.sqrt 85 / 17340 else 21 * Real.sqrt 85 / 289

/-- The source's representative `q = f4 - f5 + (2x/3) f2`, `fj = e0 - ej`. -/
def probeCmd (x : Real) : Fin 6 -> Real := ![2 * x / 3, 0, -(2 * x / 3), 0, -1, 1]

theorem xi0_pos : 0 < xi0 := Real.sqrt_pos.mpr (by norm_num)

theorem xi0_sq : xi0 ^ 2 = 45 / 17 := Real.sq_sqrt (by norm_num)

theorem sqrt85 : Real.sqrt 85 = 17 * xi0 / 3 := by
  have h : (85 : Real) = (17 * xi0 / 3) ^ 2 := by
    rw [div_pow, mul_pow, xi0_sq]; norm_num
  rw [h, Real.sqrt_sq (by have := xi0_pos; positivity)]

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

theorem rig_apply (p z : Sites 12 3) (b : Fin 30) :
    rigidity p bars z b = rate p z (bars b).1 (bars b).2 := rfl

/-- The rate matrix is linear in the placement. -/
theorem rigidity_add_smul (p q : Sites 12 3) (c : Real) :
    rigidity (p + HSMul.hSMul c q) bars = rigidity p bars + HSMul.hSMul c (rigidity q bars) := by
  refine LinearMap.ext fun z => funext fun b => ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, rig_apply, rate, Fin.sum_univ_three]
  ring

theorem placement_split (k : Nat) (d : Real) :
    placement k 1 d = frame 0 + HSMul.hSMul d (tangentSites (direction k 1 d)) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [placement, shift, frame, tangentSites] <;> ring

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

theorem rateMap_split (k : Nat) (d : Real) :
    rateMap e k d = baseMap e + HSMul.hSMul d (tangentMap e (direction k 1 d)) := by
  unfold rateMap baseMap tangentMap
  rw [placement_split, rigidity_add_smul, LinearMap.add_comp, LinearMap.smul_comp]

theorem tangentMap_apply (x : Real) (v : V) :
    tangentMap e x v = tangentMap e 0 v + HSMul.hSMul x (rigidity unitSites bars (e v)) := by
  unfold tangentMap
  rw [tangentSites_split x, rigidity_add_smul]
  rfl

theorem rateMap_surjective (k : Nat) {d : Real} (hd : 0 < d) :
    Function.Surjective (rateMap e k d) := by
  have hrig : SpaceRigid (placement k 1 d) bars := (branch k zero_le_one hd).mpr one_pos
  have h := (space_isostatic _ _ hrig (by norm_num)).1
  have htop : LinearMap.range (rigidity (placement k 1 d) bars) = Top.top :=
    Submodule.eq_top_of_finrank_eq (by rw [h]; simp)
  exact (LinearMap.range_eq_top.mp htop).comp e.surjective

theorem eventually_surjective (k : Nat) :
    Filter.Eventually (fun d => Function.Surjective (rateMap e k d)) (nhdsWithin 0 (Set.Ioi 0)) := by
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact rateMap_surjective e k hd

/-- `stress` is the left null vector of `R(0)`. -/
theorem stress_frame (z : Sites 12 3) : stress (rigidity (frame 0) bars z) = 0 := by
  simp only [stress, LinearMap.coe_mk, AddHom.coe_mk, rig_apply, rate, Fin.sum_univ_three]
  simp [frame, bars]
  ring

/-! ## The path direction and its slope -/

/-- `xi'(0)`. For `k = 1` the factor `0 ^ (k - 1)` is 1, for `k >= 2` it is 0. -/
def dirSlope (k : Nat) : Real :=
  ((45 + (k : Real) * 0 ^ (k - 1)) * 34 - 90 * 45) / 34 ^ 2 / (2 * xi0)

theorem direction_zero {k : Nat} (hk : 0 < k) : direction k 1 0 = xi0 := by
  unfold direction xi0
  rw [zero_pow hk.ne']
  norm_num

theorem hasDerivAt_direction {k : Nat} (hk : 0 < k) :
    HasDerivAt (direction k 1) (dirSlope k) 0 := by
  have hn : HasDerivAt (fun d : Real => 90 + 45 * d + 1 * d ^ k)
      (45 * 1 + 1 * ((k : Real) * 0 ^ (k - 1))) 0 :=
    (((hasDerivAt_id' (0 : Real)).const_mul 45).const_add 90).add
      ((hasDerivAt_pow k (0 : Real)).const_mul 1)
  have hd : HasDerivAt (fun d : Real => 34 + 45 * d) (45 * 1) 0 :=
    ((hasDerivAt_id' (0 : Real)).const_mul 45).const_add 34
  have hq := (hn.div hd (by norm_num)).sqrt (by norm_num [Pi.div_apply, zero_pow hk.ne'])
  refine hq.congr_deriv ?_
  simp only [Pi.div_apply, zero_pow hk.ne']
  have h0 : ((90 : Real) + 45 * 0 + 1 * 0) / (34 + 45 * 0) = 45 / 17 := by norm_num
  rw [h0]
  unfold dirSlope xi0
  ring

theorem tangentMap_tendsto {k : Nat} (hk : 0 < k) (v : V) :
    Tendsto (fun d => tangentMap e (direction k 1 d) v) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (tangentMap e xi0 v)) := by
  have h := ((tangent_limit hk 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : Real)))).smul_const
    (rigidity unitSites bars (e v))
  rw [tangentMap_apply e xi0 v]
  exact (tendsto_const_nhds.add h).congr fun d => (tangentMap_apply e (direction k 1 d) v).symm

theorem tangentMap_slope {k : Nat} (hk : 0 < k) (v : V) :
    Tendsto (fun d => HSMul.hSMul (Inv.inv d)
        (tangentMap e (direction k 1 d) v - tangentMap e xi0 v))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (HSMul.hSMul (dirSlope k) (rigidity unitSites bars (e v)))) := by
  have hs := (hasDerivAt_direction hk).tendsto_slope_zero_right
  refine (hs.smul_const (rigidity unitSites bars (e v))).congr fun t => ?_
  rw [zero_add, direction_zero hk, tangentMap_apply e (direction k 1 t) v,
    tangentMap_apply e xi0 v, smul_eq_mul, mul_smul, sub_smul]
  congr 1
  abel

/-! ## Explicit lifts (found with a computer algebra system, checked here row by row) -/

/-- A lift of `y - S(y) e0`; it lifts `y` itself when `S(y) = 0`. -/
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

/-- Lifts of the bounded directions `-y1 f1 - y3 f3 - y4 (f4 + f5)`. -/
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

/-- The defect of `probeLift1` away from `x^2 = 45/17`. -/
def probeDefect : Fin 30 -> Real :=
  ![1/24, 0, 0, 0, -1/8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5/24, 0, 0, 0, -1/8, 0, 0, 0,
    0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 4000000

theorem zeroSumLift_spec (y : Fin 6 -> Real) (hS : cmdS y = 0) :
    rigidity (frame 0) bars (zeroSumLift y) = cmd y := by
  unfold cmdS at hS
  funext b
  simp only [rig_apply]
  fin_cases b <;> simp [rate, Fin.sum_univ_three, frame, bars, zeroSumLift, cmd] <;>
    linarith

theorem stress_tangent_zeroSumLift (x : Real) (y : Fin 6 -> Real) :
    stress (rigidity (tangentSites x) bars (zeroSumLift y)) = (-3 * y 2 + x * (y 4 - y 5)) / 2 := by
  simp only [stress, LinearMap.coe_mk, AddHom.coe_mk, rig_apply, rate, Fin.sum_univ_three]
  simp [tangentSites, bars, zeroSumLift]
  ring

theorem staticLift_spec (y : Fin 6 -> Real) (h2 : y 2 = 0) (h45 : y 4 = y 5)
    (hS : cmdS y = 0) : rigidity (frame 0) bars (staticLift y) = cmd y := by
  unfold cmdS at hS
  funext b
  simp only [rig_apply]
  fin_cases b <;> simp [rate, Fin.sum_univ_three, frame, bars, staticLift, cmd] <;>
    linarith

theorem tangent_staticLift (x : Real) (y : Fin 6 -> Real) :
    rigidity (tangentSites x) bars (staticLift y) = 0 := by
  funext b
  simp only [Pi.zero_apply, rig_apply]
  fin_cases b <;> simp [rate, Fin.sum_univ_three, tangentSites, bars, staticLift] <;>
    ring

theorem unit_staticLift (y : Fin 6 -> Real) : rigidity unitSites bars (staticLift y) = 0 := by
  funext b
  simp only [Pi.zero_apply, rig_apply]
  fin_cases b <;> simp [rate, Fin.sum_univ_three, unitSites, bars, staticLift]

theorem probeLift_spec (x : Real) : rigidity (frame 0) bars (probeLift x) = cmd (probeCmd x) := by
  funext b
  simp only [rig_apply]
  fin_cases b <;> simp [rate, Fin.sum_univ_three, frame, bars, probeLift, cmd,
    probeCmd] <;> ring

theorem probeLift1_spec (x : Real) :
    rigidity (frame 0) bars (probeLift1 x) + rigidity (tangentSites x) bars (probeLift x) =
      HSMul.hSMul (x ^ 2 - 45 / 17) probeDefect := by
  funext b
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rig_apply]
  fin_cases b <;> simp [rate, Fin.sum_univ_three, frame, tangentSites, bars,
    probeLift, probeLift1, probeDefect] <;> ring

theorem stress_unit_probeLift (x : Real) :
    stress (rigidity unitSites bars (probeLift x)) = -1 := by
  simp only [stress, LinearMap.coe_mk, AddHom.coe_mk, rig_apply, rate, Fin.sum_univ_three]
  simp [unitSites, bars, probeLift]
  ring

theorem stress_tangent_probeLift1 (x : Real) :
    stress (rigidity (tangentSites x) bars (probeLift1 x)) =
      -5 * x ^ 2 / 24 - 14 * x / 17 + 75 / 136 := by
  simp only [stress, LinearMap.coe_mk, AddHom.coe_mk, rig_apply, rate, Fin.sum_univ_three]
  simp [tangentSites, bars, probeLift1]
  ring

/-- The second-order stress coefficient: `|-xi'(0) + stress(T(s) z1)| = gamma_k`. -/
theorem gammaK_eq {k : Nat} (hk : 0 < k) :
    |-(dirSlope k) + (-5 * xi0 ^ 2 / 24 - 14 * xi0 / 17 + 75 / 136)| = gammaK k := by
  have hx := xi0_pos
  have hs := xi0_sq
  rcases Nat.lt_or_ge k 2 with h | h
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

theorem cost_limit {R : Real -> Rate V (Fin 30 -> Real)} {r : Fin 30 -> Real} {n : Nat}
    {L : Real}
    (hsurj : Filter.Eventually (fun d => Function.Surjective (R d)) (nhdsWithin 0 (Set.Ioi 0)))
    (h : Tendsto (fun d => d ^ n * minNorm (R d) r) (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) :
    Tendsto (fun d => d ^ (2 * n) * cost (R d) r) (nhdsWithin 0 (Set.Ioi 0)) (nhds (L ^ 2)) := by
  refine (h.pow 2).congr' ?_
  filter_upwards [hsurj] with d hd
  rw [cost_eq_sq (hd r), mul_pow, <- pow_mul, mul_comm n 2]

/-- Row 1: every command, scaled by `d^(2m)`, tends to `34992 S^2`. -/
theorem row_sum (k : Nat) (hlead : LeadingLaw e k) (y : Fin 6 -> Real) :
    Tendsto (fun d => d ^ (2 * (k + 2)) * cost (rateMap e k d) (cmd y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (34992 * cmdS y ^ 2)) := by
  have h := cost_limit (eventually_surjective e k) (hlead (cmd y))
  rw [stress_cmd, mul_pow, Real.sq_sqrt (by norm_num), sq_abs] at h
  convert h using 2
  ring

/-- Row 2: a zero-sum command, scaled by `d^(2m-2)`, tends to `3888 F^2`. -/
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

/-- Row 3: a command with `S = F = 0`, scaled by `d^(2m-4)`, tends to
`3888 gamma_k^2 Delta^2`. -/
theorem row_second (k : Nat) (hk : 0 < k) (hlead : LeadingLaw e k) (y : Fin 6 -> Real)
    (hS : cmdS y = 0) (hF : cmdF y = 0) :
    Tendsto (fun d => d ^ (2 * k) * cost (rateMap e k d) (cmd y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (3888 * gammaK k ^ 2 * cmdDelta y ^ 2)) := by
  set D := cmdDelta y with hD
  set y' : Fin 6 -> Real := y - HSMul.hSMul D (probeCmd xi0) with hy'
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
  have hv : stress (HSMul.hSMul (dirSlope k) (rigidity unitSites bars (e (e.symm w0))) +
      tangentMap e xi0 (e.symm w1)) =
      D * (-(dirSlope k) + (-5 * xi0 ^ 2 / 24 - 14 * xi0 / 17 + 75 / 136)) := by
    show stress (HSMul.hSMul (dirSlope k) (rigidity unitSites bars (e (e.symm w0))) +
      rigidity (tangentSites xi0) bars (e (e.symm w1))) = _
    rw [e.apply_symm_apply, e.apply_symm_apply, hw0, hw1]
    simp only [map_add, map_smul, unit_staticLift, add_zero, smul_eq_mul,
      stress_unit_probeLift, stress_tangent_probeLift1]
    ring
  have h2 := cost_limit (eventually_surjective e k) h1
  rw [hv, mul_pow, Real.sq_sqrt (by norm_num), abs_mul, mul_pow, gammaK_eq hk, sq_abs,
    show k + 2 - 2 = k by omega] at h2
  convert h2 using 2
  ring

/-- Row 4: a command with `S = F = Delta = 0` has an exact lift independent of
`d`, so its cost stays bounded for every `d`. No leading law is used. -/
theorem row_bounded (k : Nat) (y : Fin 6 -> Real) (hS : cmdS y = 0) (hF : cmdF y = 0)
    (hD : cmdDelta y = 0) (d : Real) :
    cost (rateMap e k d) (cmd y) <= norm (e.symm (staticLift y)) ^ 2 := by
  have h45 : y 4 = y 5 := by unfold cmdDelta at hD; linarith
  have h2 : y 2 = 0 := by
    unfold cmdF at hF
    rw [h45, sub_self, mul_zero, add_zero] at hF
    linarith
  have hr : rateMap e k d (e.symm (staticLift y)) = cmd y := by
    rw [rateMap_split, LinearMap.add_apply, LinearMap.smul_apply]
    show rigidity (frame 0) bars (e (e.symm (staticLift y))) +
      HSMul.hSMul d (rigidity (tangentSites (direction k 1 d)) bars (e (e.symm (staticLift y)))) =
        cmd y
    rw [e.apply_symm_apply, tangent_staticLift, smul_zero, add_zero, staticLift_spec y h2 h45 hS]
  rw [cost_eq_sq (Exists.intro _ hr)]
  nlinarith [minNorm_nonneg (rateMap e k d) (cmd y), minNorm_le hr]

end Connections.SingularControl.Frame
