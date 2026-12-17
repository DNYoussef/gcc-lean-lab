import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Module

/-!
# Singular control regimes: minimum-norm cost near a singular placement (I03)

Source ("the source" below): the project's private notes on sticky-sphere
rigidity (not published). They claim a four-way classification of the
minimum kinematic cost of brace commands near a singular frame, with an
exact symbolic check of the finite algebra. The source defines

  E(d,y) = min { |z|^2 | R(d) z = (0_24, y) }

for the 30 x 36 rate matrix R(d) of CrossMath.Struts.frame with joint 0
moved by (d xi, 2d, d), xi^2 = (90 + 45d + d^k)/(34 + 45d), m = k + 2, and
argues in three steps:
  1. lim d^(2m) G(d)^-1 = 3888 sigma sigma^T  (G = R R^T, sigma the stress of
     R(0), 2 on the first 24 rows and -3 on the last six);
  2. for S = 0 take a lift R0 z0 = r; with R(d) = R0 + d T(xi) the residual
     is -d T(xi) z0, and a bounded extra lift moves the minimum norm by at
     most its own norm, so the leading growth of the residual survives;
  3. on q, solve R0 z1 = -T(s) z0; the residual after the lift z0 + d z1,
     divided by d^2, has stress pairing gamma_k.

## Model formalized here

Velocity space `V`: any real normed space (the source: R^36, Euclidean
norm). Command space `iota -> Real` with `iota` finite (the source: the 30
bar rates). A family `R : Real -> Rate V (iota -> Real)` of linear rate maps.
`minNorm R r` is the infimum of `norm z` over lifts `R z = r`; `cost R r` is
the infimum of `norm z ^ 2`, which is the source's E; `cost_eq_sq` shows
`cost = minNorm ^ 2` for every reachable command.

## What is proved

* `regime` (one scaled-limit statement for the first three rows of the
  source's table): assume the leading rank-one law of step 1 in the form
  `d^m * minNorm (R d) x -> a * |sigma x|` for every command x, and that
  `R d` is onto for small d > 0. If the command splits as
  `r = R d (w d) + d^j * rho d` with `w` bounded, `rho d -> rho0` and
  `j < m`, then `d^(m-j) * minNorm (R d) r -> a * |sigma rho0|`.
  `regime_cost` is the same limit for the source's E:
  `d^(2(m-j)) * cost (R d) r -> a^2 * (sigma rho0)^2`.
  These are limits of scaled infima. They say the cost grows like
  `d^(-2(m-j))` only when the limiting coefficient `a * |sigma rho0|` is
  positive; when it is 0 they say only that the cost is of smaller order.
* `first_cancellation` (step 2, j = 1) and `second_cancellation` (step 3,
  j = 2): for `R d = R0 + d T d`, the lifts `R0 z0 = r`, `R0 z1 = -(T0 z0)`
  produce that splitting; the coefficient is `a * |sigma (T0 z0)|`,
  respectively `a * |sigma (tau1 + T0 z1)|` with `tau1` the first-order
  change of `T d z0`. Again scaled limits, not divergence claims.
* `bounded_regime`: an exact-lift criterion. If a bounded family of exact
  lifts exists, the cost stays bounded. It does not derive such lifts.
* `toy_lead`: the leading-law hypothesis is satisfiable (the family
  `z -> d^m z` from Real to one command, a = 1), so `regime` is not vacuous.

Reading against the source (sigma as above, a^2 = 3888, m = k + 2):
j = 0: coefficient 3888 (sigma r)^2 = 3888 * 9 S^2 = 34992 S^2, with
  leading term 34992 S^2 d^(-2m);
j = 1: coefficient 3888 F^2 (the first residual pairs to -F), leading term
  3888 F^2 d^(-2m+2);
j = 2: coefficient 3888 gamma_k^2 Delta^2, leading term
  3888 gamma_k^2 Delta^2 d^(-2m+4).
Each leading term is claimed only when its coefficient is positive.

## The abstract lemmas do not classify by themselves

The hypotheses here (the leading law plus vanishing stress pairings) do not
force boundedness. Counterexample (from the W2 review):
`R(d)(x, y) = (x, d^3 x + d^4 y)` on `Real^2`, command `(1, 0)`, `m = 4`,
`a = 1`, `sigma` the second coordinate. The leading law holds, both residual
pairings vanish, yet the unique lift is `(1, -1/d)` and its cost diverges.
The source-frame classification therefore needs the frame's own lifts; it
is done in `Connections.SingularControl.Frame`, which instantiates these
lemmas on `CrossMath.Rigidity.rigidity (Observations.Joint.placement k 1 d)
CrossMath.Struts.bars` with explicit lifts checked in Lean.

## What is NOT proved

* Step 1 for the 12-joint frame is the hypothesis `hlead`, which contains
  only the norm limit. `Connections.SingularControl.Leading` proves it for the
  Euclidean norm and `k >= 1` by an explicit lift and a dual vector. The source
  derives the stronger matrix limit from a pinned maximal minor equal to
  1528823808 times the cubic and from rank 29 of R(0); that derivation is not
  done in Lean.
* The constant 3888 is part of that hypothesis (`Leading` finds it as a squared norm). F, gamma_k and the lifts
  are checked in `Connections.SingularControl.Frame`, not in this file.
* In this file the lifts (`R0 z0 = r`, `R0 z1 = -(T0 z0)`) are hypotheses.
-/

noncomputable section

namespace Connections.SingularControl

open Filter Topology

/-- Real-linear rate maps. -/
abbrev Rate (V W : Type*) [AddCommGroup V] [Module Real V] [AddCommGroup W] [Module Real W] :=
  LinearMap (RingHom.id Real) V W

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
  [AddCommGroup W] [Module Real W]

/-- Infimum of the velocity norms that realize the command `r` (0 if none
does). Attainment is not proved for a general normed space. -/
def minNorm (R : Rate V W) (r : W) : Real := sInf (norm '' {z | R z = r})

/-- The source's kinematic cost E: infimum of the squared velocity norms that
realize `r`. Attainment is not proved for a general normed space. -/
def cost (R : Rate V W) (r : W) : Real := sInf ((fun z => norm z ^ 2) '' {z | R z = r})

theorem minNorm_nonneg (R : Rate V W) (r : W) : 0 <= minNorm R r :=
  Real.sInf_nonneg (Set.forall_mem_image.mpr fun z _ => norm_nonneg z)

theorem minNorm_le {R : Rate V W} {r : W} {z : V} (h : R z = r) : minNorm R r <= norm z :=
  csInf_le (Exists.intro 0 (Set.forall_mem_image.mpr fun y _ => norm_nonneg y))
    (Set.mem_image_of_mem norm h)

theorem le_minNorm {R : Rate V W} {r : W} {c : Real} (hne : Exists fun z => R z = r)
    (h : forall z, R z = r -> c <= norm z) : c <= minNorm R r :=
  hne.elim fun z hz =>
    le_csInf (Set.Nonempty.image norm (Exists.intro z hz))
      (Set.forall_mem_image.mpr fun y hy => h y hy)

theorem cost_eq_sq {R : Rate V W} {r : W} (hne : Exists fun z => R z = r) :
    cost R r = minNorm R r ^ 2 := by
  have hb : BddBelow ((fun z => norm z ^ 2) '' {z | R z = r}) :=
    Exists.intro 0 (Set.forall_mem_image.mpr fun y _ => by positivity)
  have hc0 : 0 <= cost R r :=
    Real.sInf_nonneg (Set.forall_mem_image.mpr fun y _ => by positivity)
  apply le_antisymm
  . have hs : Real.sqrt (cost R r) <= minNorm R r := le_minNorm hne fun z hz =>
      Real.sqrt_le_iff.mpr (And.intro (norm_nonneg z)
        (csInf_le hb (Set.mem_image_of_mem (fun z => norm z ^ 2) hz)))
    calc cost R r = Real.sqrt (cost R r) ^ 2 := (Real.sq_sqrt hc0).symm
      _ <= minNorm R r ^ 2 := by nlinarith [Real.sqrt_nonneg (cost R r)]
  . exact hne.elim fun z0 hz0 =>
      le_csInf (Set.Nonempty.image _ (Exists.intro z0 hz0))
        (Set.forall_mem_image.mpr fun y hy => by
          nlinarith [minNorm_nonneg R r, minNorm_le hy])

theorem minNorm_zero (R : Rate V W) : minNorm R 0 = 0 :=
  le_antisymm (by simpa using minNorm_le (R := R) (map_zero R)) (minNorm_nonneg R 0)

section Surjective

variable {R : Rate V W} (hR : Function.Surjective R)
include hR

theorem minNorm_add_le (x y : W) : minNorm R (x + y) <= minNorm R x + minNorm R y := by
  have h : minNorm R (x + y) - minNorm R y <= minNorm R x := le_minNorm (hR x) fun zx hzx => by
    have : minNorm R (x + y) - norm zx <= minNorm R y := le_minNorm (hR y) fun zy hzy => by
      have := (minNorm_le (R := R) (z := zx + zy) (by rw [map_add, hzx, hzy])).trans
        (norm_add_le zx zy)
      linarith
    linarith
  linarith

theorem minNorm_smul_le (c : Real) (x : W) :
    minNorm R (HSMul.hSMul c x) <= |c| * minNorm R x := by
  rcases eq_or_ne c 0 with hc | hc
  . rw [hc, zero_smul, minNorm_zero R, abs_zero, zero_mul]
  . have hpos : 0 < |c| := abs_pos.mpr hc
    have : Inv.inv |c| * minNorm R (HSMul.hSMul c x) <= minNorm R x :=
      le_minNorm (hR x) fun z hz => by
        have h1 : minNorm R (HSMul.hSMul c x) <= |c| * norm z := by
          calc minNorm R (HSMul.hSMul c x) <= norm (HSMul.hSMul c z) :=
                minNorm_le (by rw [map_smul, hz])
            _ = |c| * norm z := by rw [norm_smul, Real.norm_eq_abs]
        calc Inv.inv |c| * minNorm R (HSMul.hSMul c x) <= Inv.inv |c| * (|c| * norm z) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
          _ = norm z := by field_simp
    calc minNorm R (HSMul.hSMul c x) = |c| * (Inv.inv |c| * minNorm R (HSMul.hSMul c x)) := by
          field_simp
      _ <= |c| * minNorm R x := mul_le_mul_of_nonneg_left this hpos.le

theorem minNorm_smul {c : Real} (hc : Not (c = 0)) (x : W) :
    minNorm R (HSMul.hSMul c x) = |c| * minNorm R x := by
  refine le_antisymm (minNorm_smul_le hR c x) ?_
  have h := minNorm_smul_le hR (Inv.inv c) (HSMul.hSMul c x)
  rw [smul_smul, show Inv.inv c * c = 1 by field_simp, one_smul, abs_inv] at h
  have hpos : 0 < |c| := abs_pos.mpr hc
  calc |c| * minNorm R x <= |c| * (Inv.inv |c| * minNorm R (HSMul.hSMul c x)) :=
        mul_le_mul_of_nonneg_left h hpos.le
    _ = minNorm R (HSMul.hSMul c x) := by field_simp

theorem minNorm_neg (x : W) : minNorm R (-x) = minNorm R x := by
  simpa using minNorm_smul hR (c := -1) (by norm_num) x

end Surjective

/-- Subadditive bound through the coordinate commands `Pi.single i 1`. -/
theorem minNorm_le_sum {iota : Type*} [Fintype iota] [DecidableEq iota]
    {R : Rate V (iota -> Real)} (hR : Function.Surjective R) (x : iota -> Real) :
    minNorm R x <= Finset.univ.sum fun i => |x i| * minNorm R (Pi.single i 1) := by
  have hx : x = Finset.univ.sum fun i => HSMul.hSMul (x i) (Pi.single i 1 : iota -> Real) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc minNorm R x
      = minNorm R (Finset.univ.sum fun i => HSMul.hSMul (x i) (Pi.single i 1 : iota -> Real)) := by
        rw [<- hx]
    _ <= Finset.univ.sum fun i => minNorm R (HSMul.hSMul (x i) (Pi.single i 1 : iota -> Real)) :=
        Finset.le_sum_of_subadditive _ (minNorm_zero R).le (minNorm_add_le hR) _ _
    _ <= Finset.univ.sum fun i => |x i| * minNorm R (Pi.single i 1) :=
        Finset.sum_le_sum fun i _ => minNorm_smul_le hR _ _

variable {iota : Type*} [Fintype iota]

/-- A scaled limit for a command that is `j` orders of cancellation deep. If
the leading rank-one law holds with exponent `m` and
`r = R d (w d) + d^j rho d` with `w` bounded, then
`d^(m-j) * minNorm -> a * |sigma rho0|`. The infimum `minNorm` grows like
`d^(-(m-j))` only when that coefficient is positive. -/
theorem regime {R : Real -> Rate V (iota -> Real)} {sigma : Rate (iota -> Real) Real}
    {a : Real} {m j : Nat} (hjm : j < m)
    (hsurj : Filter.Eventually (fun d => Function.Surjective (R d)) (nhdsWithin 0 (Set.Ioi 0)))
    (hlead : forall x, Tendsto (fun d => d ^ m * minNorm (R d) x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (a * |sigma x|)))
    {r : iota -> Real} {w : Real -> V} {C : Real}
    (hw : Filter.Eventually (fun d => norm (w d) <= C) (nhdsWithin 0 (Set.Ioi 0)))
    {rho : Real -> iota -> Real} {rho0 : iota -> Real}
    (hrho : Tendsto rho (nhdsWithin 0 (Set.Ioi 0)) (nhds rho0))
    (hr : Filter.Eventually (fun d => r = R d (w d) + HSMul.hSMul (d ^ j) (rho d))
      (nhdsWithin 0 (Set.Ioi 0))) :
    Tendsto (fun d => d ^ (m - j) * minNorm (R d) r) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (a * |sigma rho0|)) := by
  classical
  have hpos : Filter.Eventually (fun d : Real => 0 < d) (nhdsWithin 0 (Set.Ioi 0)) :=
    self_mem_nhdsWithin
  -- Step A: the leading law holds along the moving command rho d.
  have hA : Tendsto (fun d => d ^ m * minNorm (R d) (rho d)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (a * |sigma rho0|)) := by
    have hg : Tendsto (fun d => Finset.univ.sum fun i =>
        |rho d i - rho0 i| * (d ^ m * minNorm (R d) (Pi.single i 1)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have := tendsto_finset_sum (Finset.univ : Finset iota) fun i _ =>
        ((((continuous_apply i).tendsto rho0).comp hrho).sub_const (rho0 i)).abs.mul
          (hlead (Pi.single i 1))
      simpa using this
    have hdiff : Tendsto (fun d => d ^ m * minNorm (R d) (rho d) - d ^ m * minNorm (R d) rho0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine squeeze_zero_norm' ?_ hg
      filter_upwards [hsurj, hpos] with d hd hd0
      have hdm : 0 <= d ^ m := by positivity
      have h1 := minNorm_le_sum hd (rho d - rho0)
      have h2 := minNorm_add_le hd (rho d - rho0) rho0
      have h3 := minNorm_add_le hd (rho0 - rho d) (rho d)
      rw [show rho0 - rho d = -(rho d - rho0) by abel, minNorm_neg hd] at h3
      simp only [sub_add_cancel, neg_sub] at h2 h3
      have h4 : |minNorm (R d) (rho d) - minNorm (R d) rho0| <= minNorm (R d) (rho d - rho0) :=
        abs_sub_le_iff.mpr (And.intro (by linarith) (by linarith))
      rw [Real.norm_eq_abs, <- mul_sub, abs_mul, abs_of_nonneg hdm]
      calc d ^ m * |minNorm (R d) (rho d) - minNorm (R d) rho0|
          <= d ^ m * Finset.univ.sum fun i =>
              |(rho d - rho0) i| * minNorm (R d) (Pi.single i 1) :=
            mul_le_mul_of_nonneg_left (h4.trans h1) hdm
        _ = _ := by
            rw [Finset.mul_sum]; congr 1; ext i; simp only [Pi.sub_apply]; ring
    simpa using hdiff.add (hlead rho0)
  -- Step B: the bounded lift moves d^(m-j) * minNorm by at most d^(m-j) * C.
  have hC : Tendsto (fun d : Real => d ^ (m - j) * C) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have : Tendsto (fun d : Real => d ^ (m - j)) (nhds 0) (nhds 0) := by
      simpa [zero_pow (Nat.sub_pos_of_lt hjm).ne'] using (continuous_pow (m - j)).tendsto (0:Real)
    simpa using (this.mono_left nhdsWithin_le_nhds).mul_const C
  have hB : Tendsto (fun d => d ^ (m - j) * minNorm (R d) r - d ^ m * minNorm (R d) (rho d))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine squeeze_zero_norm' ?_ hC
    filter_upwards [hsurj, hpos, hw, hr] with d hd hd0 hwd hrd
    have hdj : d ^ (m - j) * d ^ j = d ^ m := by rw [<- pow_add, Nat.sub_add_cancel hjm.le]
    have hs : minNorm (R d) (HSMul.hSMul (d ^ j) (rho d)) = d ^ j * minNorm (R d) (rho d) := by
      rw [minNorm_smul hd (pow_ne_zero _ hd0.ne'), abs_of_pos (pow_pos hd0 _)]
    have hw1 : minNorm (R d) (R d (w d)) <= C := (minNorm_le rfl).trans hwd
    have hw2 : minNorm (R d) (-(R d (w d))) <= C :=
      (minNorm_le (z := -(w d)) (map_neg _ _)).trans (by rwa [norm_neg])
    have u1 := minNorm_add_le hd (R d (w d)) (HSMul.hSMul (d ^ j) (rho d))
    have u2 := minNorm_add_le hd r (-(R d (w d)))
    rw [<- hrd] at u1
    rw [show r + -(R d (w d)) = HSMul.hSMul (d ^ j) (rho d) by rw [hrd]; abel] at u2
    rw [hs] at u1 u2
    have hdm : 0 <= d ^ (m - j) := by positivity
    rw [Real.norm_eq_abs, <- hdj, mul_assoc, <- mul_sub, abs_mul, abs_of_nonneg hdm]
    exact mul_le_mul_of_nonneg_left
      (abs_sub_le_iff.mpr (And.intro (by linarith) (by linarith))) hdm
  simpa using hB.add hA

/-- `regime` for the source's squared cost E. -/
theorem regime_cost {R : Real -> Rate V (iota -> Real)} {sigma : Rate (iota -> Real) Real}
    {a : Real} {m j : Nat} (hjm : j < m)
    (hsurj : Filter.Eventually (fun d => Function.Surjective (R d)) (nhdsWithin 0 (Set.Ioi 0)))
    (hlead : forall x, Tendsto (fun d => d ^ m * minNorm (R d) x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (a * |sigma x|)))
    {r : iota -> Real} {w : Real -> V} {C : Real}
    (hw : Filter.Eventually (fun d => norm (w d) <= C) (nhdsWithin 0 (Set.Ioi 0)))
    {rho : Real -> iota -> Real} {rho0 : iota -> Real}
    (hrho : Tendsto rho (nhdsWithin 0 (Set.Ioi 0)) (nhds rho0))
    (hr : Filter.Eventually (fun d => r = R d (w d) + HSMul.hSMul (d ^ j) (rho d))
      (nhdsWithin 0 (Set.Ioi 0))) :
    Tendsto (fun d => d ^ (2 * (m - j)) * cost (R d) r) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (a ^ 2 * (sigma rho0) ^ 2)) := by
  have h := (regime hjm hsurj hlead hw hrho hr).pow 2
  rw [mul_pow, sq_abs] at h
  refine h.congr' ?_
  filter_upwards [hsurj] with d hd
  rw [cost_eq_sq (hd r), mul_pow, <- pow_mul, mul_comm (m - j) 2]

/-- Step 2 of the source (j = 1): with `R d = R0 + d T d` and a lift
`R0 z0 = r`, the scaled infimum `d^(m-1) * minNorm (R d) r` tends to
`a * |sigma (T0 z0)|`, built from the stress pairing of the first residual.
A positive `a * |sigma (T0 z0)|` gives growth of order `d^(-(m-1))`. A zero
coefficient gives a zero scaled limit. -/
theorem first_cancellation {R : Real -> Rate V (iota -> Real)}
    {sigma : Rate (iota -> Real) Real} {a : Real} {m : Nat} (hm : 1 < m)
    (hsurj : Filter.Eventually (fun d => Function.Surjective (R d)) (nhdsWithin 0 (Set.Ioi 0)))
    (hlead : forall x, Tendsto (fun d => d ^ m * minNorm (R d) x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (a * |sigma x|)))
    {R0 T0 : Rate V (iota -> Real)} {T : Real -> Rate V (iota -> Real)}
    (hR : forall d, R d = R0 + HSMul.hSMul d (T d))
    {z0 : V} (hT : Tendsto (fun d => T d z0) (nhdsWithin 0 (Set.Ioi 0)) (nhds (T0 z0)))
    {r : iota -> Real} (hz0 : R0 z0 = r) :
    Tendsto (fun d => d ^ (m - 1) * minNorm (R d) r) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (a * |sigma (T0 z0)|)) := by
  have h := regime (r := r) (w := fun _ => z0) (C := norm z0) (rho := fun d => -(T d z0)) (j := 1)
    hm hsurj hlead (Eventually.of_forall fun _ => le_rfl) hT.neg
    (Eventually.of_forall fun d => by
      rw [hR, LinearMap.add_apply, LinearMap.smul_apply, hz0]; simp)
  simpa using h

/-- Step 3 of the source (j = 2): lifts `R0 z0 = r` and `R0 z1 = -(T0 z0)`,
first-order change `tau1` of `T d z0`. The scaled infimum
`d^(m-2) * minNorm (R d) r` tends to `a * |sigma (tau1 + T0 z1)|`, where the
absolute stress pairing `|sigma (tau1 + T0 z1)|` is the source's gamma_k
times |Delta|. A positive coefficient gives growth of order `d^(-(m-2))`; a
zero coefficient gives a zero scaled limit. -/
theorem second_cancellation {R : Real -> Rate V (iota -> Real)}
    {sigma : Rate (iota -> Real) Real} {a : Real} {m : Nat} (hm : 2 < m)
    (hsurj : Filter.Eventually (fun d => Function.Surjective (R d)) (nhdsWithin 0 (Set.Ioi 0)))
    (hlead : forall x, Tendsto (fun d => d ^ m * minNorm (R d) x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (a * |sigma x|)))
    {R0 T0 : Rate V (iota -> Real)} {T : Real -> Rate V (iota -> Real)}
    (hR : forall d, R d = R0 + HSMul.hSMul d (T d))
    {z0 z1 : V} {tau1 : iota -> Real}
    (hT1 : Tendsto (fun d => HSMul.hSMul (Inv.inv d) (T d z0 - T0 z0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds tau1))
    (hT : Tendsto (fun d => T d z1) (nhdsWithin 0 (Set.Ioi 0)) (nhds (T0 z1)))
    {r : iota -> Real} (hz0 : R0 z0 = r) (hz1 : R0 z1 = -(T0 z0)) :
    Tendsto (fun d => d ^ (m - 2) * minNorm (R d) r) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (a * |sigma (tau1 + T0 z1)|)) := by
  have hsmall : Filter.Eventually (fun d : Real => 0 < d /\ d < 1) (nhdsWithin 0 (Set.Ioi 0)) :=
    Ioo_mem_nhdsGT one_pos
  have h := regime (r := r) (w := fun d => z0 + HSMul.hSMul d z1) (C := norm z0 + norm z1)
    (rho := fun d => -(HSMul.hSMul (Inv.inv d) (T d z0 - T0 z0) + T d z1)) (j := 2)
    hm hsurj hlead
    (by
      filter_upwards [hsmall] with d hd
      calc norm (z0 + HSMul.hSMul d z1) <= norm z0 + norm (HSMul.hSMul d z1) := norm_add_le _ _
        _ = norm z0 + d * norm z1 := by rw [norm_smul, Real.norm_of_nonneg hd.1.le]
        _ <= norm z0 + norm z1 := by nlinarith [norm_nonneg z1, hd.2])
    (hT1.add hT).neg
    (by
      filter_upwards [hsmall] with d hd
      have hd0 : Not (d = 0) := hd.1.ne'
      have e : HSMul.hSMul (d ^ 2) (HSMul.hSMul (Inv.inv d) (T d z0 - T0 z0)) =
          HSMul.hSMul d (T d z0 - T0 z0) := by
        rw [smul_smul, show d ^ 2 * Inv.inv d = d by field_simp]
      rw [hR, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_add, map_smul, map_smul,
        hz0, hz1]
      simp only [smul_neg, smul_add, e]
      module)
  rwa [map_neg, abs_neg] at h

/-- Exact-lift criterion: if a bounded family of exact lifts exists, the cost
stays bounded. It does not derive such lifts from vanishing pairings (see the
counterexample in the module docstring); for the source frame they are
constructed in `Connections.SingularControl.Frame.row_bounded`. -/
theorem bounded_regime {R : Real -> Rate V W} {r : W} {w : Real -> V} {C : Real}
    (hr : Filter.Eventually (fun d => R d (w d) = r) (nhdsWithin 0 (Set.Ioi 0)))
    (hw : Filter.Eventually (fun d => norm (w d) <= C) (nhdsWithin 0 (Set.Ioi 0))) :
    Filter.Eventually (fun d => cost (R d) r <= C ^ 2) (nhdsWithin 0 (Set.Ioi 0)) := by
  filter_upwards [hr, hw] with d hrd hwd
  rw [cost_eq_sq (Exists.intro _ hrd)]
  nlinarith [minNorm_nonneg (R d) r, (minNorm_le hrd).trans hwd]

/-- The one-dimensional family `z -> d^m z` with one command. -/
def toy (m : Nat) (d : Real) : Rate Real (Fin 1 -> Real) :=
  HSMul.hSMul (d ^ m) (LinearMap.pi fun _ => LinearMap.id)

/-- Non-vacuity of the leading-law hypothesis of `regime`: `toy` satisfies it
with `a = 1` and `sigma` the coordinate functional. -/
theorem toy_lead (m : Nat) (x : Fin 1 -> Real) :
    Tendsto (fun d : Real => d ^ m * minNorm (toy m d) x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 * |(LinearMap.proj 0 : Rate (Fin 1 -> Real) Real) x|)) := by
  have hx : forall z d : Real, toy m d z = x <-> d ^ m * z = x 0 := fun z d => by
    constructor
    . intro h; simpa [toy] using congrFun h 0
    . intro h; ext i; fin_cases i; simpa [toy] using h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  have hdm : 0 < d ^ m := pow_pos hd m
  have hlift : toy m d (x 0 / d ^ m) = x := (hx _ d).mpr (by field_simp)
  have hval : minNorm (toy m d) x = |x 0| / d ^ m := by
    refine le_antisymm ?_ (le_minNorm (Exists.intro _ hlift) fun z hz => ?_)
    . simpa [abs_div, abs_of_pos hdm, abs_of_pos hd] using minNorm_le hlift
    . have hne : Not (d ^ m = 0) := hdm.ne'
      rw [<- (hx z d).mp hz, abs_mul, abs_of_pos hdm, Real.norm_eq_abs]
      exact le_of_eq (by field_simp)
  have hne : Not (d ^ m = 0) := hdm.ne'
  rw [hval, LinearMap.proj_apply, one_mul]
  field_simp

end Connections.SingularControl
