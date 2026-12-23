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

for the 30 x 36 rate matrix of CrossMath.Struts.frame with joint 0 displaced
by (d xi, 2d, d). For k >= 1 and d > 0, use the positive branch
`xi = direction k 1 d = sqrt ((90 + 45d + d^k)/(34 + 45d))`. Write m = k + 2,
r = (0_24, y), R0 = R(0), R(d) = R0 + d T d and T0 for the limit of T d.
In Connections.SingularControl.Frame, S, F, Delta and gamma_k are
`cmdS y`, `cmdF y`, `cmdDelta y` and `gammaK k`. The three steps are as follows.

1. For G = R R^T, the limit of d^(2m) G(d)^-1 is 3888 sigma sigma^T.
   The stress sigma of R(0) has entries 2 on the first 24 rows and -3 on the last six.
2. When S = 0 take a base lift R0 z0 = r. The residual is -d T d z0.
   Adding or removing a bounded lift changes the minimum norm by at most
   the norm of that lift.
3. When S = F = 0, use the lifts in `row_second` satisfying R0 z0 = r and
   R0 z1 = -(T0 z0). After subtracting R(d)(z0 + d z1) from r and dividing
   by d^2 the residual is -((T d z0 - T0 z0) / d + T d z1). The square
   of its limiting stress pairing is gamma_k^2 Delta^2.

## Model formalized here

Velocity space `V`: any real normed space (the source: R^36, Euclidean
norm). Command space `iota -> Real` with `iota` finite (the source: the 30
bar rates). A family `R : Real -> Rate V (iota -> Real)` of linear rate maps.
`minNorm R r` takes the infimum of `norm z` over lifts `R z = r`, and
`cost R r` takes the infimum of their squared norms. For a reachable
command, `cost_eq_sq` gives `cost = minNorm ^ 2`. For the source's onto
Euclidean matrix at d > 0, the least-norm formula below shows that
the infima are attained and `cost` equals the minimum E.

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
  j = 2), for `R d = R0 + d T d` under the leading-law and surjectivity hypotheses:
  `first_cancellation` uses `R0 z0 = r`, `m > 1` and `T d z0 -> T0 z0`; its limit is
  `a * |sigma (T0 z0)|`. `second_cancellation` also assumes `m > 2`, `R0 z1 = -(T0 z0)`,
  `(T d z0 - T0 z0) / d -> tau1` and `T d z1 -> T0 z1`; its limit is
  `a * |sigma (tau1 + T0 z1)|`. Again scaled limits, not divergence claims.
* `bounded_regime`: an exact-lift criterion. If a bounded family of exact
  lifts exists, the cost stays bounded. It does not derive such lifts.
* `toy_lead`: the leading-law hypothesis is satisfiable (the family
  `z -> d^m z` from Real to one command, a = 1), so `regime` is not vacuous.

For the Euclidean brace commands with k >= 1, S is the sum of the six
brace rates. Thus sigma r = -3 S. Each row gives a scaled cost limit.

* j = 0 for all y. The limit of d^(2m) E is 34992 S^2.
* j = 1 requires S = 0. The limit of d^(2m-2) E is 3888 F^2.
* j = 2 requires S = F = 0. The limit of d^(2m-4) E is
  3888 gamma_k^2 Delta^2.

Only a positive limit gives the exact order of growth at that scale.

The fourth case uses an exact lift. If S = F = Delta = 0, then
`Connections.SingularControl.Frame.row_bounded` bounds the cost by the
squared norm of a single lift independent of d. This holds for every
natural k and every real d, without the leading law.

## The abstract lemmas do not classify by themselves

The hypotheses here (the leading law plus vanishing stress pairings) do not
force boundedness. Counterexample (from the W2 review):
`R(d)(x, y) = (x, d^3 x + d^4 y)` on `Real^2`, command `(1, 0)`, `m = 4`,
`a = 1`, `sigma` the second coordinate. For a command `(u, v)` the unique lift is
`(u, (v - d^3 u) / d^4)`, and `d^4` times its norm tends to `|v|`, so the leading law holds. For
`(1, 0)` the trial lift `(1, 0)` leaves the residual `(0, -d^3)`; dividing it by `d` or by `d^2` gives
a vector tending to 0, so both residual pairings vanish. Yet the unique lift is `(1, -1/d)` and its
cost diverges.
For the 12-joint framework, `Connections.SingularControl.Frame` supplies
explicit lifts, the three limits conditional on the leading law, and the
bounded row. `Connections.SingularControl.Leading` proves the leading law
for the Euclidean norm and `k >= 1`. The two modules use the rate map
`CrossMath.Rigidity.rigidity (Observations.Joint.placement k 1 d)
CrossMath.Struts.bars` in velocity coordinates.

## What is NOT proved

* Step 1 for the 12-joint frame is the hypothesis `hlead`, which contains
  only the norm limit. `Connections.SingularControl.Leading` proves it for the
  Euclidean norm and `k >= 1` by an explicit lift and a dual vector. On paper,
  the matrix limit is equivalent in this case. The least-norm formula below
  gives the quadratic form of the scaled inverse, and polarization recovers
  its entries. Lean does not formalize the matrix statement or the private
  notes' derivation from a pinned minor and rank 29 at zero.
* The constant 3888 is part of that hypothesis (`Leading` finds it as a squared norm). F, gamma_k and the lifts
  are checked in `Connections.SingularControl.Frame`, not in this file.
* In this file the lifts (`R0 z0 = r`, `R0 z1 = -(T0 z0)`) are hypotheses.

## Idea of the argument

For a surjective `R`, `minNorm R r` is the distance from the origin to the set of lifts
`{z | R z = r}`. It is a seminorm on commands (and a norm when the kernel of `R` is closed). The
proofs use the infimum directly, so no shortest lift is needed. Three undergraduate facts about it
carry everything.
1. Subadditivity: if `z` lifts `x` and `z'` lifts `y`, then `z + z'` lifts `x + y`, and the triangle
   inequality `|z + z'| <= |z| + |z'|` gives `minNorm (x + y) <= minNorm x + minNorm y`.
2. Homogeneity: scaling lifts of `x` by `c` gives `minNorm (c x) <= |c| minNorm x`. For `c` nonzero,
   scaling lifts of `c x` back by `1/c` gives the reverse bound; for `c = 0` the zero vector
   realizes the zero command.
3. Hence a reverse triangle inequality: `|minNorm x - minNorm y| <= minNorm (x - y)`, and a
   coordinate bound `minNorm x <= sum_i |x_i| minNorm (e_i)` (write `x` in the standard basis).
Proof of `regime`: (A) by fact 3 the leading law, which is assumed for each fixed command, also
holds along a command `rho d` that moves with `d`, because the difference is controlled by the
coordinates of `rho d - rho0`, which tend to 0, times the convergent scaled values at the basis
commands. (B) Adding or subtracting `R d (w d)` changes the infimum by at most `C`, since `w d` and
its negative have norm at most `C`. Homogeneity gives
`minNorm (R d) (d^j rho d) = d^j minNorm (R d) (rho d)`. After scaling by `d^(m-j)` the error tends to
0 and the residual has the limit from step A. `first_cancellation` and `second_cancellation` supply
the splitting by linear algebra and verify the boundedness and convergence hypotheses.

## Known or not, and the route

For an onto real matrix R, the shortest Euclidean lift of x is
`R^T (R R^T)^-1 x`. It is perpendicular to the kernel, so adding any
nonzero kernel vector increases its norm [Boyd2007, slides 8-4 to 8-6].
Its squared norm is `x^T (R R^T)^-1 x`. That explains the link between
the matrix and scalar limits above. Here `regime` starts with the scalar
law in a normed space and handles the cancellation of leading terms.
The least-norm calculation alone gives no such asymptotic law.

References

* [Boyd2007] S. Boyd, EE263, lecture 8, Stanford University, Autumn 2007-08.
  Slides 8-4 to 8-6. https://see.stanford.edu/materials/lsoeldsee263/08-min-norm.pdf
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

/-- `minNorm` is never negative: it is an infimum of norms (and is `0` for the empty set of lifts,
by the convention `sInf empty = 0`). -/
theorem minNorm_nonneg (R : Rate V W) (r : W) : 0 <= minNorm R r :=
  Real.sInf_nonneg (Set.forall_mem_image.mpr fun z _ => norm_nonneg z)

/-- Any actual lift `z` of `r` bounds `minNorm` from above by its norm: a member of a set is at
least its infimum (the set is bounded below by 0). -/
theorem minNorm_le {R : Rate V W} {r : W} {z : V} (h : R z = r) : minNorm R r <= norm z :=
  csInf_le (Exists.intro 0 (Set.forall_mem_image.mpr fun y _ => norm_nonneg y))
    (Set.mem_image_of_mem norm h)

/-- Lower-bound principle: if lifts exist and every lift has norm at least `c`, then `c` is at most
`minNorm`. This is "an infimum is the greatest lower bound". -/
theorem le_minNorm {R : Rate V W} {r : W} {c : Real} (hne : Exists fun z => R z = r)
    (h : forall z, R z = r -> c <= norm z) : c <= minNorm R r :=
  hne.elim fun z hz =>
    le_csInf (Set.Nonempty.image norm (Exists.intro z hz))
      (Set.forall_mem_image.mpr fun y hy => h y hy)

/-- If some lift exists, `cost = minNorm^2`: the infimum of the squared lift norms is the square of
the infimum of the lift norms, because squaring and taking the nonnegative square root preserve
order and undo one another; the two bounds in the proof do not assume either infimum is
attained. Needed to pass between the
norm statements (`regime`) and the source's squared cost E (`regime_cost`). -/
theorem cost_eq_sq {R : Rate V W} {r : W} (hne : Exists fun z => R z = r) :
    cost R r = minNorm R r ^ 2 := by
  have hb : BddBelow ((fun z => norm z ^ 2) '' {z | R z = r}) :=
    Exists.intro 0 (Set.forall_mem_image.mpr fun y _ => by positivity)
  have hc0 : 0 <= cost R r :=
    Real.sInf_nonneg (Set.forall_mem_image.mpr fun y _ => by positivity)
  apply le_antisymm
  -- cost <= minNorm^2: sqrt(cost) is below every lift norm (since cost <= norm z ^ 2), hence
  -- below minNorm; squaring the inequality 0 <= sqrt(cost) <= minNorm gives the claim.
  . have hs : Real.sqrt (cost R r) <= minNorm R r := le_minNorm hne fun z hz =>
      Real.sqrt_le_iff.mpr (And.intro (norm_nonneg z)
        (csInf_le hb (Set.mem_image_of_mem (fun z => norm z ^ 2) hz)))
    calc cost R r = Real.sqrt (cost R r) ^ 2 := (Real.sq_sqrt hc0).symm
      _ <= minNorm R r ^ 2 := by nlinarith [Real.sqrt_nonneg (cost R r)]
  -- minNorm^2 <= cost: for every lift y we have 0 <= minNorm <= norm y, so minNorm^2 <= norm y ^ 2;
  -- thus minNorm^2 is a lower bound of the set whose infimum is cost.
  . exact hne.elim fun z0 hz0 =>
      le_csInf (Set.Nonempty.image _ (Exists.intro z0 hz0))
        (Set.forall_mem_image.mpr fun y hy => by
          nlinarith [minNorm_nonneg R r, minNorm_le hy])

/-- The zero command costs nothing: `z = 0` is a lift of `0`, so `minNorm R 0 <= 0`, and
`minNorm` is nonnegative. -/
theorem minNorm_zero (R : Rate V W) : minNorm R 0 = 0 :=
  le_antisymm (by simpa using minNorm_le (R := R) (map_zero R)) (minNorm_nonneg R 0)

section Surjective

variable {R : Rate V W} (hR : Function.Surjective R)
include hR

/-- Subadditivity of `minNorm` when `R` is onto: lifts add, and the triangle inequality bounds the
norm of the sum of two lifts by the sum of their norms; take infima. -/
theorem minNorm_add_le (x y : W) : minNorm R (x + y) <= minNorm R x + minNorm R y := by
  -- Fix a lift zx of x. For every lift zy of y, zx + zy lifts x + y, so
  -- minNorm (x+y) <= |zx| + |zy| (triangle inequality); hence minNorm (x+y) - |zx| <= minNorm y.
  -- Then minNorm (x+y) - minNorm y is below every |zx|, so it is at most minNorm x.
  have h : minNorm R (x + y) - minNorm R y <= minNorm R x := le_minNorm (hR x) fun zx hzx => by
    have : minNorm R (x + y) - norm zx <= minNorm R y := le_minNorm (hR y) fun zy hzy => by
      have := (minNorm_le (R := R) (z := zx + zy) (by rw [map_add, hzx, hzy])).trans
        (norm_add_le zx zy)
      linarith
    linarith
  linarith

/-- Scaling lifts of `x` by `c` gives `minNorm (c x) <= |c| minNorm x`, since the norm of each lift
scales by `|c|` (homogeneity of the norm). The zero command handles `c = 0`. -/
theorem minNorm_smul_le (c : Real) (x : W) :
    minNorm R (HSMul.hSMul c x) <= |c| * minNorm R x := by
  rcases eq_or_ne c 0 with hc | hc
  . rw [hc, zero_smul, minNorm_zero R, abs_zero, zero_mul]
  -- For c nonzero: |c|^-1 minNorm (c x) is a lower bound for the norms of all lifts z of x,
  -- because minNorm (c x) <= |c z| = |c| |z|; so it is at most minNorm x. Multiply back by |c|.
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

/-- Exact homogeneity for `c` nonzero: the upper bound `minNorm_smul_le` for `c` and the same bound
for `c^-1` applied to the command `c x` give the two inequalities. -/
theorem minNorm_smul {c : Real} (hc : Not (c = 0)) (x : W) :
    minNorm R (HSMul.hSMul c x) = |c| * minNorm R x := by
  refine le_antisymm (minNorm_smul_le hR c x) ?_
  -- Reverse inequality: apply the upper bound with c^-1 to the command c x, which returns x.
  have h := minNorm_smul_le hR (Inv.inv c) (HSMul.hSMul c x)
  rw [smul_smul, show Inv.inv c * c = 1 by field_simp, one_smul, abs_inv] at h
  have hpos : 0 < |c| := abs_pos.mpr hc
  calc |c| * minNorm R x <= |c| * (Inv.inv |c| * minNorm R (HSMul.hSMul c x)) :=
        mul_le_mul_of_nonneg_left h hpos.le
    _ = minNorm R (HSMul.hSMul c x) := by field_simp

/-- Negating a command preserves the infimum of the lift norms (`minNorm_smul` with `c = -1`). -/
theorem minNorm_neg (x : W) : minNorm R (-x) = minNorm R x := by
  simpa using minNorm_smul hR (c := -1) (by norm_num) x

end Surjective

/-- If `R` is onto, each coordinate command `e_i = Pi.single i 1` has a
lift. Expanding `x` in these commands and using subadditivity and homogeneity
bounds `minNorm R x` by `sum_i |x_i| minNorm R e_i`. This allows the leading
law for fixed commands to extend to commands that vary with `d`. -/
theorem minNorm_le_sum {iota : Type*} [Fintype iota] [DecidableEq iota]
    {R : Rate V (iota -> Real)} (hR : Function.Surjective R) (x : iota -> Real) :
    minNorm R x <= Finset.univ.sum fun i => |x i| * minNorm R (Pi.single i 1) := by
  have hx : x = Finset.univ.sum fun i => HSMul.hSMul (x i) (Pi.single i 1 : iota -> Real) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  -- Then subadditivity over the finite sum, and homogeneity termwise.
  calc minNorm R x
      = minNorm R (Finset.univ.sum fun i => HSMul.hSMul (x i) (Pi.single i 1 : iota -> Real)) := by
        rw [<- hx]
    _ <= Finset.univ.sum fun i => minNorm R (HSMul.hSMul (x i) (Pi.single i 1 : iota -> Real)) :=
        Finset.le_sum_of_subadditive _ (minNorm_zero R).le (minNorm_add_le hR) _ _
    _ <= Finset.univ.sum fun i => |x i| * minNorm R (Pi.single i 1) :=
        Finset.sum_le_sum fun i _ => minNorm_smul_le hR _ _

variable {iota : Type*} [Fintype iota]

/-- A scaled limit for a command that is `j` orders of cancellation deep. Assume
`j < m`, `R d` is onto for all small positive `d`, and the leading law holds for every fixed
command with exponent `m`. If `r = R d (w d) + d^j rho d` for those `d`, with `w` bounded and
`rho d -> rho0`, then `d^(m-j) * minNorm (R d) r -> a * |sigma rho0|`. The infimum `minNorm` grows
like `d^(-(m-j))` only when that coefficient is positive. -/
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
  -- The limit is taken as positive d tends to zero; this is the filter we use.
  have hpos : Filter.Eventually (fun d : Real => 0 < d) (nhdsWithin 0 (Set.Ioi 0)) :=
    self_mem_nhdsWithin
  -- Step A: the leading law holds along the moving command rho d. Strategy: show
  -- d^m |minNorm (rho d) - minNorm rho0| is squeezed to 0 by
  -- sum_i |rho d i - rho0 i| * (d^m minNorm e_i), each summand being (something tending to 0)
  -- times (something convergent).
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
      -- Reverse triangle inequality for minNorm (h2, h3, h4), then the coordinate bound (h1).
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
  -- Step B: the bounded lift moves d^(m-j) * minNorm by at most d^(m-j) * C. Strategy: since
  -- m - j > 0, d^(m-j) * C -> 0 (continuity of a positive power at 0), and we squeeze.
  have hC : Tendsto (fun d : Real => d ^ (m - j) * C) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have : Tendsto (fun d : Real => d ^ (m - j)) (nhds 0) (nhds 0) := by
      simpa [zero_pow (Nat.sub_pos_of_lt hjm).ne'] using (continuous_pow (m - j)).tendsto (0:Real)
    simpa using (this.mono_left nhdsWithin_le_nhds).mul_const C
  have hB : Tendsto (fun d => d ^ (m - j) * minNorm (R d) r - d ^ m * minNorm (R d) (rho d))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine squeeze_zero_norm' ?_ hC
    filter_upwards [hsurj, hpos, hw, hr] with d hd hd0 hwd hrd
    -- The vectors w d and -(w d) lift the two signs of the trial command R d (w d), and both have
    -- norm at most C (hw1, hw2). Add the trial command to the residual for one bound (u1), subtract it
    -- from r for the other (u2). Homogeneity gives the residual's minNorm as d^j minNorm (rho d) (hs).
    -- Multiply the error bound by d^(m-j), using d^(m-j) d^j = d^m.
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
  -- Sum the two steps: (d^(m-j) minNorm r - d^m minNorm rho) + d^m minNorm rho -> 0 + a |sigma rho0|.
  simpa using hB.add hA

/-- `regime` for the source's squared cost E: with the same hypotheses,
`d^(2(m-j)) * cost (R d) r -> a^2 * (sigma rho0)^2`. It is the square of the limit in `regime`,
using `cost = minNorm^2` (`cost_eq_sq`) for the small `d` where `R d` is onto. -/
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
  -- Square the limit of `regime`: (a |sigma rho0|)^2 = a^2 (sigma rho0)^2 since |t|^2 = t^2.
  have h := (regime hjm hsurj hlead hw hrho hr).pow 2
  rw [mul_pow, sq_abs] at h
  -- Eventually the squared scaled minNorm equals d^(2(m-j)) * cost, by cost_eq_sq.
  refine h.congr' ?_
  filter_upwards [hsurj] with d hd
  rw [cost_eq_sq (hd r), mul_pow, <- pow_mul, mul_comm (m - j) 2]

/-- Step 2 of the source (j = 1). Assume the leading law, surjectivity for small positive `d`, and
`m > 1`. If `R d = R0 + d T d`, `R0 z0 = r` and `T d z0 -> T0 z0`, then
`d^(m-1) * minNorm (R d) r -> a * |sigma (T0 z0)|` as `d` tends to zero from above; the limit is
built from the stress pairing of the first residual.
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
  -- Apply `regime` with j = 1, the constant lift w = z0 and rho d = -(T d z0): indeed
  -- R d z0 + d * (-(T d z0)) = R0 z0 = r, since R d = R0 + d T d. Then rho0 = -(T0 z0), and
  -- |sigma (-(T0 z0))| = |sigma (T0 z0)|.
  have h := regime (r := r) (w := fun _ => z0) (C := norm z0) (rho := fun d => -(T d z0)) (j := 1)
    hm hsurj hlead (Eventually.of_forall fun _ => le_rfl) hT.neg
    (Eventually.of_forall fun d => by
      rw [hR, LinearMap.add_apply, LinearMap.smul_apply, hz0]; simp)
  simpa using h

/-- Step 3 of the source (j = 2). Assume the leading law, surjectivity for small positive `d`, and
`m > 2`. Let `R d = R0 + d T d`, `R0 z0 = r` and `R0 z1 = -(T0 z0)`, and assume that
`(T d z0 - T0 z0) / d -> tau1` and `T d z1 -> T0 z1` as `d` tends to zero from above. Then
`d^(m-2) * minNorm (R d) r -> a * |sigma (tau1 + T0 z1)|`, where the
coefficient is determined by the absolute stress pairing `|sigma (tau1 + T0 z1)|` of the second
residual; evaluating it for the source frame is a separate calculation (done in `Frame`).
A positive coefficient gives growth of order `d^(-(m-2))`; a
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
  -- For 0 < d < 1 the trial vector z0 + d z1 has norm at most |z0| + |z1|.
  have hsmall : Filter.Eventually (fun d : Real => 0 < d /\ d < 1) (nhdsWithin 0 (Set.Ioi 0)) :=
    Ioo_mem_nhdsGT one_pos
  -- Apply `regime` with j = 2, w d = z0 + d z1 and rho d = -(d^-1 (T d z0 - T0 z0) + T d z1).
  -- The bound on w is the triangle inequality; rho tends to -(tau1 + T0 z1) by hT1 and hT.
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
      -- The splitting r = R d (w d) + d^2 rho d, checked as a linear identity. Expand
      -- R d (z0 + d z1) = r + d T d z0 + d (-(T0 z0)) + d^2 T d z1 using hz0, hz1; then
      -- The expansion leaves r + d (T d z0 - T0 z0) + d^2 T d z1 (note d^2 * d^-1 = d), and
      -- d^2 * rho d contributes the negatives of both extra terms; `module` checks the cancellation.
      have hd0 : Not (d = 0) := hd.1.ne'
      have e : HSMul.hSMul (d ^ 2) (HSMul.hSMul (Inv.inv d) (T d z0 - T0 z0)) =
          HSMul.hSMul d (T d z0 - T0 z0) := by
        rw [smul_smul, show d ^ 2 * Inv.inv d = d by field_simp]
      rw [hR, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_add, map_smul, map_smul,
        hz0, hz1]
      simp only [smul_neg, smul_add, e]
      module)
  -- sigma (-v) = -(sigma v) and |-t| = |t|, so the limit has the stated form.
  rwa [map_neg, abs_neg] at h

/-- Exact-lift criterion: if a bounded family of exact lifts exists, the cost
stays bounded. It does not derive such lifts from vanishing pairings (see the
counterexample in the module docstring); for the source frame they are
constructed in `Connections.SingularControl.Frame.row_bounded`. -/
theorem bounded_regime {R : Real -> Rate V W} {r : W} {w : Real -> V} {C : Real}
    (hr : Filter.Eventually (fun d => R d (w d) = r) (nhdsWithin 0 (Set.Ioi 0)))
    (hw : Filter.Eventually (fun d => norm (w d) <= C) (nhdsWithin 0 (Set.Ioi 0))) :
    Filter.Eventually (fun d => cost (R d) r <= C ^ 2) (nhdsWithin 0 (Set.Ioi 0)) := by
  -- The exact lift w d has norm at most C, so minNorm <= C; square it (both sides nonnegative).
  filter_upwards [hr, hw] with d hrd hwd
  rw [cost_eq_sq (Exists.intro _ hrd)]
  nlinarith [minNorm_nonneg (R d) r, (minNorm_le hrd).trans hwd]

/-- The one-dimensional family `z -> d^m z` has one command coordinate. For `m > 0` its rank drops
at zero, and `toy_lead` gives the scaled minimum-norm limit with exponent `m`. -/
def toy (m : Nat) (d : Real) : Rate Real (Fin 1 -> Real) :=
  HSMul.hSMul (d ^ m) (LinearMap.pi fun _ => LinearMap.id)

/-- Non-vacuity of the leading-law hypothesis of `regime`: `toy` satisfies it
with `a = 1` and `sigma` the coordinate functional. -/
theorem toy_lead (m : Nat) (x : Fin 1 -> Real) :
    Tendsto (fun d : Real => d ^ m * minNorm (toy m d) x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 * |(LinearMap.proj 0 : Rate (Fin 1 -> Real) Real) x|)) := by
  -- Lifting through toy m d means solving d^m z = x 0.
  have hx : forall z d : Real, toy m d z = x <-> d ^ m * z = x 0 := fun z d => by
    constructor
    . intro h; simpa [toy] using congrFun h 0
    . intro h; ext i; fin_cases i; simpa [toy] using h
  -- For d > 0 the unique lift is z = x 0 / d^m, so minNorm = |x 0| / d^m and d^m * minNorm = |x 0|
  -- is the same value for every d > 0, so it is also the right-hand limit.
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
