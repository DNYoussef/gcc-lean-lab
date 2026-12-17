import GrossmanKatz.Scales
import Synergetics.GyroSpace
import Connections.Generated

/-!
# Rapidity: one chart in three libraries

The exact chart of `y' = 1 - y ^ 2` on `-1 < y < 1` is the rapidity. It appears as
Mathlib's `artanh`, as the rapidity `Synergetics.Gyro.rapid` of the gyrovector part,
and (doubled) as the inverse of the GK sigmoidal scale. This file proves that the
first two agree and the third is twice their common value, that GK sigmoidal addition is Moebius
gyroaddition along any diameter
of the disk, and that the flow of `y' = 1 - y ^ 2` is gyroaddition of the point at
rapidity equal to the elapsed time.

What is proved, in plain words. Rapidity is `artanh x = (1/2) log ((1 + x) / (1 - x))`
for signed velocities `|x| < 1` (units with light speed one). Facts: (1) the gyrovector rapidity `rapid`
is `artanh` on the open interval; (2) the inverse of the GK sigmoidal scale, which sends a
velocity `x` to `log ((1 + x) / (1 - x))`, is twice the rapidity; (3) `rapid` is an exact chart
for `y' = 1 - y^2` (and the sigmoidal inverse for `y' = (1 - y^2) / 2`); (4) every global
solution of `y' = (1 - y^2) / 2` in `(-1, 1)` is `sigmoidal (t + c)`; (5) placing a velocity `x`
on a diameter of the unit disk with unit direction `u`, GK sigmoidal addition of velocities
corresponds to Moebius gyroaddition of the points; (6) a solution of `y' = 1 - y^2` on
`[s, t]` that stays in `(-1, 1)` satisfies `y t = (y s + tanh (t - s)) / (1 + y s * tanh (t - s))`.

Idea of the argument. The chart is the antiderivative of `1 / (1 - y^2)`, and the one
log-ratio derivative `hasDerivAt_logRatio` gives all three versions up to the factors 1/2
and 2. Unit-speed rapidity then turns the flow into addition: rapidity moves by `t - s`, and
`tanh` of a sum is given by the addition formula for `tanh` (the relativistic velocity law).
On a diameter with unit direction `u`, the points are `u * x` with `-1 < x < 1`, and
the disk addition formula sends `u * x` and `u * y` to `u * (x + y) / (1 + x * y)`: the
numerator is `u * (x + y)`, and `conj (u * x) * (u * y) = x * y` because `conj u * u = 1`. Taking
`x = tanh r` and `y = tanh s` makes this `u * tanh (r + s)` by the addition formula for `tanh`.

Published formulas for rapidity and disk addition. Rapidity as `artanh (v / c)` and the fact that it adds
under velocity composition, with `tanh` of a sum giving the relativistic velocity formula, are
standard ([WikiRapidity2026], lead and the section on velocity addition; [Lawson2022],
Sect. 4.1, Eq. (4.22) and Problem 4.4, where `c tanh` is the isomorphism from `(R, +)` to
the signed velocities in `(-c, c)` with the velocity-addition law; the problem asks the reader to prove
this). The page
[WikiGyrovector2026] (Sect. 2.3 and
2.4) gives Moebius addition on the disk and says Moebius and Einstein addition agree on
parallel vectors. So (1), the `tanh` addition law used in (6), and the idea behind (5) are known in
substance. We did not find (2) to (4), (5) in this exact form, or (6), the flow of
`y' = 1 - y^2`, tying `artanh` to the GK sigmoidal scale and to the ODE, stated in the
sources consulted. Our route to the flow formula is: chart
increment equals elapsed time, then undo `artanh` with `tanh`, then add. We read no
published proof of that chain, so its comparison is open.

References.

* [WikiRapidity2026] Wikipedia contributors, "Rapidity", Wikipedia, page read 2026-12-17
  (no identifier). Lead: rapidity is `artanh (v / c)`; section on velocity addition: rapidities
  add and `tanh` of a sum gives the velocity law.
* [Lawson2022] Jimmie Lawson, "Special Relativity, Einstein Velocity Addition, and
  Gyrogroups: An Introduction", arXiv:2202.08204, 2022. Sect. 4.1 (one-dimensional addition,
  Eq. 4.22) and Problem 4.4 (section read).
* [WikiGyrovector2026] Wikipedia contributors, "Gyrovector space", Wikipedia, page read
  2026-12-17 (no identifier). Sect. 2.3: Moebius addition on the disk; Sect. 2.4: Moebius and
  Einstein agree on parallel vectors.
-/

noncomputable section

namespace Connections

/-- The gyrovector rapidity is `artanh` on `-1 < x < 1`: both are `(1/2) log ((1 + x) /
(1 - x))`, using Mathlib's half-log formula at these interior points, where the ratio is positive and
finite. -/
theorem rapid_eq_artanh {x : Real} (h1 : -1 < x) (h2 : x < 1) :
    Synergetics.Gyro.rapid x = Real.artanh x := by
  rw [Synergetics.Gyro.rapid, Real.artanh_eq_half_log (Set.mem_Icc.mpr (And.intro h1.le h2.le))]
  ring

/-- The inverse of the GK sigmoidal scale is twice the rapidity: it is `log ((1 + x) / (1 -
x))`, and rapidity is half of that. -/
theorem sigmoidal_symm_eq (x : GK.SigmoidRealm) :
    GK.sigmoidal.symm x = 2 * Synergetics.Gyro.rapid x.val := by
  rw [GK.sigmoidal_symm, Synergetics.Gyro.rapid]
  ring

/-- The gyrovector rapidity is an exact chart for `y' = 1 - y ^ 2` on `-1 < y < 1`: its
derivative is half of the log-ratio derivative `2 / (1 - y ^ 2)`, which is `1 / (1 - y ^ 2)`. -/
theorem isExactChart_rapid :
    IsExactChart (fun y => 1 - y ^ 2) Synergetics.Gyro.rapid (fun y => -1 < y /\ y < 1) where
  ne_zero := isExactChart_artanh.ne_zero
  hasDerivAt x hx := by
    -- `rapid` is the log ratio divided by two, so its derivative is `2 / (1 - x^2) / 2`.
    have e : HasDerivAt Synergetics.Gyro.rapid (2 / (1 - x ^ 2) / 2) x :=
      (hasDerivAt_logRatio hx.1 hx.2).div_const 2
    apply e.congr_deriv
    -- `1 - x^2` is nonzero for `|x| < 1`, so `2 / q / 2 = 1 / q` after clearing `q`.
    have hq : Ne (1 - x ^ 2) 0 := by nlinarith [hx.1, hx.2]
    show 2 / (1 - x ^ 2) / 2 = 1 / (1 - x ^ 2)
    field_simp

/-- On `-1 < y < 1`, the inverse of the GK sigmoidal scale is an exact chart for
`y' = (1 - y ^ 2) / 2`: the
log ratio has derivative `2 / (1 - y ^ 2) = 1 / ((1 - y ^ 2) / 2)`. -/
theorem isExactChart_sigmoidal :
    IsExactChart (fun y => (1 - y ^ 2) / 2) (fun y => Real.log ((1 + y) / (1 - y)))
      (fun y => -1 < y /\ y < 1) where
  ne_zero x hx := by
    have hq : Ne (1 - x ^ 2) 0 := by nlinarith [hx.1, hx.2]
    show Ne ((1 - x ^ 2) / 2) 0
    exact div_ne_zero hq two_ne_zero
  hasDerivAt x hx := by
    apply (hasDerivAt_logRatio hx.1 hx.2).congr_deriv
    -- Both derivative values are `2 / (1 - x^2)`; `field_simp` checks it for nonzero `1 - x^2`.
    have hq : Ne (1 - x ^ 2) 0 := by nlinarith [hx.1, hx.2]
    show 2 / (1 - x ^ 2) = 1 / ((1 - x ^ 2) / 2)
    field_simp

/-- Every global solution of `y' = (1 - y ^ 2) / 2` in `(-1, 1)` is uniform in the
GK sigmoidal scale: `y t = sigmoidal (t + c)`. The solution must have a real derivative
`(1 - y ^ 2) / 2` at every real time and takes values in the open interval, which
the realm type guarantees. -/
theorem sigmoidal_flow {y : Real -> GK.SigmoidRealm}
    (hy : forall t, HasDerivAt (fun s => (y s).val) ((1 - (y t).val ^ 2) / 2) t) :
    exists c : Real, y = GK.uniform GK.classical GK.sigmoidal 1 c :=
  eq_uniform_of_isExactChart isExactChart_sigmoidal GK.sigmoidal Subtype.val (fun _ => rfl)
    (fun t => And.intro (y t).property.1 (y t).property.2) hy

/-- The point `u x` on the diameter of the unit disk with unit heading `u`. -/
def toDisk (u : Synergetics.Gyro.Heading) (x : GK.SigmoidRealm) : Synergetics.Gyro.Disk :=
  Subtype.mk (u.1 * (x.val : Complex)) (by
    rw [Complex.normSq_mul, u.2, one_mul, Complex.normSq_ofReal, <- pow_two]
    exact (sq_lt_one_iff_abs_lt_one _).mpr (abs_lt.mpr (And.intro x.property.1 x.property.2)))

/-- The point with signed velocity `x` on the diameter oriented by `u` is the point with
rapidity `rapid x` on that diameter, since `tanh (rapid x) = x`. -/
theorem toDisk_eq_line (u : Synergetics.Gyro.Heading) (x : GK.SigmoidRealm) :
    toDisk u x = Synergetics.Gyro.line u (Synergetics.Gyro.rapid x.val) := by
  apply Subtype.ext
  simp only [toDisk, Synergetics.Gyro.line]
  -- Both points are `u` times a real number; the real numbers agree because
  -- `tanh (rapid x) = x` for `|x| < 1`.
  rw [Synergetics.Gyro.tanh_rapid (abs_lt.mpr (And.intro x.property.1 x.property.2))]

/-- GK sigmoidal addition is Moebius gyroaddition along every diameter of the disk: placing
`x`, `y` and their sigmoidal sum on the diameter with heading `u` sends the sigmoidal sum
to the gyrosum of the images of `x` and `y`. The reason is that sigmoidal addition adds the
doubled rapidities, and rapidity adds along a diameter. -/
theorem toDisk_add (u : Synergetics.Gyro.Heading) (x y : GK.SigmoidRealm) :
    toDisk u (GK.add GK.sigmoidal x y) = Synergetics.Gyro.add (toDisk u x) (toDisk u y) := by
  have k : GK.sigmoidal.symm (GK.add GK.sigmoidal x y) =
      GK.sigmoidal.symm x + GK.sigmoidal.symm y := by
    rw [GK.add, Equiv.symm_apply_apply]
  -- The inverse scale doubles rapidity, so halving the decoded addition identity shows that
  -- the rapidity of the sigmoidal sum is the sum of the rapidities.
  rw [sigmoidal_symm_eq, sigmoidal_symm_eq, sigmoidal_symm_eq] at k
  -- Write each point as `line u (rapidity)`; then `line_add` says gyroaddition of two such
  -- points adds the rapidities. By congruence it suffices to equate the two rapidity
  -- arguments, which follows by dividing `k` by two.
  rw [toDisk_eq_line, toDisk_eq_line, toDisk_eq_line, <- Synergetics.Gyro.line_add]
  congr 1
  linarith

/-- The flow of `y' = 1 - y ^ 2` in `(-1, 1)`, in closed form:
`y t = (y s + tanh (t - s)) / (1 + y s tanh (t - s))`. The solution must stay in `(-1, 1)`
on `[s, t]` and solve the equation there. -/
theorem rapidity_flow {y : Real -> Real} {s t : Real} (hst : s <= t)
    (hy : forall r, s <= r -> r <= t -> (-1 < y r /\ y r < 1) /\ HasDerivAt y (1 - y r ^ 2) r) :
    y t = (y s + Real.tanh (t - s)) / (1 + y s * Real.tanh (t - s)) := by
  -- The rapidity advances by exactly the elapsed time `t - s` (exact chart property).
  have k := isExactChart_rapid.sub_eq hst hy
  have hs := (hy s le_rfl hst).1
  have ht := (hy t hst le_rfl).1
  -- Write `y t` and `y s` as `tanh` of their rapidities, replace the new rapidity by the old
  -- one plus `t - s`, and apply the `tanh` addition formula.
  rw [<- Synergetics.Gyro.tanh_rapid (abs_lt.mpr ht),
    <- Synergetics.Gyro.tanh_rapid (abs_lt.mpr hs),
    show Synergetics.Gyro.rapid (y t) = Synergetics.Gyro.rapid (y s) + (t - s) by linarith,
    Synergetics.Gyro.tanh_sum]

/-- The same flow on a diameter of the disk: the state at time `t` is the state at
time `s` gyro-added to the point at rapidity `t - s`. Same hypotheses as `rapidity_flow`.
The rapidity increment is `t - s`, and gyroaddition on a diameter adds rapidities. -/
theorem rapidity_flow_line (u : Synergetics.Gyro.Heading) {y : Real -> Real} {s t : Real}
    (hst : s <= t)
    (hy : forall r, s <= r -> r <= t -> (-1 < y r /\ y r < 1) /\ HasDerivAt y (1 - y r ^ 2) r) :
    Synergetics.Gyro.line u (Synergetics.Gyro.rapid (y t)) =
      Synergetics.Gyro.add (Synergetics.Gyro.line u (Synergetics.Gyro.rapid (y s)))
        (Synergetics.Gyro.line u (t - s)) := by
  -- The rapidity of `y t` is the rapidity of `y s` plus `t - s` (exact chart property).
  have k := isExactChart_rapid.sub_eq hst hy
  -- Merge the right side into one point of the diameter by `line_add`; compare rapidities.
  rw [<- Synergetics.Gyro.line_add]
  congr 1
  linarith

end Connections
