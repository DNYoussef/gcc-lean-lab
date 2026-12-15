import GrossmanKatz.Scales
import Synergetics.GyroSpace
import Connections.Generated

/-!
# Rapidity: one chart in three libraries

The exact chart of `y' = 1 - y ^ 2` on `-1 < y < 1` is the rapidity. It appears as
Mathlib's `artanh`, as the rapidity `Synergetics.Gyro.rapid` of the gyrovector part,
and (doubled) as the inverse of the GK sigmoidal scale. This file proves that the
three agree, that GK sigmoidal addition is Moebius gyroaddition along any diameter
of the disk, and that the flow of `y' = 1 - y ^ 2` is gyroaddition of the point at
rapidity equal to the elapsed time.
-/

noncomputable section

namespace Connections

/-- The gyrovector rapidity is `artanh` on `-1 < x < 1`. -/
theorem rapid_eq_artanh {x : Real} (h1 : -1 < x) (h2 : x < 1) :
    Synergetics.Gyro.rapid x = Real.artanh x := by
  rw [Synergetics.Gyro.rapid, Real.artanh_eq_half_log (Set.mem_Icc.mpr (And.intro h1.le h2.le))]
  ring

/-- The inverse of the GK sigmoidal scale is twice the rapidity. -/
theorem sigmoidal_symm_eq (x : GK.SigmoidRealm) :
    GK.sigmoidal.symm x = 2 * Synergetics.Gyro.rapid x.val := by
  rw [GK.sigmoidal_symm, Synergetics.Gyro.rapid]
  ring

/-- The gyrovector rapidity is an exact chart for `y' = 1 - y ^ 2` on `-1 < y < 1`. -/
theorem isExactChart_rapid :
    IsExactChart (fun y => 1 - y ^ 2) Synergetics.Gyro.rapid (fun y => -1 < y /\ y < 1) where
  ne_zero := isExactChart_artanh.ne_zero
  hasDerivAt x hx := by
    have e : HasDerivAt Synergetics.Gyro.rapid (2 / (1 - x ^ 2) / 2) x :=
      (hasDerivAt_logRatio hx.1 hx.2).div_const 2
    apply e.congr_deriv
    have hq : Ne (1 - x ^ 2) 0 := by nlinarith [hx.1, hx.2]
    show 2 / (1 - x ^ 2) / 2 = 1 / (1 - x ^ 2)
    field_simp

/-- The inverse of the GK sigmoidal scale is an exact chart for `y' = (1 - y ^ 2) / 2`. -/
theorem isExactChart_sigmoidal :
    IsExactChart (fun y => (1 - y ^ 2) / 2) (fun y => Real.log ((1 + y) / (1 - y)))
      (fun y => -1 < y /\ y < 1) where
  ne_zero x hx := by
    have hq : Ne (1 - x ^ 2) 0 := by nlinarith [hx.1, hx.2]
    show Ne ((1 - x ^ 2) / 2) 0
    exact div_ne_zero hq two_ne_zero
  hasDerivAt x hx := by
    apply (hasDerivAt_logRatio hx.1 hx.2).congr_deriv
    have hq : Ne (1 - x ^ 2) 0 := by nlinarith [hx.1, hx.2]
    show 2 / (1 - x ^ 2) = 1 / ((1 - x ^ 2) / 2)
    field_simp

/-- Every global solution of `y' = (1 - y ^ 2) / 2` in `(-1, 1)` is uniform in the
GK sigmoidal scale: `y t = sigmoidal (t + c)`. -/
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

theorem toDisk_eq_line (u : Synergetics.Gyro.Heading) (x : GK.SigmoidRealm) :
    toDisk u x = Synergetics.Gyro.line u (Synergetics.Gyro.rapid x.val) := by
  apply Subtype.ext
  simp only [toDisk, Synergetics.Gyro.line]
  rw [Synergetics.Gyro.tanh_rapid (abs_lt.mpr (And.intro x.property.1 x.property.2))]

/-- GK sigmoidal addition is Moebius gyroaddition along every diameter of the disk. -/
theorem toDisk_add (u : Synergetics.Gyro.Heading) (x y : GK.SigmoidRealm) :
    toDisk u (GK.add GK.sigmoidal x y) = Synergetics.Gyro.add (toDisk u x) (toDisk u y) := by
  have k : GK.sigmoidal.symm (GK.add GK.sigmoidal x y) =
      GK.sigmoidal.symm x + GK.sigmoidal.symm y := by
    rw [GK.add, Equiv.symm_apply_apply]
  rw [sigmoidal_symm_eq, sigmoidal_symm_eq, sigmoidal_symm_eq] at k
  rw [toDisk_eq_line, toDisk_eq_line, toDisk_eq_line, <- Synergetics.Gyro.line_add]
  congr 1
  linarith

/-- The flow of `y' = 1 - y ^ 2` in `(-1, 1)`, in closed form:
`y t = (y s + tanh (t - s)) / (1 + y s tanh (t - s))`. -/
theorem rapidity_flow {y : Real -> Real} {s t : Real} (hst : s <= t)
    (hy : forall r, s <= r -> r <= t -> (-1 < y r /\ y r < 1) /\ HasDerivAt y (1 - y r ^ 2) r) :
    y t = (y s + Real.tanh (t - s)) / (1 + y s * Real.tanh (t - s)) := by
  have k := isExactChart_rapid.sub_eq hst hy
  have hs := (hy s le_rfl hst).1
  have ht := (hy t hst le_rfl).1
  rw [<- Synergetics.Gyro.tanh_rapid (abs_lt.mpr ht),
    <- Synergetics.Gyro.tanh_rapid (abs_lt.mpr hs),
    show Synergetics.Gyro.rapid (y t) = Synergetics.Gyro.rapid (y s) + (t - s) by linarith,
    Synergetics.Gyro.tanh_sum]

/-- The same flow on a diameter of the disk: the state at time `t` is the state at
time `s` gyro-added to the point at rapidity `t - s`. -/
theorem rapidity_flow_line (u : Synergetics.Gyro.Heading) {y : Real -> Real} {s t : Real}
    (hst : s <= t)
    (hy : forall r, s <= r -> r <= t -> (-1 < y r /\ y r < 1) /\ HasDerivAt y (1 - y r ^ 2) r) :
    Synergetics.Gyro.line u (Synergetics.Gyro.rapid (y t)) =
      Synergetics.Gyro.add (Synergetics.Gyro.line u (Synergetics.Gyro.rapid (y s)))
        (Synergetics.Gyro.line u (t - s)) := by
  have k := isExactChart_rapid.sub_eq hst hy
  rw [<- Synergetics.Gyro.line_add]
  congr 1
  linarith

end Connections
