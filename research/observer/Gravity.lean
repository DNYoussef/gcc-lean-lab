import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise algebra between (5) and (6) of Jacobson, gr-qc/9504004.
The geometry, equilibrium assumptions and conversion to null contractions
are external inputs. Coordinates are orthonormal with signature (+---). -/
set_option autoImplicit false
noncomputable section
namespace Observer.Gravity

structure SymForm where
  tt : Real
  tx : Real
  ty : Real
  tz : Real
  xx : Real
  yy : Real
  zz : Real
  xy : Real
  xz : Real
  yz : Real

def SymForm.q (S : SymForm) (t x y z : Real) : Real :=
  S.tt*t^2 + S.xx*x^2 + S.yy*y^2 + S.zz*z^2 +
    2*(S.tx*t*x + S.ty*t*y + S.tz*t*z + S.xy*x*y + S.xz*x*z + S.yz*y*z)

def metric (t x y z : Real) : Real := t^2 - x^2 - y^2 - z^2

/-- Opposite axial rays and one mixed ray per spatial plane. -/
def nine (P : Real -> Real -> Real -> Real -> Prop) : Prop :=
  P 1 1 0 0 /\ P 1 (-1) 0 0 /\ P 1 0 1 0 /\ P 1 0 (-1) 0 /\
  P 1 0 0 1 /\ P 1 0 0 (-1) /\ P 5 3 4 0 /\ P 5 3 0 4 /\ P 5 0 3 4

private theorem sample {P : Real -> Real -> Real -> Real -> Prop}
    (h : forall t x y z, metric t x y z = 0 -> P t x y z) : nine P := by
  unfold nine
  repeat' apply And.intro
  all_goals apply h; norm_num [metric]

theorem criterion (R T : SymForm) (k : Real) :
    nine (fun t x y z => R.q t x y z = k * T.q t x y z) <->
    Exists fun c : Real => forall t x y z,
      R.q t x y z - k * T.q t x y z = c * metric t x y z := by
  constructor
  . intro h
    unfold nine SymForm.q at h
    have xp := h.1
    have xm := h.2.1
    have yp := h.2.2.1
    have ym := h.2.2.2.1
    have zp := h.2.2.2.2.1
    have zm := h.2.2.2.2.2.1
    have xy := h.2.2.2.2.2.2.1
    have xz := h.2.2.2.2.2.2.2.1
    have yz := h.2.2.2.2.2.2.2.2
    let c := R.tt - k * T.tt
    have ax : R.tx = k * T.tx := by linarith only [xp, xm]
    have ay : R.ty = k * T.ty := by linarith only [yp, ym]
    have az : R.tz = k * T.tz := by linarith only [zp, zm]
    have dx : R.xx = k * T.xx - c := by unfold c; linarith only [xp, xm]
    have dy : R.yy = k * T.yy - c := by unfold c; linarith only [yp, ym]
    have dz : R.zz = k * T.zz - c := by unfold c; linarith only [zp, zm]
    have bxy : R.xy = k * T.xy := by linarith only [xy, xp, xm, yp, ym]
    have bxz : R.xz = k * T.xz := by linarith only [xz, xp, xm, zp, zm]
    have byz : R.yz = k * T.yz := by linarith only [yz, yp, ym, zp, zm]
    refine Exists.intro c ?_
    intro t x y z
    unfold SymForm.q metric
    rw [ax, ay, az, dx, dy, dz, bxy, bxz, byz]
    unfold c
    ring
  . intro h
    apply Exists.elim h
    intro c hc
    apply sample
    intro t x y z h
    exact sub_eq_zero.mp (by rw [hc, h, mul_zero])

theorem all_null_iff (R T : SymForm) (k : Real) :
    (forall t x y z, metric t x y z = 0 -> R.q t x y z = k * T.q t x y z) <->
    nine (fun t x y z => R.q t x y z = k * T.q t x y z) := by
  refine Iff.intro sample ?_
  intro h t x y z hn
  apply Exists.elim ((criterion R T k).mp h)
  intro c hc
  exact sub_eq_zero.mp (by rw [hc, hn, mul_zero])

/-- Every trace shift leaves null readings unchanged. A nonzero shift c changes the unit time reading by c. -/
theorem ambiguity (R : SymForm) (c : Real) :
    Exists fun S : SymForm =>
      (forall t x y z, metric t x y z = 0 -> S.q t x y z = R.q t x y z) /\
      S.q 1 0 0 0 - R.q 1 0 0 0 = c := by
  refine Exists.intro { R with
    tt := R.tt + c
    xx := R.xx - c
    yy := R.yy - c
    zz := R.zz - c } ?_
  constructor
  . intro t x y z hn
    unfold metric at hn
    dsimp [SymForm.q]
    linarith only [congrArg (fun a => c * a) hn]
  . dsimp [SymForm.q]
    ring

end Observer.Gravity

#print axioms Observer.Gravity.criterion
#print axioms Observer.Gravity.all_null_iff
#print axioms Observer.Gravity.ambiguity
