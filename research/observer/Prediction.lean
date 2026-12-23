import Calibration
import LinearReading

/-! A third contraction tests the two-constant equation. The source,
metric, settings and hence the prediction coefficients are held fixed. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Gravity
variable {P : Type}

def minor (T : P -> SymForm) (a b : Setting P) : Real :=
  sourceAt T a * weight b - sourceAt T b * weight a

/-- Only meaningful when the first two settings calibrate. -/
def prediction (T : P -> SymForm) (a b c : Setting P) (u v : Real) : Real :=
  minor T c b / minor T a b * u + minor T a c / minor T a b * v

def fits (T : P -> SymForm) (a b c : Setting P) (u v w : Real) : Prop :=
  Exists fun R => Exists fun k => Exists fun L => Solves R T k L /\
    readAt R a = u /\ readAt R b = v /\ readAt R c = w

theorem consistent_iff (T : P -> SymForm) (a b c : Setting P)
    (d : Ne (minor T a b) 0) (u v w : Real) :
    fits T a b c u v w <-> w = prediction T a b c u v := by
  constructor
  . intro f
    cases f
    rename_i R h
    cases h
    rename_i k h
    cases h
    rename_i L h
    rw [<- h.2.1, <- h.2.2.1, <- h.2.2.2, reading h.1, reading h.1, reading h.1]
    unfold minor at d
    exact LinearReading.interpolate d (sourceAt T c) (weight c) k L
  . intro e
    apply Exists.elim (realize T ((u * weight b - v * weight a) / minor T a b)
      ((sourceAt T a * v - sourceAt T b * u) / minor T a b))
    intro R h
    refine Exists.intro R (Exists.intro _ (Exists.intro _ (And.intro h ?_)))
    rw [reading h, reading h, reading h, e]
    refine And.intro ?_ (And.intro ?_ ?_)
    . rw [div_mul_eq_mul_div, div_mul_eq_mul_div, <- add_div, div_eq_iff d]
      unfold minor
      ring
    . rw [div_mul_eq_mul_div, div_mul_eq_mul_div, <- add_div, div_eq_iff d]
      unfold minor
      ring
    . unfold prediction minor
      ring

/-- If a fitting triple lies inside the three error intervals, the observed
residual cannot exceed this bound. Coefficient uncertainty is excluded. -/
theorem residual_bound {T : P -> SymForm} {a b c : Setting P}
    (d : Ne (minor T a b) 0) {u v w : Real} (h : fits T a b c u v w)
    (x y z ex ey ez : Real) (hx : abs (x - u) <= ex) (hy : abs (y - v) <= ey)
    (hz : abs (z - w) <= ez) :
    abs (z - prediction T a b c x y) <= ez +
      (abs (minor T c b / minor T a b) * ex + abs (minor T a c / minor T a b) * ey) := by
  have e := (consistent_iff T a b c d u v w).mp h
  rw [show z - prediction T a b c x y =
      (z - w) + prediction T a b c (u - x) (v - y) by rw [e]; unfold prediction; ring]
  refine le_trans (abs_add_le _ _) (add_le_add hz ?_)
  rw [abs_sub_comm] at hx hy
  exact LinearReading.bound _ _ hx hy

/-- A single symmetric field gives unambiguous readings 0,0,1 at a time
direction and two null directions. No constants fit it for this source. -/
theorem inconsistent_triple :
    let T := fun _ : Unit => SymForm.mk 2 0 0 0 0 0 0 0 0 0
    let F := fun _ : Unit => SymForm.mk 0 0 0 0 0 1 0 0 0 0
    let a := Setting.mk () 1 0 0 0
    let b := Setting.mk () 1 1 0 0
    let c := Setting.mk () 1 0 1 0
    Ne (minor T a b) 0 /\
      Not (fits T a b c (readAt F a) (readAt F b) (readAt F c)) := by
  intro T F a b c
  have d : Ne (minor T a b) 0 := by
    norm_num [minor, sourceAt, readAt, halfTrace, weight, metric, SymForm.q, T, a, b]
  refine And.intro d ?_
  rw [consistent_iff T a b c d]
  norm_num [prediction, minor, sourceAt, readAt, halfTrace, weight, metric, SymForm.q,
    T, F, a, b, c]

end Observer.Gravity

#print axioms Observer.Gravity.consistent_iff
#print axioms Observer.Gravity.residual_bound
#print axioms Observer.Gravity.inconsistent_triple
