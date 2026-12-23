import Tomography

/-! The disk of settings is input to Assignment. The response disk follows
from its probability and mixing rules. All uniqueness is on physical settings. -/
set_option autoImplicit false
noncomputable section
namespace QuantumInfo.Born

def predict (a b x z : Real) : Real := (1 + a*x + b*z)/2

theorem prediction (p : Real -> Real -> Real) (h : Assignment p)
    (x z : Real) (d : disk x z) :
    p x z = predict (2*p 1 0-1) (2*p 0 1-1) x z := by
  rw [affine p h x z d]
  unfold predict
  ring

/-- Test the opposing direction scaled by 2/(1 + squared length).
This stays in the setting disk even if the response is outside it. -/
theorem response_disk (p : Real -> Real -> Real) (h : Assignment p) :
    disk (2*p 1 0-1) (2*p 0 1-1) := by
  let a := 2*p 1 0-1
  let b := 2*p 0 1-1
  let t := 1 + a^2 + b^2
  have ht : 0 < t := by unfold t; positivity
  have d : disk (-2*a/t) (-2*b/t) := by
    unfold disk
    field_simp
    unfold t
    nlinarith [sq_nonneg (1-a^2-b^2)]
  have k := h.nonneg _ _ d
  rw [prediction p h _ _ d] at k
  change 0 <= (1 + a*(-2*a/t) + b*(-2*b/t))/2 at k
  field_simp at k
  unfold t at k
  change a^2 + b^2 <= 1
  linarith

theorem predict_assignment (a b : Real) (d : disk a b) :
    Assignment (predict a b) := by
  constructor
  . norm_num [predict]
  . intro x z e
    unfold disk at d e
    unfold predict
    nlinarith [sq_nonneg (a+x), sq_nonneg (b+z)]
  . intro x z y w _ _
    unfold predict
    ring

theorem axial_readings (r s : Real) :
    (Exists fun p => Assignment p /\ p 1 0 = r /\ p 0 1 = s) <->
      disk (2*r-1) (2*s-1) := by
  constructor
  . intro ex
    cases ex
    rename_i p hp
    rw [<- hp.2.1, <- hp.2.2]
    exact response_disk p hp.1
  intro d
  refine Exists.intro _ (And.intro (predict_assignment _ _ d) ?_)
  constructor <;> unfold predict <;> ring

/-- A single certain or impossible outcome fixes the entire response. -/
theorem endpoint (p : Real -> Real -> Real) (h : Assignment p)
    (x z : Real) (unit : x^2+z^2 = 1) (edge : p x z = 0 \/ p x z = 1)
    (u v : Real) (d : disk u v) :
    p u v = predict ((2*p x z-1)*x) ((2*p x z-1)*z) u v := by
  let a := 2*p 1 0-1
  let b := 2*p 0 1-1
  let t := 2*p x z-1
  have ht : t^2 = 1 := by
    unfold t
    cases edge with
    | inl e => norm_num [e]
    | inr e => norm_num [e]
  have bound : a^2+b^2 <= 1 := response_disk p h
  have proj : a*x+b*z = t := by
    have e := prediction p h x z unit.le
    change p x z = (1 + a*x + b*z)/2 at e
    unfold t
    linarith
  have close : (a-t*x)^2+(b-t*z)^2 <= 0 := by
    linear_combination bound - 2*t*proj + t^2*unit - ht
  have ha : a = t*x := by nlinarith [sq_nonneg (b-t*z)]
  have hb : b = t*z := by nlinarith [sq_nonneg (a-t*x)]
  rw [prediction p h u v d]
  change predict a b u v = predict (t*x) (t*z) u v
  rw [ha, hb]

/-- For every interior reading, a perpendicular perturbation changes
another physical reading without changing the first one. -/
theorem interior (x z : Real) (unit : x^2+z^2 = 1)
    (r : Real) (lo : 0 < r) (hi : r < 1) :
    Exists fun p => Exists fun q => Assignment p /\ Assignment q /\
      p x z = r /\ q x z = r /\ Ne (p (-z) x) (q (-z) x) := by
  let t := 2*r-1
  let s := 1-t^2
  have ts : t^2 < 1 := by unfold t; nlinarith
  have small : t^2+s^2 <= 1 := by
    unfold s
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ts.le)]
  have valid (k : Real) (hk : t^2+k^2 <= 1) :
      Assignment (predict (t*x-k*z) (t*z+k*x)) := by
    apply predict_assignment
    unfold disk
    linear_combination hk + (t^2+k^2)*unit
  have readout (k : Real) : predict (t*x-k*z) (t*z+k*x) x z = r := by
    unfold predict t
    linear_combination (2*r-1)/2*unit
  refine Exists.intro _ (Exists.intro _ (And.intro
    (valid 0 (by simpa using ts.le)) (And.intro (valid s small)
      (And.intro (readout 0) (And.intro (readout s) ?_)))))
  intro eq
  unfold predict at eq
  have zero : s = 0 := by linear_combination -2*eq - s*unit
  unfold s at zero
  linarith

end QuantumInfo.Born
