import Synergetics.RigiditySpace
import CrossMath.Rigidity

/-! Fuller 400.53, 1054.30. Relative infinitesimal motions of two
rigid bodies in three dimensions. A pin equates the velocities of a
common material point. No assumption on a face or an enclosed volume. -/
set_option autoImplicit false
noncomputable section

namespace Fuller.Joints
open Synergetics Synergetics.Rigidity Module LinearMap

abbrev Twist := Fin 6 -> Real

def atSite (x : Point) : LinearMap (RingHom.id Real) Twist Point :=
  (LinearMap.proj (0 : Fin 1)).comp (spaceMotion (fun _ => x))

theorem site_apply (x : Point) (a : Twist) :
    atSite x a = translation a + cross3 (angular a) x := rfl

def pivot (x : Point) : LinearMap (RingHom.id Real) Point Twist where
  toFun w := ![-cross3 w x 0, -cross3 w x 1, -cross3 w x 2, w 0, w 1, w 2]
  map_add' a b := by
    funext i
    fin_cases i <;> simp [cross3, Matrix.cons_val_two] <;> ring
  map_smul' t a := by
    funext i
    fin_cases i <;> simp [cross3, Matrix.cons_val_two] <;> ring

theorem pivot_injective (x : Point) : Function.Injective (pivot x) := by
  intro w u h
  funext i
  fin_cases i
  exact congrFun h 3
  exact congrFun h 4
  exact congrFun h 5

theorem pivot_velocity (x w y : Point) :
    atSite y (pivot x w) = cross3 w (y-x) := by
  funext i
  fin_cases i <;> simp [site_apply, pivot, translation, angular, cross3,
    Matrix.cons_val_two] <;> ring

theorem one_pin (x : Point) : ker (atSite x) = range (pivot x) := by
  ext a
  rw [mem_ker, mem_range]
  constructor
  . intro h
    have ht := eq_neg_of_add_eq_zero_left (show translation a + cross3 (angular a) x = 0 from h)
    refine Exists.intro (angular a) ?_
    funext i
    fin_cases i
    exact (congrFun ht 0).symm
    exact (congrFun ht 1).symm
    exact (congrFun ht 2).symm
    all_goals rfl
  . intro hh
    cases hh
    rename_i w hw
    subst a
    rw [pivot_velocity, sub_self]
    funext i
    fin_cases i <;> simp [cross3, Matrix.cons_val_two]

theorem one_dimension (x : Point) : finrank Real (ker (atSite x)) = 3 := by
  rw [one_pin, LinearMap.finrank_range_of_inj (pivot_injective x)]
  simp [Point]

private theorem parallel {u v : Point} (hv : Ne v 0) :
    cross3 u v = 0 <-> Exists fun t : Real => HSMul.hSMul t v = u := by
  constructor
  . intro h
    have hx : Exists fun i => Ne (v i) 0 := by
      by_contra! bad
      exact hv (funext bad)
    cases hx
    rename_i i hi
    refine Exists.intro (u i / v i) ?_
    have h0 : u 1 * v 2 - u 2 * v 1 = 0 := congrFun h 0
    have h1 : u 2 * v 0 - u 0 * v 2 = 0 := congrFun h 1
    have h2 : u 0 * v 1 - u 1 * v 0 = 0 := congrFun h 2
    funext j
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff hi]
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  . intro hh
    cases hh
    rename_i t ht
    subst u
    funext i
    fin_cases i <;> simp [cross3,Matrix.cons_val_two] <;> ring

abbrev joint (x y : Point) := Min.min (ker (atSite x)) (ker (atSite y))

theorem two_pins {x y : Point} (h : Ne y x) :
    joint x y = Submodule.span Real {pivot x (y-x)} := by
  ext a
  rw [joint, Submodule.mem_inf, one_pin, mem_range, mem_ker,
    Submodule.mem_span_singleton]
  constructor
  . intro hh
    cases hh
    rename_i hh hw
    cases hh
    rename_i w ha
    subst a
    rw [pivot_velocity,parallel (sub_ne_zero.mpr h)] at hw
    cases hw
    rename_i t ht
    subst w
    exact Exists.intro t (map_smul _ _ _).symm
  . intro hh
    cases hh
    rename_i t ht
    subst a
    rw [<- map_smul]
    refine And.intro (Exists.intro _ rfl) ?_
    rw [pivot_velocity,parallel (sub_ne_zero.mpr h)]
    exact Exists.intro t rfl

theorem two_dimension {x y : Point} (h : Ne y x) : finrank Real (joint x y) = 1 := by
  have hn : Ne (pivot x (y-x)) 0 := fun e =>
    sub_ne_zero.mpr h (pivot_injective x (e.trans (map_zero _).symm))
  rw [two_pins h,finrank_span_singleton hn]

abbrev triplePin (x y z : Point) := Min.min (joint x y) (ker (atSite z))

theorem third_on_axis {x y z : Point} (h : Ne y x)
    (col : cross3 (y-x) (z-x) = 0) : triplePin x y z = joint x y := by
  apply inf_eq_left.mpr
  intro a ha
  rw [two_pins h, Submodule.mem_span_singleton] at ha
  cases ha
  rename_i t ht
  subst a
  rw [mem_ker, map_smul, pivot_velocity, col, smul_zero]

theorem three_pins {x y z : Point} (h : Ne y x)
    (nc : Ne (cross3 (y-x) (z-x)) 0) :
    triplePin x y z = Bot.bot := by
  apply eq_bot_iff.mpr
  intro a ha
  rw [triplePin, Submodule.mem_inf, two_pins h, Submodule.mem_span_singleton,
    mem_ker] at ha
  cases ha
  rename_i hm hz
  cases hm
  rename_i t ht
  subst a
  rw [map_smul, pivot_velocity] at hz
  rw [(smul_eq_zero.mp hz).resolve_right nc, zero_smul]
  exact Submodule.zero_mem _

theorem three_dimension {x y z : Point} (h : Ne y x) :
    finrank Real (triplePin x y z) =
      if cross3 (y-x) (z-x) = 0 then 1 else 0 := by
  split
  . rename_i col
    rw [third_on_axis h col, two_dimension h]
  . rename_i nc
    rw [three_pins h nc]
    simp

variable {n m e f : Nat}

theorem same_motion (p : Pose n 3) :
    CrossMath.Rigidity.spaceMotion p = spaceMotion p := by
  apply LinearMap.ext
  intro a
  funext i j
  fin_cases j <;> simp [CrossMath.Rigidity.spaceMotion,space_apply,
    cross3,translation,angular,Matrix.cons_val_two] <;> ring

theorem same_rates (p : Pose n 3) (b : Bars n e) :
    CrossMath.Rigidity.rigidity p b = rates p b := by
  apply LinearMap.ext
  intro u
  rfl

theorem solid_rigid {p : Pose 4 3} (hp : Solid p) :
    CrossMath.Rigidity.SpaceRigid p tetraBars := by
  rw [CrossMath.Rigidity.SpaceRigid, same_rates, same_motion]
  exact (tetra_rigid hp).le

/-- Two bar frameworks, each infinitesimally rigid, share a single
ambient motion if their velocities agree at three noncollinear pins.
The pin locations need not form a face of either framework. -/
theorem glue {p u : Pose n 3} {q v : Pose m 3} {b : Bars n e} {c : Bars m f}
    (hp : CrossMath.Rigidity.SpaceRigid p b)
    (hq : CrossMath.Rigidity.SpaceRigid q c)
    (hu : Membership.mem (Motions p b) (u)) (hv : Membership.mem (Motions q c) (v))
    (i : Fin 3 -> Fin n) (j : Fin 3 -> Fin m)
    (sites : forall k, p (i k) = q (j k))
    (agree : forall k, u (i k) = v (j k))
    (h : Ne (p (i 1)) (p (i 0)))
    (nc : Ne (cross3 (p (i 1) - p (i 0)) (p (i 2) - p (i 0))) 0) :
    Exists fun a => spaceMotion p a = u /\ spaceMotion q a = v := by
  rw [CrossMath.Rigidity.SpaceRigid, same_rates, same_motion] at hp hq
  obtain ha := hp hu
  obtain hd := hq hv
  rw [mem_range] at ha hd
  cases ha
  rename_i a ha
  cases hd
  rename_i d hd
  subst u
  subst v
  have fixed (k : Fin 3) : Membership.mem (ker (atSite (p (i k)))) (a-d) := by
    rw [mem_ker,map_sub,sub_eq_zero]
    have hh := agree k
    rw [space_apply,space_apply,<- sites k] at hh
    exact hh
  have zero : Membership.mem (triplePin (p (i 0)) (p (i 1)) (p (i 2))) (a-d) :=
    And.intro (And.intro (fixed 0) (fixed 1)) (fixed 2)
  rw [three_pins h nc, Submodule.mem_bot, sub_eq_zero] at zero
  subst d
  exact Exists.intro a (And.intro rfl rfl)

end Fuller.Joints

#print axioms Fuller.Joints.one_dimension
#print axioms Fuller.Joints.two_dimension
#print axioms Fuller.Joints.three_dimension
#print axioms Fuller.Joints.solid_rigid
#print axioms Fuller.Joints.glue
