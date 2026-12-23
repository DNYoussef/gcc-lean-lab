import GrossmanKatz.Base

/- Algebra after selecting the Eulerian observer, unit lapse and a local
   orthonormal spatial frame. The field equations are external input. -/
noncomputable section
namespace Warp
set_option autoImplicit false

def constraint (R xx yy zz xy xz yz : Real) :=
  R + (xx + yy + zz)^2 - (xx^2 + yy^2 + zz^2 + 2*(xy^2 + xz^2 + yz^2))

def source (R v x y z : Real) :=
  constraint R (-v*x) 0 0 (-v*y/2) (-v*z/2) 0

theorem threshold (R v x y z : Real) :
    Iff (0 <= source R v x y z) (v^2 * (y^2 + z^2) / 2 <= R) := by
  unfold source constraint
  constructor <;> intro h <;> linarith only [h]

theorem zero_trace (xx yy zz xy xz yz : Real) (h : xx + yy + zz = 0) :
    constraint 0 xx yy zz xy xz yz <= 0 := by
  unfold constraint
  rw [h, zero_pow (by decide : Not (2 = 0)), zero_add, sub_nonpos]
  positivity

def cone (v f u : Real) := (u - v*f)^2 - 1

theorem frame_checks (v x y z : Real) (hv : 1 < v) (hs : 0 < y^2 + z^2) :
    And (source 0 v x y z < 0)
    (And (cone v 1 v = -1)
      (And (forall f, cone v f (v*f+1) = 0) (v*0 + 1 - v < 0))) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . apply lt_of_not_ge
    rw [threshold]
    have hp : 0 < v := by linarith
    exact not_le.mpr (by positivity)
  . unfold cone
    ring
  . intro f
    unfold cone
    ring
  . linarith

/-- At fixed superluminal coordinate velocity a continuous forward wall
    has a point with stationary outgoing axial light in comoving coordinates. -/
theorem stationary {a b v : Real} (hab : a < b) (hv : 1 < v)
    {f : Real -> Real} (h : ContinuousOn f (Set.Icc a b))
    (ha : f a = 1) (hb : f b = 0) :
    Exists fun t => And (Membership.mem (Set.Icc a b) t) (v * f t + 1 - v = 0) := by
  let g := fun t => v * f t + 1 - v
  have hg : ContinuousOn g (Set.Icc a b) :=
    ((continuousOn_const.mul h).add continuousOn_const).sub continuousOn_const
  have m : Membership.mem (Set.Icc (g b) (g a)) 0 := by
    unfold g
    rw [ha, hb]
    constructor <;> linarith
  exact intermediate_value_Icc' hab.le hg m

/-- The upper bound on the retained exterior mass fraction for a
    monotone collinear leg in the dipole model. -/
def retained (p : Real) := GK.geometric (-3 * abs p)

theorem composition (p q : Real) :
    And ((GK.add GK.geometric (retained p) (retained q)).val =
      (retained p).val * (retained q).val)
    ((retained p).val * (retained q).val <= (retained (p+q)).val) := by
  simp only [GK.add, retained, Equiv.symm_apply_apply, GK.geometric_apply]
  rw [<- Real.exp_add, Real.exp_le_exp]
  exact And.intro rfl (by linarith only [abs_add_le p q])

theorem reversal (p q : Real) (hp : 0 < p) (hq : q < 0) :
    And (GK.geometric.symm (GK.add GK.geometric (retained p) (retained q)) =
      GK.geometric.symm (retained (p+q)) - 6 * min p (-q))
    ((retained p).val * (retained q).val < (retained (p+q)).val) := by
  simp only [retained, GK.add, Equiv.symm_apply_apply, GK.geometric_apply,
    abs_of_pos hp, abs_of_neg hq]
  rw [<- Real.exp_add, Real.exp_lt_exp]
  by_cases h : p <= -q
  . rw [min_eq_left h, abs_of_nonpos (by linarith : p+q <= 0)]
    constructor <;> linarith
  . rw [min_eq_right (le_of_not_ge h), abs_of_nonneg (by linarith : 0 <= p+q)]
    constructor <;> linarith

end Warp
#print axioms Warp.stationary
#print axioms Warp.zero_trace
#print axioms Warp.frame_checks
#print axioms Warp.composition
#print axioms Warp.reversal
