import HalfLimit

/- Coordinates relative to the central piece. The three perpendicular
   axes are two opposite edges and the line joining their midpoints.
   Distances, not the choice of a spatial orientation, set the units. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Placement.Rim
open Synergetics

variable {r : Real} {a b c d x y : Point}

def rel (r : Real) (x a : Point) := edgeSq x a / r

theorem spread (h : Ne x a) (hr : 0 < r) : Ne (rel r x a) 0 := by
  apply div_ne_zero _ hr.ne'
  intro bad
  apply nonzero h
  rw [show sq (x-a) = 2*edgeSq x a from by
    simp only [sq, edgeSq, dotProduct, Fin.sum_univ_three, Pi.sub_apply]
    ring, bad, mul_zero]

def arm (a b : Point) := a-b

theorem project (a x b : Point) : dotProduct (arm a b) (arm x b) =
    edgeSq a b + edgeSq x b - edgeSq x a := by
  simp only [arm, edgeSq, dotProduct, Fin.sum_univ_three, Pi.sub_apply]
  ring

structure Hub (r : Real) (a b c d : Point) : Prop where
  pos : 0 < r
  ab : edgeSq a b = r
  bc : edgeSq b c = r
  cd : edgeSq c d = r
  da : edgeSq d a = r
  ac : edgeSq a c = r
  bd : edgeSq b d = r

theorem Hub.turn (h : Hub r a b c d) : Hub r b c d a :=
  Hub.mk h.pos h.bc h.cd h.da h.ab h.bd ((Four.flipEdge _ _).trans h.ac)

-- The projection formula below is homogeneous. No unit normalization
-- or generic position assumption enters the calculation.
theorem decomposition {u v w X Y : Point}
    (hr : 0 < r) (hu : dotProduct u u = 2*r) (hv : dotProduct v v = 2*r)
    (hw : dotProduct w w = 4*r)
    (uv : dotProduct u v = 0) (vw : dotProduct v w = 0) (wu : dotProduct w u = 0) :
    4*r*dotProduct X Y = 2*dotProduct u X*dotProduct u Y +
      2*dotProduct v X*dotProduct v Y + dotProduct w X*dotProduct w Y := by
  have axes : Basis3 u v w := by
    refine Basis3.mk ?_ ?_ ?_ uv vw wu <;> unfold sq <;> linarith
  have eq : HSMul.hSMul (4*r) X =
      HSMul.hSMul (2*dotProduct u X) u + HSMul.hSMul (2*dotProduct v X) v +
      HSMul.hSMul (dotProduct w X) w := by
    apply sub_eq_zero.mp
    apply axes.zero
    all_goals simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
    . rw [hu,uv,dotProduct_comm u w,wu]; ring
    . rw [hv,vw,dotProduct_comm v u,uv]; ring
    . rw [hw,wu,dotProduct_comm w v,vw]; ring
  have e := congrArg (fun p : Point => dotProduct p Y) eq
  simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul] using e

theorem Hub.rule (h : Hub r a b c d)
    (xa : edgeSq x a = r) (xb : edgeSq x b = r)
    (yb : edgeSq y b = r) :
    4*(2-rel r x y) =
      2*(rel r x c-1)*(rel r y c-rel r y a) +
      2*(2-rel r x d)*(2-rel r y d) +
      (1-rel r x c+rel r x d)*(2-rel r y a-rel r y c+rel r y d) := by
  let u := arm a b - arm c b
  let v := arm d b
  let w := arm a b + arm c b - arm d b
  have cb := (Four.flipEdge _ _).trans h.bc
  have db := (Four.flipEdge _ _).trans h.bd
  have diag (z : Point) : edgeSq z z = 0 := by simp [edgeSq]
  have eq : 4*r*dotProduct (arm x b) (arm y b) = 2*dotProduct u (arm x b)*dotProduct u (arm y b) +
      2*dotProduct v (arm x b)*dotProduct v (arm y b) + dotProduct w (arm x b)*dotProduct w (arm y b) := by
    apply decomposition h.pos
    all_goals
      simp only [u,v,w,sub_dotProduct,add_dotProduct,dotProduct_sub,dotProduct_add,project,
        h.ab,cb,db,diag,h.ac,h.cd,h.da,
        show edgeSq c a = r from (Four.flipEdge _ _).trans h.ac,
        show edgeSq d c = r from (Four.flipEdge _ _).trans h.cd,
        show edgeSq a d = r from (Four.flipEdge _ _).trans h.da]
      ring
  simp only [u,v,w,sub_dotProduct,add_dotProduct,project,xa,xb,yb,h.ab,cb,db] at eq
  rw [Four.flipEdge y x] at eq
  -- Multiply the distance formula through by the common scale.
  unfold rel
  have hr := h.pos.ne'
  field_simp
  linarith only [eq]

end Fuller.Placement.Rim
