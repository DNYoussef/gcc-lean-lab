import HalfPattern
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/- Unit-contact rigidity in dimension three. Column j of the inverse is
   row j divided by its squared length. This step needs three spatial
   coordinates, unlike the metric identities below. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Placement
open Synergetics

def sq (p : Point) : Real := dotProduct p p

theorem nonzero {x a : Point} (h : Ne x a) : Ne (sq (x-a)) 0 := by
  intro bad
  apply h
  simp only [sq, dotProduct, Fin.sum_univ_three, Pi.sub_apply] at bad
  funext i
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  fin_cases i
  all_goals nlinarith! only [bad,sq_nonneg (x 0 - a 0),sq_nonneg (x 1 - a 1),sq_nonneg (x 2 - a 2)]

structure Basis3 (u v w : Point) : Prop where
  nu : Ne (sq u) 0
  nv : Ne (sq v) 0
  nw : Ne (sq w) 0
  uv : dotProduct u v = 0
  vw : dotProduct v w = 0
  wu : dotProduct w u = 0

theorem Basis3.zero {u v w z : Point} (b : Basis3 u v w)
    (hu : dotProduct u z = 0) (hv : dotProduct v z = 0)
    (hw : dotProduct w z = 0) : z = 0 := by
  let m : Matrix (Fin 3) (Fin 3) Real := Matrix.of ![u,v,w]
  let n : Matrix (Fin 3) (Fin 3) Real := Matrix.of fun i j => m j i / sq (m j)
  have nz : forall i, Ne (sq (m i)) 0 := by
    intro i
    fin_cases i
    exact b.nu
    exact b.nv
    exact b.nw
  have ortho : forall i j, Ne i j -> dotProduct (m i) (m j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact False.elim (hij rfl)
      | exact b.uv
      | exact b.vw
      | exact b.wu
      | rw [dotProduct_comm]; first | exact b.uv | exact b.vw | exact b.wu
  have mn : m*n = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change Finset.univ.sum (fun k => m i k * (m j k / sq (m j))) = _
    simp only [<- mul_div_assoc, <- Finset.sum_div]
    change dotProduct (m i) (m j) / sq (m j) = _
    by_cases he : i = j
    case pos =>
      subst j
      rw [if_pos rfl]
      exact div_self (nz i)
    case neg => rw [if_neg he,ortho i j he,zero_div]
  have flat : m.mulVec z = 0 := by
    funext i
    fin_cases i
    exact hu
    exact hv
    exact hw
  calc
    z = (1 : Matrix (Fin 3) (Fin 3) Real).mulVec z := (Matrix.one_mulVec z).symm
    _ = (n*m).mulVec z := by rw [mul_eq_one_comm.mp mn]
    _ = 0 := by rw [<- Matrix.mulVec_mulVec,flat,Matrix.mulVec_zero]

-- Four equal edges joining two opposite pairs. No assumption about
-- either diagonal or about convexity.
structure Four (r : Real) (a x b y : Point) : Prop where
  ab : edgeSq a b = r
  ay : edgeSq a y = r
  xb : edgeSq x b = r
  xy : edgeSq x y = r

namespace Four
variable {r : Real} {a x b y : Point}

theorem flipEdge (p q : Point) : edgeSq p q = edgeSq q p := by
  unfold edgeSq
  ring

theorem swap (h : Four r a x b y) : Four r b y a x :=
  Four.mk ((flipEdge _ _).trans h.ab) ((flipEdge _ _).trans h.xb)
    ((flipEdge _ _).trans h.ay) ((flipEdge _ _).trans h.xy)

theorem perpendicular (h : Four r a x b y) : dotProduct (x-a) (y-b) = 0 := by
  have e : dotProduct (x-a) (y-b) =
      edgeSq a y + edgeSq x b - edgeSq a b - edgeSq x y := by
    simp only [edgeSq, dotProduct, Fin.sum_univ_three, Pi.sub_apply]
    ring
  rw [e,h.ay,h.xb,h.ab,h.xy]
  ring

theorem bisectors (h : Four r a x b y) : dotProduct (x-a) ((x+a)-(y+b)) = 0 := by
  have e : dotProduct (x-a) ((x+a)-(y+b)) =
      edgeSq x b + edgeSq x y - edgeSq a b - edgeSq a y := by
    simp only [edgeSq, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply]
    ring
  rw [e,h.xb,h.xy,h.ab,h.ay]
  ring

theorem lengths (h : Four r a x b y) (common : x+a = y+b) :
    sq (x-a) + sq (y-b) = 8*r := by
  have e : sq (x-a) + sq (y-b) + sq ((x+a)-(y+b)) =
      2*(edgeSq a b + edgeSq a y + edgeSq x b + edgeSq x y) := by
    simp only [sq, edgeSq, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.add_apply]
    ring
  rw [h.ab,h.ay,h.xb,h.xy,common,sub_self,show sq 0 = 0 by simp [sq]] at e
  linarith only [e]
end Four

end Fuller.Placement
