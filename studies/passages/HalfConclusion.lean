import HalfBuild
import HalfOctahedron

/- Equal edge lengths are impossible even before checking that faces
   do not intersect. Use the corner list from the putative arrangement. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Placement
open Synergetics Sites

namespace Regular
variable {p : Piece} {r : Real}

theorem e01 (h : Regular p r) : edgeSq (p 0) (p 1) = r := h.2.1
theorem e20 (h : Regular p r) : edgeSq (p 2) (p 0) = r :=
  (Four.flipEdge _ _).trans h.2.2.1
theorem e30 (h : Regular p r) : edgeSq (p 3) (p 0) = r :=
  (Four.flipEdge _ _).trans h.2.2.2.1
theorem e23 (h : Regular p r) : edgeSq (p 2) (p 3) = r := h.2.2.2.2.1
theorem e13 (h : Regular p r) : edgeSq (p 1) (p 3) = r :=
  (Four.flipEdge _ _).trans h.2.2.2.2.2.1
theorem e12 (h : Regular p r) : edgeSq (p 1) (p 2) = r := h.2.2.2.2.2.2
end Regular

theorem oneSizeFails {p : Sites} {r : Real} (separate : (p.corners.take 9).Nodup) :
    Not (p.Sizes r r) := by
  intro same
  have a := same.middleA
  have b := same.middleB
  have c := same.middleC
  have up := same.upper
  have dn := same.lower
  have diff (i j : Fin 9) (h : Ne i j) :
      Ne ((p.corners.take 9).get i) ((p.corners.take 9).get j) :=
    fun e => h (separate.get_inj_iff.mp e)
  have t : Oct r p.a p.b p.c p.x p.y p.z :=
    Oct.mk (diff 3 0 (by decide)) (diff 4 1 (by decide)) (diff 5 2 (by decide))
      (Four.mk c.e01 b.e12 a.e20 up.e01)
      (Four.mk a.e01 c.e12 b.e20 up.e12)
      (Four.mk b.e01 a.e12 c.e20 up.e20)
  have m : Oct r p.a p.b p.c p.u p.v p.w :=
    Oct.mk (diff 6 0 (by decide)) (diff 7 1 (by decide)) (diff 8 2 (by decide))
      (Four.mk c.e01 b.e13 a.e30 dn.e01)
      (Four.mk a.e01 c.e13 b.e30 dn.e12)
      (Four.mk b.e01 a.e13 c.e30 dn.e20)
  have gap := t.gap m (diff 3 6 (by decide))
  have dist : sq (p.x-p.u) = 2*r := by
    rw [<- show edgeSq p.x p.u = r from a.e23]
    simp only [sq, edgeSq, dotProduct, Fin.sum_univ_three, Pi.sub_apply]
    ring
  linarith only [gap,dist,a.1]

-- Both claims concern the same incidence pattern and regular solid pieces.
theorem sharp :
    (exists (p : Sites) (q : Real), p.Assembly /\ p.Sizes 36 q /\ 36 < q) /\
    forall (p : Sites) (r : Real), p.Assembly -> Not (p.Sizes r r) :=
  And.intro twoSizes (fun p _ h =>
    oneSizeFails (h.separate.sublist (List.take_sublist 9 p.corners)))

end Fuller.Placement
