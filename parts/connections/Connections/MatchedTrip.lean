import Connections.WarpBounds
import Mathlib.Analysis.Calculus.MeanValue

/- Assume the matching inequalities at each point of the path. They
   are external hypotheses. The proof accepts right derivatives. -/
namespace Connections
open Set
set_option autoImplicit false

theorem matchedTrip {E : Type} [NormedAddCommGroup E] [NormedSpace Real E]
    {l h : Real} (lh : l <= h) {X V : Real -> E} {T dT A q c x u : Real -> Real}
    (cX : ContinuousOn X (Icc l h)) (cT : ContinuousOn T (Icc l h))
    (dX : forall z, Membership.mem (Ico l h) z -> HasDerivWithinAt X (V z) (Ici z) z)
    (time : forall z, Membership.mem (Ico l h) z ->
      HasDerivWithinAt T (dT z) (Ici z) z)
    (zone : forall z, Membership.mem (Ico l h) z ->
      0 < A z /\ 0 < q z /\ q z <= 1 /\ 1 + abs (c z) <= q z/A z)
    (comp : forall z, Membership.mem (Ico l h) z -> abs (x z) <= norm (V z))
    (future : forall z, Membership.mem (Ico l h) z -> 0 <= dT z-c z*x z)
    (causal : forall z, Membership.mem (Ico l h) z ->
      norm (V z)^2-u z^2+(u z/q z)^2 <= A z^2*(dT z-c z*x z)^2) :
    norm (X h-X l) <= T h - T l := by
  apply image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun z => X z-X l) (f' := V) (B := fun z => T z-T l) (B' := dT)
    (cX.sub continuousOn_const) (fun z hz => (dX z hz).sub_const _)
    (by simp) (cT.sub continuousOn_const) (fun z hz => (time z hz).sub_const _)
    _ (right_mem_Icc.mpr lh)
  intro z hz
  have d := zone z hz
  exact (warpClockBound d.1 d.2.1 d.2.2.1 d.2.2.2 (comp z hz) (future z hz) (causal z hz)).1
end Connections
#print axioms Connections.matchedTrip
