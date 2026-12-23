import CrossMath.Struts
import CrossMath.Euler

/-! # Exact ranks before and after the six additional bars. -/
/-!
At each positive parameter the twelve joints have 36 velocity coordinates. In `rigid`, match six
of them by a translation and rotation, then apply the imported pinned calculation to the
difference. The thirty braced equations have full row rank. At parameter one this also follows
from convex boundary rigidity [IzmestievSchlenker2007] and the usual count [Whiteley2004].
For a parameter strictly between zero and one, divide all coordinates by two. This gives
the nonconvex family of [Izmestiev2017], Example 2.16. The rectangle parameter is half the
sum of one and the Lean parameter, hence strictly between one half and one.

Deleting the six braces leaves 24 independent equations. Of the twelve remaining velocity
dimensions, six describe ordinary rigid motions. The quotient in `internal` removes these, as in
equation (22) of [PellegrinoCalladine1986] and the dimension formula [Yang2024]. This
calculation concerns the whole infinitesimal motion space. The jitterbug trajectory of
[Gray2002] is one specific motion.

The response used by `rank_response` includes the joint count. Elasticity of the chosen shell
polynomial at frequency one is five thirds. Multiplying by twelve gives twenty and the final
factor of three halves gives rank thirty. Compare the transformed derivative in
[KaymakYalcin2023]. This numerical identity supplies no material stiffness law.

References
[Izmestiev2017] I. Izmestiev, Statics and kinematics of frameworks in Euclidean and
non-Euclidean geometry, preprint, 2017, arXiv:1707.02172.
[IzmestievSchlenker2007] I. Izmestiev and J.-M. Schlenker, On the infinitesimal rigidity of
polyhedra with vertices in convex position, preprint v1, 2007, arXiv:0711.1981.
[Whiteley2004] W. Whiteley, Rigidity and Scene Analysis, Handbook of Discrete and Computational
Geometry, 2nd ed., Ch. 60, CRC Press, 2004, isbn:1584883014.
[PellegrinoCalladine1986] S. Pellegrino and C. R. Calladine, Matrix analysis of statically and
kinematically indeterminate frameworks, International Journal of Solids and Structures 22, 1986,
doi:10.1016/0020-7683(86)90014-4.
[Gray2002] R. W. Gray, The Jitterbug Motion, author manuscript, September, 2002.
[Yang2024] A. Yang, Mathlib.LinearAlgebra.Dimension.RankNullity, Mathlib4, file copyright year,
2024.
[KaymakYalcin2023] S. Kaymak and N. Yalcin, On Bigeometric Laplace Integral Transform, Journal
of the Institute of Science and Technology 13(3), 2023, doi:10.21597/jist.1283580.
-/
noncomputable section
namespace CrossMath.Struts
open Rigidity LinearMap Module
variable {x : ℝ}

/-- Every infinitesimal flex of the positive-parameter braced frame comes from a rigid motion of
space. -/
theorem rigid (hx : 0 < x) : SpaceRigid (frame x) bars := by
  intro u hu
  -- Recover three angular velocities from differences at the first three joints. The
  -- translation then matches all components at joint zero.
  let a := (u 0 2 - u 2 2)/4
  let b := (u 0 0 - u 1 0)/(2*(x+1))
  let c := (u 2 0 - u 0 0)/4
  let q : Fin 6 → ℝ :=
    ![u 0 0 - b*(x+1) + 2*c, u 0 1 + a*(x+1), u 0 2 - 2*a,a,b,c]
  have hv : spaceMotion (frame x) q ∈ ker (rigidity (frame x) bars) :=
    spaceMotion_flex _ _ ⟨q,rfl⟩
  -- The residual velocity is still a flex. The next six equalities put it under the pinned
  -- certificate.
  refine ⟨q, Eq.symm (sub_eq_zero.mp (pinned hx _ ((ker _).sub_mem hu hv) ?_ ?_ ?_ ?_ ?_ ?_))⟩
  · change u 0 0 - (u 0 0 - b*(x+1) + 2*c + b*(x+1) - c*2) = 0; ring
  · change u 0 1 - (u 0 1 + a*(x+1) + c*0 - a*(x+1)) = 0; ring
  · change u 0 2 - (u 0 2 - 2*a + a*2 - b*0) = 0; ring
  · change u 2 0 - (u 0 0 - b*(x+1) + 2*c + b*(x+1) - c*(-2)) = 0
    unfold c; ring
  · change u 2 2 - (u 0 2 - 2*a + a*(-2) - b*0) = 0
    unfold a; ring
  · change u 1 0 - (u 0 0 - b*(x+1) + 2*c + b*(-(x+1)) - c*2) = 0
    unfold b; field_simp <;> ring

/-- All thirty constraints are independent and their kernel consists of six dimensions of rigid
motions. -/
theorem full_rank (hx : 0 < x) :
    finrank ℝ (range (rigidity (frame x) bars)) = 30 ∧
    finrank ℝ (ker (rigidity (frame x) bars)) = 6 :=
  space_isostatic _ _ (rigid hx) rfl

/-- After removing the braces, the velocity kernel modulo translations and rotations has
dimension six. -/
theorem internal (hx : 0 < x) :
    finrank ℝ ((ker (rigidity (frame x) unbraced)) ⧸
      (range (spaceMotion (frame x))).comap (ker (rigidity (frame x) unbraced)).subtype) = 6 := by
  have hs : Function.Surjective (rigidity (frame x) bars) := by
    apply range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi, Fintype.card_fin, (full_rank hx).1]
  have hc : Function.Surjective (rigidity (frame x) unbraced) := by
    -- Extend any list of 24 rates by six zero rates. A solution for the full frame realizes the
    -- original list on the shorter one.
    intro f
    obtain ⟨u,hu⟩ := hs (Fin.append f (0 : Fin 6 → ℝ))
    refine ⟨u, ?_⟩
    funext b
    have eq := congrFun hu (Fin.castAdd 6 b)
    rw [Fin.append_left] at eq
    exact eq
  have hk := (rigidity (frame x) unbraced).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hc, finrank_top, finrank_pi, Fintype.card_fin, site_dimension] at hk
  -- The rigid motion map depends only on the joint positions. Its image is the full kernel
  -- before removing the braces.
  have hm := (full_rank hx).2
  rw [le_antisymm (rigid hx) (spaceMotion_flex _ _)] at hm
  -- View that same image as a subspace of the larger kernel and subtract its dimension.
  have hd := ((range (spaceMotion (frame x))).comap
    (ker (rigidity (frame x) unbraced)).subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe (spaceMotion_flex _ _)).finrank_eq, hm] at hd
  omega

/-- At frequency one, twelve times the elasticity gives a total response of twenty.
Three halves of this total gives the rank of the braced system. -/
theorem rank_response (hx : 0 < x) :
    (finrank ℝ (range (rigidity (frame x) bars)) : ℝ) =
      3/2 * 12 * Frequency.elasticity 1 := by
  rw [(full_rank hx).1]; norm_num [Frequency.elasticity]

end CrossMath.Struts
