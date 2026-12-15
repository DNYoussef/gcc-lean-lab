import CrossMath.Struts
import CrossMath.Euler

/-! # Exact ranks before and after the six additional bars. -/
noncomputable section
namespace CrossMath.Struts
open Rigidity LinearMap Module
variable {x : ℝ}

theorem rigid (hx : 0 < x) : SpaceRigid (frame x) bars := by
  intro u hu
  let a := (u 0 2 - u 2 2)/4
  let b := (u 0 0 - u 1 0)/(2*(x+1))
  let c := (u 2 0 - u 0 0)/4
  let q : Fin 6 → ℝ :=
    ![u 0 0 - b*(x+1) + 2*c, u 0 1 + a*(x+1), u 0 2 - 2*a,a,b,c]
  have hv : spaceMotion (frame x) q ∈ ker (rigidity (frame x) bars) :=
    spaceMotion_flex _ _ ⟨q,rfl⟩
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

theorem full_rank (hx : 0 < x) :
    finrank ℝ (range (rigidity (frame x) bars)) = 30 ∧
    finrank ℝ (ker (rigidity (frame x) bars)) = 6 :=
  space_isostatic _ _ (rigid hx) rfl

theorem internal (hx : 0 < x) :
    finrank ℝ ((ker (rigidity (frame x) unbraced)) ⧸
      (range (spaceMotion (frame x))).comap (ker (rigidity (frame x) unbraced)).subtype) = 6 := by
  have hs : Function.Surjective (rigidity (frame x) bars) := by
    apply range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi, Fintype.card_fin, (full_rank hx).1]
  have hc : Function.Surjective (rigidity (frame x) unbraced) := by
    intro f
    obtain ⟨u,hu⟩ := hs (Fin.append f (0 : Fin 6 → ℝ))
    refine ⟨u, ?_⟩
    funext b
    have eq := congrFun hu (Fin.castAdd 6 b)
    rw [Fin.append_left] at eq
    exact eq
  have hk := (rigidity (frame x) unbraced).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hc, finrank_top, finrank_pi, Fintype.card_fin, site_dimension] at hk
  have hm := (full_rank hx).2
  rw [le_antisymm (rigid hx) (spaceMotion_flex _ _)] at hm
  have hd := ((range (spaceMotion (frame x))).comap
    (ker (rigidity (frame x) unbraced)).subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe (spaceMotion_flex _ _)).finrank_eq, hm] at hd
  omega

/-- At the base frequency, 3/2 times the elastic response gives the rank. -/
theorem rank_response (hx : 0 < x) :
    (finrank ℝ (range (rigidity (frame x) bars)) : ℝ) =
      3/2 * 12 * Frequency.elasticity 1 := by
  rw [(full_rank hx).1]; norm_num [Frequency.elasticity]

end CrossMath.Struts
