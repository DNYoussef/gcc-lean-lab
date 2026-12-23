import Synergetics.KissingLP
import Synergetics.PackingVolume

/-!
# The exact kissing number in eight Euclidean dimensions

A family of equal-radius spheres touches one central sphere. The centers
of different outer spheres must be at least a diameter apart. There is
no lattice hypothesis in the upper bound. The lower bound uses E₈.

To read a packing as a spherical code, subtract the central point and divide by the diameter. By
`fromCode_iff`, two outer centers then stay at least a diameter apart exactly when the
corresponding unit directions have dot product at most one half. This uses a positive radius.

The maximum in `kissing_number_eight` is classical [OdlyzkoSloane1979], pp. 210-212, and
[Levenshtein1979], Corollary 1. The upper bound uses polynomial positivity for real unit
vectors. For comparison, the upper bound in [Stapleton2026], Section 5.2, takes a rational table
with explicit nonnegativity hypotheses on polynomial sums. Here the construction for each
smaller size simply chooses that many of the 240 directions.

References
[OdlyzkoSloane1979] A. M. Odlyzko and N. J. A. Sloane, New Bounds on the Number of Unit Spheres
That Can Touch a Unit Sphere in n Dimensions, Journal of Combinatorial Theory A 26, 210-214,
1979, doi:10.1016/0097-3165(79)90074-8.
[Levenshtein1979] V. I. Levenshtein, On bounds for packings in n-dimensional Euclidean space,
Doklady Akademii Nauk SSSR 245, 1299-1303, 1979.
[Stapleton2026] M. Drake Stapleton, SpherePackingDelsarteLaw.lean, omega-principia, Section 5.2,
2026. See kissing_upper_d8 at commit c5f11df2f71bcfb9ebfa9eb9ebaaaeb06e45236c.
-/
set_option autoImplicit false
namespace Synergetics.Packing
open RationalTrig
noncomputable section

/-- The eight real coordinates carry Euclidean distance. -/
abbrev Space8 := EuclideanSpace ℝ (Fin 8)

/-- Each outer center is one diameter from the central point. Distinct indices must give centers
at least one diameter apart. -/
def Kisses (c : Space8) (r : ℝ) {n : ℕ} (u : Fin n → Space8) : Prop :=
  (∀ i, dist (u i) c = 2*r) ∧ ∀ i j, i ≠ j → 2*r ≤ dist (u i) (u j)

/-- Multiply a direction by the diameter and translate it to the given central point. -/
def fromCode (c : Space8) (r : ℝ) (u : Fin 8 → ℝ) : Space8 :=
  (WithLp.equiv 2 (Fin 8 → ℝ)).symm fun i => c i + 2*r*u i

/-- Translation cancels in a squared distance. Scaling contributes the square of the diameter. -/
theorem fromCode_sq (c : Space8) (r : ℝ) (u v : Fin 8 → ℝ) :
    dist (fromCode c r u) (fromCode c r v) ^ 2 =
      (2*r)^2*(q u+q v-2*(u ⬝ᵥ v)) := by
  rw [EuclideanSpace.dist_eq,Real.sq_sqrt (by positivity)]
  simp only [q,dotProduct,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Real.dist_eq,sq_abs]
  change (c i+2*r*u i - (c i+2*r*v i))^2 = _
  ring

/-- For a positive radius the packing conditions are equivalent to unit lengths and an upper
bound of one half on pairwise dot products. -/
theorem fromCode_iff {c : Space8} {r : ℝ} (hr : 0 < r) {n : ℕ} (u : Fin n → Fin 8 → ℝ) :
    Kisses c r (fun i => fromCode c r (u i)) ↔
    (∀ i, q (u i) = 1) ∧ (∀ i j, i ≠ j → u i ⬝ᵥ u j ≤ 1/2) := by
  have orig : fromCode c r 0 = c := by
    ext i
    change c i+2*r*0 = c i
    ring
  -- The zero vector maps to the central point, so it tests the length of each radius vector.
  have norm (i : Fin n) : dist (fromCode c r (u i)) c = 2*r ↔ q (u i) = 1 := by
    have eq := fromCode_sq c r (u i) 0
    rw [orig,show q (0 : Fin 8 → ℝ) = 0 by simp [q],dotProduct_zero] at eq
    simp only [add_zero,mul_zero,sub_zero] at eq
    constructor
    · intro e
      rw [e] at eq
      exact mul_left_cancel₀ (by positivity : (2*r)^2 ≠ 0) (by simpa using eq.symm)
    · intro e
      rw [e,mul_one] at eq
      nlinarith [dist_nonneg (x := fromCode c r (u i)) (y := c)]
  unfold Kisses
  simp only [norm]
  refine and_congr_right fun h => ?_
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_
  rw [← sq_le_sq₀ (by positivity : 0 ≤ 2*r) dist_nonneg,fromCode_sq,h,h]
  conv => lhs; lhs; rw [← mul_one ((2*r)^2)] -- cancel only the common positive scale
  constructor
  · intro e
    have k := (le_of_mul_le_mul_left e (by positivity : 0 < (2*r)^2))
    linarith
  · intro e
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

/-- For any center and positive radius, each finite size from zero through 240 occurs and no
larger size does. -/
theorem kissing_number_eight (c : Space8) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (∃ u : Fin n → Space8, Kisses c r u) ↔ n ≤ 240 := by
  constructor
  · rintro ⟨u,h⟩
    -- Remove the common translation and scale before applying the spherical code bound.
    let v : Fin n → Fin 8 → ℝ := fun i j => (u i j-c j)/(2*r)
    have eq : (fun i => fromCode c r (v i)) = u := by
      funext i
      ext j
      change c j+2*r*((u i j-c j)/(2*r)) = u i j
      rw [mul_div_cancel₀ _ (by positivity : 2*r ≠ 0)]
      ring
    have code := (fromCode_iff (c := c) hr v).mp (eq.symm ▸ h)
    simpa only [Fintype.card_fin] using kissing_eight v code.1 code.2
  · intro hn
    obtain ⟨p,hp,h⟩ := E8.kissing_lower
    -- The first n indices of the full configuration suffice. Restriction preserves separation.
    let f : Fin n → Fin 240 := Fin.castLE hn
    refine ⟨_,(fromCode_iff (c := c) hr (fun i => p (f i))).mpr ⟨fun i => hp _,?_⟩⟩
    intro i j ne
    exact h _ _ (fun e => ne (Fin.ext (congrArg (fun u : Fin 240 => u.val) e)))

end
end Synergetics.Packing
