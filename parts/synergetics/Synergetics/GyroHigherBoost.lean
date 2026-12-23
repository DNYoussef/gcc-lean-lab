import Synergetics.GyroHigherLorentz

/-!
# Lorentz boosts and the rotation in their composition

A boost is a real linear transformation of time and space. It
preserves the Lorentz form and acts on the unit hyperboloid by
Einstein addition. Comparing two boosts with a single boost
identifies the remaining spatial rotation on every vector.

[Kim2011], Remark 2.2, gives the positive-sign boost matrix.
The spatial correction here uses the reciprocal Lorentz factor.
The order of composition in `boost_composition` agrees with the display
on p. 63 of [SuksumranWiboonton2015]. Their reference 12 on p. 74 credits
Ungar. First apply the spatial rotation and then the combined boost.

To prove equality of linear maps on the full space, it suffices
to check all lifted velocities. The proof of `fourVelocity_ext`
writes any vector as a linear combination of two such vectors,
so it also works in infinite-dimensional real inner product
spaces.

References
[Kim2011] Sejong Kim.
Distances of qubit density matrices on Bloch sphere.
Author preprint, 2011. arxiv:1109.6564

[SuksumranWiboonton2015] Teerapong Suksumran and Keng Wiboonton.
Einstein Gyrogroup as a B-loop.
Reports on Mathematical Physics 76, 63-74, 2015. doi:10.1016/S0034-4877(15)30019-7
-/

set_option autoImplicit false
namespace Synergetics.GyroHigher
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The boost along velocity `x`, using the positive time convention. -/
def boost (x : Ball E) : (ℝ × E) →ₗ[ℝ] (ℝ × E) where
  toFun p := (gamma x * (p.1+⟪x.1,p.2⟫),
    p.2 + (gamma x * (p.1+⟪x.1,p.2⟫/(1+inverseGamma x))) • x.1)
  map_add' p q := by
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.snd_add,inner_add_right,mul_add]
      ring
    · simp only [Prod.fst_add,Prod.snd_add,inner_add_right,add_div,mul_add,add_smul]
      abel
  map_smul' r p := by
    apply Prod.ext
    · simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,smul_eq_mul,
        RingHom.id_apply]
      ring
    · simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,smul_eq_mul,
        RingHom.id_apply,smul_add,smul_smul]
      congr 2
      ring

/-- The boost multiplies the adjusted time by the Lorentz factor and corrects the spatial part along the
velocity. -/
theorem boost_val (x : Ball E) (p : ℝ × E) :
    boost x p = (gamma x * (p.1+⟪x.1,p.2⟫),
      p.2 + (gamma x * (p.1+⟪x.1,p.2⟫/(1+inverseGamma x))) • x.1) := rfl

/-- Acting on a lifted velocity implements Einstein addition before lifting. -/
theorem boost_velocity (x y : Ball E) :
    boost x (fourVelocity y) = fourVelocity (einstein x y) := by
  -- Substitute the velocity addition formula and the composed factor before comparing components.
  rw [boost_val,fourVelocity,fourVelocity,gamma_einstein,einstein_val,real_inner_smul_right,
    smul_smul,mul_assoc (gamma x*gamma y),mul_inv_cancel₀ (dot_den_pos x y).ne',mul_one]
  apply Prod.ext
  · simp only [dot]
    ring
  · simp only [dot,smul_add,smul_smul]
    rw [show gamma x * gamma y * inverseGamma x = gamma y by
      unfold gamma
      field_simp [(inverseGamma_pos x).ne',(inverseGamma_pos y).ne']]
    rw [show gamma x * (gamma y+gamma y*⟪x.1,y.1⟫/(1+inverseGamma x)) =
        gamma x*gamma y+gamma x*gamma y*(⟪x.1,y.1⟫/(1+inverseGamma x)) by ring,add_smul]
    abel

/-- The scalar identity cancelling the extra time and spatial terms in the Lorentz pairing. -/
private theorem boost_algebra (r t u v w : ℝ) (hr : 0 < r) :
    ((1/r)*(t+u))*((1/r)*(v+w)) -
      ((1/r)*(v+w/(1+r))*u + (1/r)*(t+u/(1+r))*w +
        ((1/r)*(t+u/(1+r)))*((1/r)*(v+w/(1+r)))*(1-r^2)) = t*v := by
  have h : 0 < 1+r := by positivity
  field_simp [hr.ne',h.ne'] <;> ring

/-- Applying the same boost to two vectors preserves their Lorentz product. -/
theorem boost_lorentz (x : Ball E) (p q : ℝ × E) :
    lorentz (boost x p) (boost x q) = lorentz p q := by
  -- Eliminate the speed squared using the reciprocal factor.
  have h : ⟪x.1,x.1⟫ = 1 - (inverseGamma x)^2 := by rw [inverseGamma_sq,sub_sub_cancel]
  simp only [lorentz,boost_val,gamma,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm x.1 p.2,h]
  linarith only [boost_algebra (inverseGamma x) p.1 ⟪x.1,p.2⟫ q.1 ⟪x.1,q.2⟫ (inverseGamma_pos x)]

/-- Unit future-directed velocities determine a linear map. The proof
also applies when the spatial dimension is zero or infinite. -/
theorem fourVelocity_ext {f g : (ℝ × E) →ₗ[ℝ] (ℝ × E)}
    (h : ∀ v : Ball E, f (fourVelocity v) = g (fourVelocity v)) : f = g := by
  -- Rescale each lift to a vector with time component one.
  have slope (v : Ball E) : f (1,v.1) = g (1,v.1) := by
    have he : (1,v.1) = (gamma v)⁻¹ • fourVelocity v := by
      rw [fourVelocity]
      apply Prod.ext
      · exact (inv_mul_cancel₀ (gamma_pos v).ne').symm
      · exact (inv_smul_smul₀ (gamma_pos v).ne' v.1).symm
    rw [he,map_smul,map_smul,h]
  apply LinearMap.ext
  intro p
  -- Divide the spatial part by a scalar strictly larger than its norm.
  let r := ‖p.2‖+1
  have hr : 0 < r := by unfold r; positivity
  have hv : ⟪r⁻¹ • p.2,r⁻¹ • p.2⟫ < (1:ℝ) := by
    rw [real_inner_self_eq_norm_sq,sq_lt_one_iff₀ (norm_nonneg _),
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),← div_eq_inv_mul,div_lt_one hr]
    exact lt_add_one _
  let v : Ball E := ⟨r⁻¹ • p.2,hv⟩
  -- Use the time axis for the remaining component.
  have hp : p = (p.1-r) • (1,(origin : Ball E).1) + r • (1,v.1) := by
    apply Prod.ext
    · change p.1 = (p.1-r)*1+r*1
      ring
    · change p.2 = (p.1-r) • (0:E) + r • (r⁻¹ • p.2)
      rw [smul_zero,zero_add,smul_inv_smul₀ hr.ne']
  rw [hp,map_add,map_add,map_smul,map_smul,map_smul,map_smul,slope,slope]

/-- The boost at the opposite velocity undoes the original boost. -/
theorem boost_inverse (x : Ball E) (p : ℝ × E) : boost (opposite x) (boost x p) = p := by
  -- Prove the composite is the identity by testing it on lifted velocities.
  have h : (boost (opposite x)).comp (boost x) = LinearMap.id := by
    apply fourVelocity_ext
    intro v
    rw [LinearMap.comp_apply,LinearMap.id_apply,boost_velocity,boost_velocity]
    have hc : einstein (opposite x) (einstein x v) = v := by
      apply doubling.symm.injective
      change scale (1/2) _ = scale (1/2) _
      rw [half_einstein,half_einstein,← scale_neg_one,← scale_mul,
        mul_neg_one,← opposite_scale,left_cancel_add]
    rw [hc]
  exact DFunLike.congr_fun h p

/-- Pair a boost with its opposite as a real linear equivalence. -/
def boostEquiv (x : Ball E) : (ℝ × E) ≃ₗ[ℝ] (ℝ × E) where
  toLinearMap := boost x
  invFun := boost (opposite x)
  left_inv := boost_inverse x
  right_inv := fun p => by
    have h := boost_inverse (opposite x) p
    rw [opposite_opposite] at h
    exact h

/-- The spatial gyration in Einstein coordinates fixes time. -/
def spatialRotation (x y : Ball E) : (ℝ × E) →ₗ[ℝ] (ℝ × E) :=
  LinearMap.prodMap LinearMap.id
    (rotation (scale (1/2) x) (scale (1/2) y)).toLinearEquiv.toLinearMap

/-- The rotation acts on the spatial velocity by the Einstein gyration and leaves its Lorentz factor
unchanged. -/
theorem spatialRotation_velocity (x y z : Ball E) :
    spatialRotation x y (fourVelocity z) = fourVelocity (einsteinGyr x y z) := by
  have he : gamma (einsteinGyr x y z) = gamma z := by
    rw [gamma,gamma,inverseGamma,inverseGamma,einsteinGyr,gyr_inner]
  rw [fourVelocity,fourVelocity,he]
  exact Prod.ext rfl (turn_smul _ _ _ _)

/-- Two consecutive boosts factor as a spatial rotation followed by
the single boost with Einstein-composed velocity. -/
theorem boost_composition (x y : Ball E) :
    (boost x).comp (boost y) = (boost (einstein x y)).comp (spatialRotation x y) := by
  -- After restricting to lifted velocities, gyroassociativity supplies the rotation.
  apply fourVelocity_ext
  intro z
  rw [LinearMap.comp_apply,LinearMap.comp_apply,boost_velocity,boost_velocity,
    spatialRotation_velocity,boost_velocity,einstein_gyroassociative]

end
end Synergetics.GyroHigher
