import CrossMath.Paths
import CrossMath.Units
import CrossMath.Rigidity

/-!
# Exact constraints and first-order constraints

Changing an observation by a bijection preserves equality. Under ordinary
differentiation a zero derivative of that bijection can erase the linearized
constraint. Transporting the calculus as well preserves the decoded derivative.

# Two ways to measure a change of length

The exact test `exact_iff` uses only injectivity on each bar. The ordinary derivative test
`sensor_iff` instead requires a nonzero sensor derivative at each initial squared length. A
global inverse is unnecessary for this second test. With the squared lengths of
[GortlerEtAl2010], Definition 1.5, the Jacobian gives twice the local bar rates. The scalar
chain rule rescales its rows [EbnerEtAl2019]. Positive squared lengths allow the logarithm
[HughesEtAl2018].

In `spurious_flex` the endpoints start at zero and one and move with velocities zero and one.
The squared length has initial derivative two. Cubing its residual gives derivative zero, even
though only zero residual can pass the exact constraint. Compare the cubic inequality in
[Bindel2024], Section 6.1.4.2.

For the same readout, `two_readings` also computes a derivative in the sense of
[GrossmanKatz1972], Section 6.9. Decode the output, differentiate and encode the result. In the
one-bar example the encoded eight comes from the slope two of the decoded residual.
The ordinary derivative of the cubed residual itself is zero.

References
[GrossmanKatz1972] M. Grossman and R. Katz, Non-Newtonian Calculus, Lee Press, 1972,
isbn:0912938013.
[GortlerEtAl2010] S. J. Gortler, A. D. Healy and D. P. Thurston, Characterizing Generic Global
Rigidity, American Journal of Mathematics 132, 897-939, 2010, arXiv:0710.0926.
[Bindel2024] D. Bindel, Numerical Methods for Data Science, Cornell, spring 2024 draft project,
2024.
[EbnerEtAl2019] G. Ebner, S. Gouezel, Y. Kudryashov and Y. Zhao,
Mathlib.Analysis.Calculus.Deriv.Comp, Mathlib, file copyright year, 2019.
[HughesEtAl2018] C. Hughes, A. P. Sudhir, J. Lo and C. Sonne,
Mathlib.Analysis.SpecialFunctions.Log.Deriv, Mathlib, file copyright year, 2018.
-/
noncomputable section
namespace CrossMath.Covariance
open GK Rigidity ContextPath

variable {A B C : Type} {n d m : ℕ}

/-- Convert a reading through the common real parameter of its two scales. -/
def change (α : Scale A) (β : Scale B) : Path A B := ofEquiv (α.symm.trans β)

/-- Acting on a family converts the value at each index. -/
theorem action (α : Scale A) (β : Scale B) (T : Type) (f : T → A) :
    (change α β).action T f = GK.convert α β ∘ f := rfl

/-- The images of all marked real values determine the path uniquely. -/
theorem marked (α : Scale A) (β : Scale B) (q : Path A B) :
    q.action ℝ α = β ↔ q = change α β := by
  constructor
  · intro h
    apply ContextPath.ext
    funext x
    -- Every input has a real parameter, so agreement on the marked values covers the carrier.
    obtain ⟨t,rfl⟩ := α.surjective x
    rw [action_is_pointwise] at h
    change q.map (α t) = β (α.symm (α t))
    rw [Equiv.symm_apply_apply]
    exact congrFun h t
  · rintro rfl
    funext t
    change β (α.symm (α t)) = β t
    rw [Equiv.symm_apply_apply]

/-- Conversion through an intermediate scale cancels its decoding and encoding. -/
theorem cycle (α : Scale A) (β : Scale B) (γ : Scale C) :
    seq (change α β) (change β γ) = change α γ := by
  apply ContextPath.ext
  funext x
  rw [seq_map]
  change γ (β.symm (β (α.symm x))) = γ (α.symm x)
  rw [Equiv.symm_apply_apply]

/-- A change of unit can act nontrivially on the very same real carrier. -/
theorem units_not_cast (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (h : u ≠ v) (e : ℝ = ℝ) :
    change (Units.units u hu) (Units.units v hv) ≠ ofEquiv (Equiv.cast e) := by
  rw [Equiv.cast_refl]
  intro he
  have x := congrArg (fun q : Path ℝ ℝ => q.map 1) he
  change (1*u)/v = 1 at x
  exact h (by rw [one_mul, div_eq_iff hv.ne', one_mul] at x; exact x)

/-- Exact equality is independent of differentiability. -/
theorem exact_iff (p q : Sites n d) (e : Bars n m) (φ : Fin m → Scale A) :
    (∀ b, φ b (lengthSq p (e b).1 (e b).2) = φ b (lengthSq q (e b).1 (e b).2)) ↔
    (∀ b, lengthSq p (e b).1 (e b).2 = lengthSq q (e b).1 (e b).2) :=
  forall_congr' fun b => (φ b).injective.eq_iff

/-- Track one squared length during straight motion at constant velocity. -/
def along (p u : Sites n d) (i j : Fin n) (t : ℝ) := lengthSq (p+t • u) i j

/-- Time zero recovers the original squared length. -/
@[simp] theorem at_zero (p u : Sites n d) (i j : Fin n) :
    along p u i j 0 = lengthSq p i j := by simp [along]

/-- The initial derivative of squared length is twice the bar rate. -/
theorem along_deriv (p u : Sites n d) (i j : Fin n) :
    HasDerivAt (along p u i j) (2*rate p u i j) 0 := by
  have hd := ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (rate p u i j)).const_add
    (lengthSq p i j)).add (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (lengthSq u i j))
  -- The term quadratic in time cannot contribute to the derivative at zero.
  rw [show along p u i j = fun t => lengthSq p i j + 2*t*rate p u i j +
    t^2 * lengthSq u i j from funext (length_expansion p u i j)]
  simpa using hd

/-- Each bar may have a different sensor. -/
theorem sensor_iff (p u : Sites n d) (e : Bars n m)
    (φ : Fin m → ℝ → ℝ) (s : Fin m → ℝ)
    (hd : ∀ b, HasDerivAt (φ b) (s b) (lengthSq p (e b).1 (e b).2))
    (hn : ∀ b, s b ≠ 0) :
    (∀ b, HasDerivAt (φ b ∘ along p u (e b).1 (e b).2) 0 0) ↔
      u ∈ LinearMap.ker (rigidity p e) := by
  rw [flex_iff]
  apply forall_congr'
  intro b
  have hb := hd b
  rw [← at_zero p u] at hb
  -- The sensor derivative multiplies the corresponding bar rate. Its nonvanishing permits
  -- cancellation.
  have h := hb.comp 0 (along_deriv p u _ _)
  constructor
  · intro h0
    simpa only [mul_eq_zero, hn b, false_or, two_ne_zero] using h.unique h0
  · intro he
    simpa [he] using h

/-- Taking logarithms preserves the linearized constraints when every initial squared length is
positive. -/
theorem log_sensor (p u : Sites n d) (e : Bars n m)
    (hp : ∀ b, 0 < lengthSq p (e b).1 (e b).2) :
    (∀ b, HasDerivAt (Real.log ∘ along p u (e b).1 (e b).2) 0 0) ↔
      u ∈ LinearMap.ker (rigidity p e) :=
  sensor_iff p u e (fun _ => Real.log) (fun b => (lengthSq p (e b).1 (e b).2)⁻¹)
    (fun b => Real.hasDerivAt_log (hp b).ne') (fun b => inv_ne_zero (hp b).ne')

/-- Cubing the residual leaves the exact constraint unchanged, but every velocity
passes the first-order test if we keep ordinary output differentiation. -/
theorem flat_sensor (p u : Sites n d) (i j : Fin n) :
    (∀ t, (along p u i j t - lengthSq p i j)^3 = 0 ↔
      along p u i j t = lengthSq p i j) ∧
    HasDerivAt (fun t => (along p u i j t - lengthSq p i j)^3) 0 0 := by
  refine ⟨fun t => by simp [sub_eq_zero], ?_⟩
  simpa using ((along_deriv p u i j).sub_const (lengthSq p i j)).pow 3

/-- A stretching motion of one bar passes the ordinary derivative test on the cubed residual. -/
theorem spurious_flex :
    let p : Sites 2 1 := ![![0],![1]]
    let e : Bars 2 1 := ![(0,1)]
    p ∉ LinearMap.ker (rigidity p e) ∧
      ∀ b, HasDerivAt (fun t => (along p p (e b).1 (e b).2 t -
        lengthSq p (e b).1 (e b).2)^3) 0 0 := by
  dsimp only
  refine ⟨?_,fun b => (flat_sensor _ _ _ _).2⟩
  rw [flex_iff]
  intro h
  have h0 := h 0
  norm_num [rate] at h0

/-- Transporting the output calculus preserves the kernel test on bar rates. -/
theorem transported (p u : Sites n d) (e : Bars n m) (φ : Fin m → Scale A) :
    (∀ b, HasD classical (φ b) (GK.transport classical classical classical (φ b)
      (along p u (e b).1 (e b).2)) (φ b 0) 0) ↔ u ∈ LinearMap.ker (rigidity p e) := by
  rw [flex_iff]
  apply forall_congr'
  intro b
  change HasD classical (φ b) _ (GK.convert classical (φ b) 0) (GK.convert classical classical 0) ↔ _
  -- Decode both the measured function and the proposed derivative before testing the ordinary
  -- slope.
  rw [transport_hasD]
  change HasDerivAt (along p u (e b).1 (e b).2) 0 0 ↔ _
  have h := along_deriv p u (e b).1 (e b).2
  exact ⟨fun h0 => by simpa using h.unique h0, fun he => by simpa [he] using h⟩

/-- Use the odd third power as an invertible scale on all real readings. -/
def cubeScale : GK.Scale ℝ := GK.power 3 (by norm_num)

/-- On negative inputs the sign convention still gives the ordinary cube. -/
theorem cubeScale_eq (x : ℝ) : cubeScale x = x^3 := by
  have e (y : ℝ) : y^(3:ℝ) = y^3 := by simpa using Real.rpow_natCast y 3
  rw [cubeScale, GK.power_apply, GK.signedPow]
  split <;> rw [e]
  ring

/-- Differentiate the same cubed residual using two calculi. The ordinary
derivative vanishes. The cubic output calculus encodes the derivative of the
underlying residual. -/
theorem two_readings (p u : Sites n d) (i j : Fin n) :
    let readout := fun t => (along p u i j t - lengthSq p i j)^3
    HasDerivAt readout 0 0 ∧
    HasD classical cubeScale readout ((2*rate p u i j)^3) 0 := by
  refine ⟨(flat_sensor p u i j).2, ?_⟩
  have h : HasD classical classical (fun t => along p u i j t - lengthSq p i j)
      (2*rate p u i j) 0 := (along_deriv p u i j).sub_const _
  -- Transport the derivative of the uncubed residual, including its output value.
  have hd := (transport_hasD classical classical classical cubeScale
    (fun t => along p u i j t - lengthSq p i j) 0 (2*rate p u i j)).mpr h
  rw [← cubeScale_eq (2*rate p u i j)]
  convert hd using 1
  funext t
  exact (cubeScale_eq _).symm

end CrossMath.Covariance
