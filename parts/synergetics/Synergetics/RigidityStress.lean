import Synergetics.RigiditySpace

/-!
# Equilibrium stresses, second-order motions and universal rigidity

All bars in this model constrain equality of squared lengths. Two distinct
stress criteria are proved. An equilibrium stress that is positive on first-order
flexes outside the range of R obstructs their continuation to second order.
The sufficient condition for universal rigidity uses an equilibrium stress with
nonnegative scalar energy. It assumes every scalar field of zero energy agrees
with an affine function on the reference sites.
Together with the direction condition these hypotheses force congruence for
every equivalent realization in any dimension.

Apply a stress to the second derivative of each bar constraint.
At equilibrium the acceleration terms cancel. The remaining
energy must vanish. A first-order flex of strictly positive energy
therefore admits no acceleration satisfying the second-order equations.
Here the range of R is the chosen comparison space. See [ConnellyWhiteley1996],
Theorem 4.4.1, for the tensegrity version of `prestress_second_order`.

For `universal_of_stress` compare [ConnellyGortler2015], Theorem 4.1.
Here the affine description of zero energy is an explicit assumption.
The direction test makes the length change vanish on all vectors.
In the four-site example the midpoint can move across a side to
first order, yet its vertical motion fails the second-order test.

References
[ConnellyWhiteley1996] Robert Connelly and Walter Whiteley.
Second-Order Rigidity and Prestress Stability for Tensegrity Frameworks.
SIAM Journal on Discrete Mathematics 9, 453-491, 1996. doi:10.1137/S0895480192229236

[ConnellyGortler2015] Robert Connelly and Steven Gortler.
Iterative Universal Rigidity.
Preprint, version 2, 2015. arxiv:1401.7029
-/
set_option autoImplicit false
noncomputable section
namespace Synergetics.Rigidity

variable {n d e k D : ℕ}
/-- A linear combination of the entries indexed by bars. -/
abbrev BarFunctional (e : ℕ) := (Fin e → ℝ) →ₗ[ℝ] ℝ

/-- Equilibrium is the zero virtual work condition from zero_work_iff. -/
def Equilibrium (p : Pose n d) (b : Bars n e) (σ : BarFunctional e) : Prop :=
  ∀ u, σ (rates p b u) = 0

/-- Velocity and acceleration satisfy the first two orders of every bar equation. -/
def SecondOrder (p : Pose n d) (b : Bars n e) (u a : Pose n d) : Prop :=
  rates p b u = 0 ∧ rates p b a + squareLength u b = 0

/-- The two equations arise from the coefficients of t and t squared
in the exact length polynomial for a quadratic trajectory. -/
theorem acceleration_expansion (p u a : Pose n d) (b : Bars n e) (j : Fin e) (t : ℝ) :
    squareLength (p + t • u + (t^2/2) • a) b j =
    squareLength p b j + 2*t * rates p b u j +
      t^2 * (rates p b a j + squareLength u b j) +
      t^3 * rates u b a j + t^4/4 * squareLength a b j := by
  simp only [squareLength,rates_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- An equilibrium stress evaluates to zero on the squared velocity differences of a second-order
motion. -/
theorem stress_obstruction {p u a : Pose n d} {b : Bars n e} {σ : BarFunctional e}
    (he : Equilibrium p b σ) (ha : SecondOrder p b u a) :
    σ (squareLength u b) = 0 := by
  -- Apply the stress to eliminate acceleration by equilibrium.
  have h := congrArg σ ha.2
  rw [map_add,he,map_zero,zero_add] at h
  exact h

/-- One equilibrium stress works for every first-order flex outside the range of R.
The caller can choose the rigid velocities as this range. -/
def PrestressStable (p : Pose n d) (b : Bars n e) (R : (Fin k → ℝ) →ₗ[ℝ] Pose n d) : Prop :=
  ∃ σ : BarFunctional e, Equilibrium p b σ ∧
    ∀ u, rates p b u = 0 → u ∉ LinearMap.range R → 0 < σ (squareLength u b)

/-- The velocity of every second-order motion belongs to the supplied motion space. -/
def SecondOrderRigid (p : Pose n d) (b : Bars n e) (R : (Fin k → ℝ) →ₗ[ℝ] Pose n d) : Prop :=
  ∀ u a, SecondOrder p b u a → u ∈ LinearMap.range R

/-- Prestress stability implies second-order rigidity for bilateral bars. -/
theorem prestress_second_order {p : Pose n d} {b : Bars n e}
    {R : (Fin k → ℝ) →ₗ[ℝ] Pose n d} (h : PrestressStable p b R) :
    SecondOrderRigid p b R := by
  obtain ⟨σ,he,hpos⟩ := h
  intro u a hu
  by_contra hne
  exact (ne_of_gt (hpos u hu.1 hne)) (stress_obstruction he hu)

/-- The scalar stress form evaluates squared differences along each edge. -/
def scalarEnergy (b : Bars n e) (σ : BarFunctional e) (x : Fin n → ℝ) : ℝ :=
  σ (fun j => (x (b j).1 - x (b j).2)^2)

/-- The stress energy is nonnegative for every scalar assignment to vertices. -/
def StressPSD (b : Bars n e) (σ : BarFunctional e) : Prop :=
  ∀ x, 0 ≤ scalarEnergy b σ x

/-- A zero-energy scalar field must be affine on the original placement. -/
def AffineKernel (p : Pose n d) (b : Bars n e) (σ : BarFunctional e) : Prop :=
  ∀ x, scalarEnergy b σ x = 0 →
    ∃ c : ℝ, ∃ L : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ i, x i = c + L (p i)

/-- A quadratic form vanishing on all bar directions must vanish everywhere.
Only the diagonal evaluation of each bilinear form enters. -/
def NoConic (p : Pose n d) (b : Bars n e) : Prop :=
  ∀ B : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ,
    (∀ j, B (p (b j).1 - p (b j).2) (p (b j).1 - p (b j).2) = 0) →
    ∀ x, B x x = 0

/-- Squared distance of two sites, summed over the coordinates of their placement. -/
def distanceSq (p : Pose n d) (i j : Fin n) : ℝ := ∑ r, (p i r - p j r)^2

/-- Equivalent lengths force every pairwise squared distance in any dimension. -/
def Universal (p : Pose n d) (b : Bars n e) : Prop :=
  ∀ (D : ℕ) (q : Pose n D), squareLength q b = squareLength p b →
    ∀ i j, distanceSq q i j = distanceSq p i j

/-- A placement's stress energy splits into the scalar energies of its coordinate functions. -/
theorem energy_sum (q : Pose n D) (b : Bars n e) (σ : BarFunctional e) :
    σ (squareLength q b) = ∑ r, scalarEnergy b σ (fun i => q i r) := by
  have h : squareLength q b =
      ∑ r, (fun j => (q (b j).1 r - q (b j).2 r)^2) := by
    funext j
    rw [Finset.sum_apply]
    rfl
  rw [h,map_sum]
  rfl

/-- At the reference placement the equilibrium stress evaluates to zero on bar lengths squared. -/
theorem equilibrium_energy {p : Pose n d} {b : Bars n e} {σ : BarFunctional e}
    (he : Equilibrium p b σ) : σ (squareLength p b) = 0 := by
  have h : squareLength p b = rates p b p := by
    funext j
    simp only [squareLength,rates_apply,pow_two]
  rw [h,he]

/-- The PSD stress and its affine nullspace force every equivalent
realization to be an affine image of the original one. -/
theorem affine_of_stress {p : Pose n d} {b : Bars n e} {σ : BarFunctional e}
    (he : Equilibrium p b σ) (hn : StressPSD b σ) (hk : AffineKernel p b σ)
    {q : Pose n D} (hq : squareLength q b = squareLength p b) :
    ∃ L : Fin D → (Fin d → ℝ) →ₗ[ℝ] ℝ,
      ∀ r i j, q i r - q j r = L r (p i - p j) := by
  have htotal := equilibrium_energy he
  rw [← hq,energy_sum] at htotal
  -- Nonnegativity forces each summand of the zero total to vanish.
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (s := Finset.univ) (f := fun r : Fin D => scalarEnergy b σ (fun i => q i r))
    (fun _ _ => hn _)).mp htotal
  -- Recover the affine coordinate functions and cancel their constant terms in differences.
  have hx (r : Fin D) : ∃ L : (Fin d → ℝ) →ₗ[ℝ] ℝ,
      ∀ i j, q i r - q j r = L (p i - p j) := by
    obtain ⟨c,L,hl⟩ := hk (fun i => q i r) (hz r (Finset.mem_univ _))
    refine ⟨L,?_⟩
    intro i j
    rw [hl i,hl j,map_sub,add_sub_add_left_eq_sub]
  exact ⟨fun r => Classical.choose (hx r),fun r => Classical.choose_spec (hx r)⟩

/-- Sum the products of matching coordinate functionals on two input vectors. -/
private def gramForm (L : Fin D → (Fin d → ℝ) →ₗ[ℝ] ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  ∑ r, (L r).smulRight (L r)

/-- The quadratic value of the resulting form is a sum of squares. -/
private theorem gram_eval (L : Fin D → (Fin d → ℝ) →ₗ[ℝ] ℝ) (x : Fin d → ℝ) :
    gramForm L x x = ∑ r, (L r x)^2 := by
  simp only [gramForm,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,
    smul_eq_mul,pow_two]

/-- The projection onto one of the input coordinates. -/
private def coordinates (d : ℕ) (r : Fin d) : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj r

/-- If the affine map preserves bar lengths and no nonzero quadratic form
vanishes on all bar directions, it preserves every pairwise distance. -/
theorem congruent_of_affine {p : Pose n d} {b : Bars n e} {q : Pose n D}
    (hc : NoConic p b) (hq : squareLength q b = squareLength p b)
    {L : Fin D → (Fin d → ℝ) →ₗ[ℝ] ℝ}
    (hL : ∀ r i j, q i r - q j r = L r (p i - p j)) :
    ∀ i j, distanceSq q i j = distanceSq p i j := by
  -- Subtract the original squared norm form from the form induced by the image coordinates.
  let B := gramForm L - gramForm (coordinates d)
  have eq (i j : Fin n) :
      B (p i - p j) (p i - p j) = distanceSq q i j - distanceSq p i j := by
    simp only [B,LinearMap.sub_apply,gram_eval,distanceSq,hL,coordinates,
      LinearMap.proj_apply,Pi.sub_apply]
  have he (k : Fin e) :
      B (p (b k).1 - p (b k).2) (p (b k).1 - p (b k).2) = 0 := by
    rw [eq]
    exact sub_eq_zero.mpr (congrFun hq k)
  intro i j
  exact sub_eq_zero.mp ((eq i j).symm.trans (hc B he _))

/-- A sufficient stress certificate for universal rigidity in the bar model. -/
theorem universal_of_stress {p : Pose n d} {b : Bars n e} {σ : BarFunctional e}
    (he : Equilibrium p b σ) (hn : StressPSD b σ)
    (hk : AffineKernel p b σ) (hc : NoConic p b) : Universal p b := by
  intro D q hq
  obtain ⟨L,hL⟩ := affine_of_stress he hn hk hq
  exact congruent_of_affine hc hq hL

/-! ## A singular but universally rigid example

Sites 0, 2 and 3 form a nondegenerate planar triangle. Site 1 is the
midpoint of side 02. Bars 01 and 12 are additional constraints.
-/
/-- Three collinear points at equal spacing and a fourth point above the first. -/
def midpointSites : Pose 4 2 := ![![0,0],![1,0],![2,0],![0,1]]

/-- The original triangle and both halves of its horizontal side. -/
def midpointBars : Bars 4 5 := ![(1,0),(2,1),(2,0),(3,0),(2,3)]

/-- Give each half weight two, the whole side weight minus one and both other bars weight zero. -/
def midpointStress : BarFunctional 5 where
  toFun s := 2*s 0 + 2*s 1 - s 2
  map_add' a b := by simp only [Pi.add_apply]; ring
  map_smul' c a := by simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]; ring

/-- The stress energy is the square of the second difference along the subdivided side. -/
theorem midpoint_energy (x : Fin 4 → ℝ) :
    scalarEnergy midpointBars midpointStress x = (x 0 - 2*x 1 + x 2)^2 := by
  change 2*(x 1-x 0)^2 + 2*(x 2-x 1)^2 - (x 2-x 0)^2 = _
  ring

/-- The squared second difference certifies nonnegative energy. -/
theorem midpoint_psd : StressPSD midpointBars midpointStress := by
  intro x
  rw [midpoint_energy]
  exact sq_nonneg _

/-- The five first-order bar constraints written in plane coordinates. -/
private theorem midpoint_rates (u : Pose 4 2) :
    rates midpointSites midpointBars u =
    ![u 1 0 - u 0 0, u 2 0 - u 1 0, 2*(u 2 0 - u 0 0), u 3 1 - u 0 1,
      2*(u 2 0 - u 3 0) - (u 2 1 - u 3 1)] := by
  funext i
  rw [rates_apply,Fin.sum_univ_two]
  fin_cases i
  · change (1-0)*(u 1 0-u 0 0) + (0-0)*(u 1 1-u 0 1) = u 1 0-u 0 0
    ring
  · change (2-1)*(u 2 0-u 1 0) + (0-0)*(u 2 1-u 1 1) = u 2 0-u 1 0
    ring
  · change (2-0)*(u 2 0-u 0 0) + (0-0)*(u 2 1-u 0 1) = 2*(u 2 0-u 0 0)
    ring
  · change (0-0)*(u 3 0-u 0 0) + (1-0)*(u 3 1-u 0 1) = u 3 1-u 0 1
    ring
  · change (2-0)*(u 2 0-u 3 0) + (0-1)*(u 2 1-u 3 1) =
      2*(u 2 0-u 3 0) - (u 2 1-u 3 1)
    ring

/-- The weighted rates of the three collinear bars cancel for every velocity. -/
theorem midpoint_equilibrium : Equilibrium midpointSites midpointBars midpointStress := by
  intro u
  rw [midpoint_rates]
  change 2*(u 1 0-u 0 0) + 2*(u 2 0-u 1 0) - 2*(u 2 0-u 0 0) = 0
  ring

/-- Moving only the midpoint in the normal direction gives a nontrivial
first-order motion. -/
theorem midpoint_flexible :
    Flexible midpointSites midpointBars (planeMotion midpointSites) := by
  -- Move just the midpoint perpendicularly to its two incident bars.
  let u : Pose 4 2 := ![![0,0],![0,1],![0,0],![0,0]]
  refine ⟨u,?_,?_⟩
  · rw [midpoint_rates]
    funext i
    fin_cases i <;> norm_num [u,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]
  · rintro ⟨a,h⟩
    have h₀ : a 1 + a 2*0 = 0 := congrFun (congrFun h 0) 1
    have h₁ : a 1 + a 2*1 = 1 := congrFun (congrFun h 1) 1
    have h₂ : a 1 + a 2*2 = 0 := congrFun (congrFun h 2) 1
    linarith only [h₀,h₁,h₂]

/-- A flex whose vertical second difference vanishes is a planar rigid motion. -/
private theorem midpoint_trivial (u : Pose 4 2) (hu : rates midpointSites midpointBars u = 0)
    (hd : u 0 1 - 2*u 1 1 + u 2 1 = 0) :
    u ∈ LinearMap.range (planeMotion midpointSites) := by
  rw [midpoint_rates] at hu
  have h₀ : u 1 0 - u 0 0 = 0 := congrFun hu 0
  have h₁ : u 2 0 - u 1 0 = 0 := congrFun hu 1
  have h₃ : u 3 1 - u 0 1 = 0 := congrFun hu 3
  have h₄ : 2*(u 2 0-u 3 0) - (u 2 1-u 3 1) = 0 := congrFun hu 4
  -- Read off the translation at the origin and the angular velocity from the adjacent site.
  refine ⟨![u 0 0,u 0 1,u 1 1-u 0 1],?_⟩
  funext i j
  fin_cases i <;> fin_cases j
  · change u 0 0 - (u 1 1-u 0 1)*0 = u 0 0
    ring
  · change u 0 1 + (u 1 1-u 0 1)*0 = u 0 1
    ring
  · change u 0 0 - (u 1 1-u 0 1)*0 = u 1 0
    linarith
  · change u 0 1 + (u 1 1-u 0 1)*1 = u 1 1
    ring
  · change u 0 0 - (u 1 1-u 0 1)*0 = u 2 0
    linarith
  · change u 0 1 + (u 1 1-u 0 1)*2 = u 2 1
    linarith
  · change u 0 0 - (u 1 1-u 0 1)*1 = u 3 0
    linarith
  · change u 0 1 + (u 1 1-u 0 1)*0 = u 3 1
    linarith

/-- A flex outside the rigid motions has a strictly positive vertical contribution. -/
theorem midpoint_prestress :
    PrestressStable midpointSites midpointBars (planeMotion midpointSites) := by
  refine ⟨midpointStress,midpoint_equilibrium,?_⟩
  intro u hu hn
  -- A zero vertical second difference would put the motion in the excluded subspace.
  have hz : u 0 1 - 2*u 1 1 + u 2 1 ≠ 0 := fun h => hn (midpoint_trivial u hu h)
  rw [energy_sum,Fin.sum_univ_two,midpoint_energy,midpoint_energy]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hz)

/-- The midpoint flex cannot continue to second order outside the rigid motions. -/
theorem midpoint_second_order :
    SecondOrderRigid midpointSites midpointBars (planeMotion midpointSites) :=
  prestress_second_order midpoint_prestress

/-- Vanishing second difference lets one affine function interpolate all four assigned values. -/
theorem midpoint_affine : AffineKernel midpointSites midpointBars midpointStress := by
  intro x hx
  rw [midpoint_energy,sq_eq_zero_iff] at hx
  -- Use the values at the origin and the two unit coordinate points to interpolate.
  refine ⟨x 0,(x 1-x 0) • coordinates 2 0 + (x 3-x 0) • coordinates 2 1,?_⟩
  intro i
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,coordinates,
    LinearMap.proj_apply]
  fin_cases i
  · change x 0 = x 0 + ((x 1-x 0)*0+(x 3-x 0)*0)
    ring
  · change x 1 = x 0 + ((x 1-x 0)*1+(x 3-x 0)*0)
    ring
  · change x 2 = x 0 + ((x 1-x 0)*2+(x 3-x 0)*0)
    linarith
  · change x 3 = x 0 + ((x 1-x 0)*0+(x 3-x 0)*1)
    ring

/-- The horizontal, vertical and sloping bars determine the diagonal of every bilinear form. -/
theorem midpoint_directions : NoConic midpointSites midpointBars := by
  intro B h x
  let a : Fin 2 → ℝ := ![1,0]
  let b : Fin 2 → ℝ := ![0,1]
  have h₀ : midpointSites 1 - midpointSites 0 = a := by
    funext i
    fin_cases i <;> norm_num [midpointSites,a]
  have h₁ : midpointSites 3 - midpointSites 0 = b := by
    funext i
    fin_cases i <;> norm_num [midpointSites,b,Matrix.cons_val_three]
  have h₂ : midpointSites 2 - midpointSites 3 = (2:ℝ) • a - b := by
    funext i
    fin_cases i <;> norm_num [midpointSites,a,b,Matrix.cons_val_two,Matrix.cons_val_three]
  -- The two axis directions remove the pure terms, then the sloping bar removes the mixed term.
  have ha : B a a = 0 := by rw [← h₀]; exact h 0
  have hb : B b b = 0 := by rw [← h₁]; exact h 3
  have hc : B ((2:ℝ) • a - b) ((2:ℝ) • a - b) = 0 := by rw [← h₂]; exact h 4
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,ha,hb] at hc
  have hmix : B a b = -B b a := by linarith only [hc]
  have hx : x = x 0 • a + x 1 • b := by
    funext i
    fin_cases i <;> simp [a,b]
  rw [hx]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,ha,hb,hmix]
  ring

/-- The same bars fix every pairwise distance even if the target
placement uses extra dimensions. -/
theorem midpoint_universal : Universal midpointSites midpointBars :=
  universal_of_stress midpoint_equilibrium midpoint_psd midpoint_affine midpoint_directions

end Synergetics.Rigidity
end
