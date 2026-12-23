import Synergetics.Tetravolume
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Infinitesimal rigidity of frameworks and planar polygons

Each bar is a bilateral constraint on the squared distance of its endpoints.
An infinitesimal flex is a velocity in the kernel of the linearized constraints.
A nonzero element of that kernel need not extend to a finite motion.

The map `rates` records half the first variation of each squared
length. Stresses act on bar readings and vanish on all attainable
ones. The rank calculation for `maxwell_calladine` uses the
dimension of the supplied motion image, which lies in the kernel.
For the usual full dimensions see [ConnellyEtAl2009], section 2.1,
and [OwenPower2010], (1.1).

For a polygon with every consecutive triple noncollinear,
`polygon_dimensions` gives the vertex count minus three as the dimension of the
space of bar-preserving velocities modulo rigid motions. [KapovichMillson1995],
Lemma 2, obtains this dimension for a normalized length map on similarity classes.
Here `polygon_onto`
realizes arbitrary prescribed bar rates by choosing a velocity at each vertex.
Even without this local condition, `polygon_flexible` gives an
infinitesimal flex beyond rigid motion from four vertices onward.

References
[ConnellyEtAl2009] R. Connelly, P. W. Fowler, S. D. Guest, B. Schulze and W. J. Whiteley.
When is a symmetric pin-jointed framework isostatic?.
International Journal of Solids and Structures 46, 762-773, 2009.
doi:10.1016/j.ijsolstr.2008.09.023

[OwenPower2010] J. C. Owen and S. C. Power.
Frameworks, Symmetry and Rigidity.
Preprint, version 2, 2010. arxiv:0812.3785

[KapovichMillson1995] Michael Kapovich and John Millson.
On the moduli space of polygons in the Euclidean plane.
Journal of Differential Geometry 42 (2), 430-464, 1995. doi:10.4310/jdg/1214457237
-/
set_option autoImplicit false
noncomputable section
namespace Synergetics.Rigidity

open Module
/-- One real coordinate vector per labeled joint, used for both positions and velocities. -/
abbrev Pose (n d : ℕ) := Fin n → Fin d → ℝ
/-- An indexed list of endpoint pairs, allowing repeated pairs and coincident endpoints. -/
abbrev Bars (n e : ℕ) := Fin e → Fin n × Fin n

variable {n d e k : ℕ}

/-- Squared length of the bar indexed by j. -/
def squareLength (p : Pose n d) (b : Bars n e) (j : Fin e) : ℝ :=
  ∑ i, (p (b j).1 i - p (b j).2 i)^2

/-- One row per bar. The output is half the linear coefficient of
squared length under a straight displacement. -/
def rates (p : Pose n d) (b : Bars n e) : Pose n d →ₗ[ℝ] (Fin e → ℝ) where
  toFun u j := ∑ i, (p (b j).1 i - p (b j).2 i) * (u (b j).1 i - u (b j).2 i)
  map_add' u v := by
    funext j
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  map_smul' a u := by
    funext j
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Each reading pairs the bar displacement with the corresponding velocity difference. -/
theorem rates_apply (p u : Pose n d) (b : Bars n e) (j : Fin e) :
    rates p b u j =
      ∑ i, (p (b j).1 i - p (b j).2 i) * (u (b j).1 i - u (b j).2 i) := rfl

/-- Exact polynomial identity for each squared length. -/
theorem bar_expansion (p u : Pose n d) (b : Bars n e) (j : Fin e) (t : ℝ) :
    squareLength (p + t • u) b j = squareLength p b j +
      2*t * rates p b u j + t^2 * squareLength u b j := by
  simp only [squareLength,rates_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  -- Expand each coordinate square before collecting powers of time.
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Velocity fields whose bar readings all vanish, including rigid motions. -/
abbrev Motions (p : Pose n d) (b : Bars n e) := LinearMap.ker (rates p b)
/-- The subspace of bar readings realized by velocity fields. -/
abbrev Strains (p : Pose n d) (b : Bars n e) := LinearMap.range (rates p b)

/-- Each joint contributes one free velocity component per coordinate. -/
theorem velocity_dim (n d : ℕ) : finrank ℝ (Pose n d) = n*d := by
  unfold Pose
  rw [finrank_pi_fintype]
  simp [finrank_pi]

/-- The dimensions of attainable readings and bar-preserving velocities sum to the velocity dimension.
-/
theorem rank_nullity (p : Pose n d) (b : Bars n e) :
    finrank ℝ (Strains p b) + finrank ℝ (Motions p b) = n*d :=
  (rates p b).finrank_range_add_finrank_ker.trans (velocity_dim n d)

/-- Each bar supplies at most one independent constraint. -/
theorem rank_le_bars (p : Pose n d) (b : Bars n e) :
    finrank ℝ (Strains p b) ≤ e := by
  simpa only [finrank_pi, Fintype.card_fin] using (Strains p b).finrank_le

/-- If all readings are attainable, the rank equals the number of bars. -/
theorem rank_of_onto {p : Pose n d} {b : Bars n e} (h : Function.Surjective (rates p b)) :
    finrank ℝ (Strains p b) = e := by
  unfold Strains
  rw [LinearMap.range_eq_top.mpr h,finrank_top,finrank_pi,Fintype.card_fin]

/-- Stresses are linear functionals on the quotient of all bar readings
by the subspace attainable from velocity fields. -/
abbrev Stress (p : Pose n d) (b : Bars n e) :=
  ((Fin e → ℝ) ⧸ Strains p b) →ₗ[ℝ] ℝ

/-- A stress does zero virtual work for every velocity, and this property
characterizes exactly the functionals that descend to the quotient. -/
theorem zero_work_iff (p : Pose n d) (b : Bars n e) (f : (Fin e → ℝ) →ₗ[ℝ] ℝ) :
    (∀ u, f (rates p b u) = 0) ↔
    ∃ σ : Stress p b, σ.comp (Strains p b).mkQ = f := by
  constructor
  · intro h
    -- A functional vanishing on attainable readings descends through the quotient.
    have hz : Strains p b ≤ LinearMap.ker f := by
      rintro _ ⟨u,rfl⟩
      exact LinearMap.mem_ker.mpr (h u)
    exact ⟨(Strains p b).liftQ f hz,(Strains p b).liftQ_mkQ f hz⟩
  · rintro ⟨σ,rfl⟩ u
    -- Every attainable reading projects to zero.
    have h : (Strains p b).mkQ (rates p b u) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact ⟨u,rfl⟩
    rw [LinearMap.comp_apply,h,map_zero]

/-- The dimension of the stress space is the codimension of the attainable readings. -/
theorem stress_dim (p : Pose n d) (b : Bars n e) :
    finrank ℝ (Stress p b) + finrank ℝ (Strains p b) = e := by
  unfold Stress
  rw [finrank_linearMap,finrank_self,mul_one,
    Submodule.finrank_quotient_add_finrank,finrank_pi,Fintype.card_fin]

/-- Subtract the dimension of the supplied image from the kernel dimension, truncating
at zero. For an image inside the kernel this gives the dimension of the quotient.
To count internal motions, supply the full space of rigid velocities as that image. -/
def internal (p : Pose n d) (b : Bars n e) (R : (Fin k → ℝ) →ₗ[ℝ] Pose n d) : ℕ :=
  finrank ℝ (Motions p b) - finrank ℝ (LinearMap.range R)

/-- Maxwell–Calladine in additive form. The dimension of the actual
rigid-motion image keeps the identity valid even at degenerate placements. -/
theorem maxwell_calladine (p : Pose n d) (b : Bars n e) (R : (Fin k → ℝ) →ₗ[ℝ] Pose n d)
    (h : LinearMap.range R ≤ Motions p b) :
    internal p b R + finrank ℝ (LinearMap.range R) + e =
      n*d + finrank ℝ (Stress p b) := by
  have h₁ := rank_nullity p b
  have h₂ := stress_dim p b
  -- The inclusion justifies subtracting the actual image dimension in natural numbers.
  have h₃ := Submodule.finrank_mono h
  unfold internal
  omega

/-- A witness is an actual bar-preserving velocity outside the image of R. -/
def Flexible (p : Pose n d) (b : Bars n e) (R : (Fin k → ℝ) →ₗ[ℝ] Pose n d) : Prop :=
  ∃ u : Pose n d, rates p b u = 0 ∧ ¬ ∃ a, R a = u

/-- Too few bars and motion parameters force a preserving velocity outside the supplied image. -/
theorem flexible_of_count (p : Pose n d) (b : Bars n e) (R : (Fin k → ℝ) →ₗ[ℝ] Pose n d)
    (h : e+k < n*d) : Flexible p b R := by
  by_contra hn
  -- Without a witness the whole kernel would lie in the parameter image.
  have he : Motions p b ≤ LinearMap.range R := by
    intro u hu
    by_contra hne
    exact hn ⟨u,LinearMap.mem_ker.mp hu,hne⟩
  -- Bound that image by the number of parameters and the rank by the number of bars.
  have h₁ := Submodule.finrank_mono he
  have h₂ := rank_nullity p b
  have h₃ := rank_le_bars p b
  have h₄ := R.finrank_range_le
  rw [finrank_pi, Fintype.card_fin] at h₄
  omega

/-- At the exact count, independent constraints and independent preserving parameters fill the kernel.
-/
theorem rigid_of_onto {p : Pose n d} {b : Bars n e} {R : (Fin k → ℝ) →ₗ[ℝ] Pose n d}
    (hr : LinearMap.range R ≤ Motions p b)
    (hi : Function.Injective R) (hs : Function.Surjective (rates p b))
    (he : e+k = n*d) : Motions p b = LinearMap.range R := by
  have h₁ := rank_nullity p b
  rw [rank_of_onto hs] at h₁
  symm
  -- Equality of dimensions upgrades the given inclusion to equality.
  apply Submodule.eq_of_le_of_finrank_eq hr
  rw [LinearMap.finrank_range_of_inj hi,finrank_pi,Fintype.card_fin]
  omega

/-- Two translation rates and one angular rate. -/
def planeMotion (p : Pose n 2) : (Fin 3 → ℝ) →ₗ[ℝ] Pose n 2 where
  toFun a i := ![a 0 - a 2 * p i 1, a 1 + a 2 * p i 0]
  map_add' a b := by
    funext i j
    fin_cases j <;> simp [Pi.add_apply] <;> ring
  map_smul' r a := by
    funext i j
    fin_cases j <;> simp [Pi.smul_apply,smul_eq_mul] <;> ring

/-- Translations and infinitesimal rotations preserve every bar to first order. -/
theorem plane_motion_preserves (p : Pose n 2) (b : Bars n e) :
    LinearMap.range (planeMotion p) ≤ Motions p b := by
  rintro _ ⟨a,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext j
  -- Translations cancel in differences and the rotational part pairs to zero.
  rw [rates_apply,Fin.sum_univ_two]
  change (p (b j).1 0 - p (b j).2 0) *
           (a 0 - a 2 * p (b j).1 1 - (a 0 - a 2 * p (b j).2 1)) +
         (p (b j).1 1 - p (b j).2 1) *
           (a 1 + a 2 * p (b j).1 0 - (a 1 + a 2 * p (b j).2 0)) = 0
  ring

/-- Two distinct joint positions determine the three planar motion parameters from their velocities. -/
theorem plane_motion_injective {p : Pose n 2} {i j : Fin n} (h : p i ≠ p j) :
    Function.Injective (planeMotion p) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have x (l : Fin n) : a 0 - a 2 * p l 1 = 0 := congrFun (congrFun ha l) 0
  have y (l : Fin n) : a 1 + a 2 * p l 0 = 0 := congrFun (congrFun ha l) 1
  -- With nonzero rotation rate, the velocity can vanish at both joints only if they coincide.
  have ha2 : a 2 = 0 := by
    by_contra hne
    apply h
    funext l
    apply mul_left_cancel₀ hne
    fin_cases l
    · change a 2 * p i 0 = a 2 * p j 0
      linarith only [y i,y j]
    · change a 2 * p i 1 = a 2 * p j 1
      linarith only [x i,x j]
  -- With no rotation, vanishing velocity at one point removes both translations.
  have ha0 : a 0 = 0 := by simpa [ha2] using x i
  have ha1 : a 1 = 0 := by simpa [ha2] using y i
  funext l
  fin_cases l
  · exact ha0
  · exact ha1
  · exact ha2

/-- Fewer than twice the joint count minus three bars forces internal infinitesimal motion. -/
theorem planar_deficit (p : Pose n 2) (b : Bars n e) (h : e+3 < 2*n) :
    Flexible p b (planeMotion p) :=
  flexible_of_count _ _ _ (by omega)

/-- Cyclic indexing joins the last vertex back to zero. -/
def polygonBars (n : ℕ) [NeZero n] : Bars n n := fun i => (i,i+1)

/-- The conclusion holds even for self-intersecting or degenerate placements. -/
theorem polygon_flexible {n : ℕ} [NeZero n] (hn : 4 ≤ n) (p : Pose n 2) :
    Flexible p (polygonBars n) (planeMotion p) :=
  planar_deficit p _ (by omega)

/-- The signed determinant of two plane vectors. -/
def area2 (x y : Fin 2 → ℝ) : ℝ := x 0 * y 1 - x 1 * y 0

/-- All consecutive triples are noncollinear. -/
def Bent {n : ℕ} [NeZero n] (p : Pose n 2) : Prop :=
  ∀ i, area2 (p i - p (i+1)) (p i - p (i-1)) ≠ 0

/-- For two edges with nonzero determinant, choose a velocity perpendicular to the
second edge with prescribed pairing against the first. -/
private def assignRate (x y : Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  ![s * y 1 / area2 x y, -s * y 0 / area2 x y]

/-- A nonzero determinant makes the two prescribed pairings simultaneous. -/
private theorem assignRate_spec {x y : Fin 2 → ℝ} (h : area2 x y ≠ 0) (s : ℝ) :
    x 0 * assignRate x y s 0 + x 1 * assignRate x y s 1 = s ∧
    y 0 * assignRate x y s 0 + y 1 * assignRate x y s 1 = 0 := by
  simp only [assignRate,Matrix.cons_val_zero,Matrix.cons_val_one]
  constructor
  -- Clear the nonzero determinant before computing the dot products.
  · field_simp
    unfold area2
    ring
  · field_simp <;> ring

/-- Assign each outgoing rate at its tail, keeping the incoming rate zero
there. This proves independence of all n bar constraints. -/
theorem polygon_onto {n : ℕ} [NeZero n] {p : Pose n 2} (h : Bent p) :
    Function.Surjective (rates p (polygonBars n)) := by
  intro s
  -- Prescribe the outgoing contribution at each tail while killing its incoming contribution.
  let u : Pose n 2 := fun i => assignRate (p i - p (i+1)) (p i - p (i-1)) (s i)
  refine ⟨u,?_⟩
  funext i
  have a : (p i 0 - p (i+1) 0) * u i 0 + (p i 1 - p (i+1) 1) * u i 1 = s i :=
    (assignRate_spec (h i) (s i)).1
  -- At the head of this same bar the assigned velocity contributes zero.
  have b : (p (i+1) 0 - p (i+1-1) 0) * u (i+1) 0 +
      (p (i+1) 1 - p (i+1-1) 1) * u (i+1) 1 = 0 :=
    (assignRate_spec (h (i+1)) (s (i+1))).2
  rw [add_sub_cancel_right] at b
  simp only [rates_apply,Fin.sum_univ_two,polygonBars]
  linarith only [a,b]

/-- The local determinant condition gives two distinct joints and hence independent planar motions. -/
private theorem bent_injective {n : ℕ} [NeZero n] {p : Pose n 2} (h : Bent p) :
    Function.Injective (planeMotion p) := by
  apply plane_motion_injective (i := 0) (j := 0+1)
  intro heq
  -- A collapsed first edge would give a zero determinant.
  apply h 0
  rw [heq,sub_self]
  simp [area2]

/-- For a polygon with no three consecutive vertices collinear, the dimension of the
infinitesimal motion space modulo rigid motions is n minus three. -/
theorem polygon_dimensions {n : ℕ} [NeZero n] {p : Pose n 2} (h : Bent p) :
    finrank ℝ (Strains p (polygonBars n)) = n ∧
    finrank ℝ (Motions p (polygonBars n)) = n ∧
    internal p (polygonBars n) (planeMotion p) = n-3 := by
  have hr := rank_of_onto (polygon_onto h)
  have hk := rank_nullity p (polygonBars n)
  refine ⟨hr,by omega,?_⟩
  unfold internal
  -- Subtract the three independent rigid motions from the full kernel dimension.
  rw [LinearMap.finrank_range_of_inj (bent_injective h),finrank_pi,Fintype.card_fin]
  omega

/-- One nonzero area determinant supplies the local condition at all three vertices. -/
theorem triangle_bent {p : Pose 3 2}
    (h : area2 (p 1 - p 0) (p 2 - p 0) ≠ 0) : Bent p := by
  intro i
  -- Cycling the triangle preserves its signed area.
  have e : area2 (p i - p (i+1)) (p i - p (i-1)) = area2 (p 1 - p 0) (p 2 - p 0) := by
    fin_cases i
    · change area2 (p 0-p 1) (p 0-p 2) = _
      simp only [area2,Pi.sub_apply]
      ring
    · change area2 (p 1-p 2) (p 1-p 0) = _
      simp only [area2,Pi.sub_apply]
      ring
    · change area2 (p 2-p 0) (p 2-p 1) = _
      simp only [area2,Pi.sub_apply]
      ring
  exact ne_of_eq_of_ne e h

/-- The only infinitesimal motions of a noncollinear triangle are translations and rotations. -/
theorem triangle_rigid {p : Pose 3 2}
    (h : area2 (p 1 - p 0) (p 2 - p 0) ≠ 0) :
    Motions p (polygonBars 3) = LinearMap.range (planeMotion p) :=
  rigid_of_onto (plane_motion_preserves _ _) (bent_injective (triangle_bent h))
    (polygon_onto (triangle_bent h)) rfl

end Synergetics.Rigidity
end
