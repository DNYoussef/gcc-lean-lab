import Synergetics.Tetravolume
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Infinitesimal rigidity of frameworks and planar polygons

Each bar is a bilateral constraint on the squared distance of its endpoints.
An infinitesimal flex is a velocity in the kernel of the linearized constraints.
A nonzero element of that kernel need not extend to a finite motion.
-/
set_option autoImplicit false
noncomputable section
namespace Synergetics.Rigidity

open Module
abbrev Pose (n d : ℕ) := Fin n → Fin d → ℝ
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

theorem rates_apply (p u : Pose n d) (b : Bars n e) (j : Fin e) :
    rates p b u j =
      ∑ i, (p (b j).1 i - p (b j).2 i) * (u (b j).1 i - u (b j).2 i) := rfl

/-- Exact polynomial identity for each squared length. -/
theorem bar_expansion (p u : Pose n d) (b : Bars n e) (j : Fin e) (t : ℝ) :
    squareLength (p + t • u) b j = squareLength p b j +
      2*t * rates p b u j + t^2 * squareLength u b j := by
  simp only [squareLength,rates_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

abbrev Motions (p : Pose n d) (b : Bars n e) := LinearMap.ker (rates p b)
abbrev Strains (p : Pose n d) (b : Bars n e) := LinearMap.range (rates p b)

theorem velocity_dim (n d : ℕ) : finrank ℝ (Pose n d) = n*d := by
  unfold Pose
  rw [finrank_pi_fintype]
  simp [finrank_pi]

theorem rank_nullity (p : Pose n d) (b : Bars n e) :
    finrank ℝ (Strains p b) + finrank ℝ (Motions p b) = n*d :=
  (rates p b).finrank_range_add_finrank_ker.trans (velocity_dim n d)

theorem rank_le_bars (p : Pose n d) (b : Bars n e) :
    finrank ℝ (Strains p b) ≤ e := by
  simpa only [finrank_pi, Fintype.card_fin] using (Strains p b).finrank_le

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
    have hz : Strains p b ≤ LinearMap.ker f := by
      rintro _ ⟨u,rfl⟩
      exact LinearMap.mem_ker.mpr (h u)
    exact ⟨(Strains p b).liftQ f hz,(Strains p b).liftQ_mkQ f hz⟩
  · rintro ⟨σ,rfl⟩ u
    have h : (Strains p b).mkQ (rates p b u) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact ⟨u,rfl⟩
    rw [LinearMap.comp_apply,h,map_zero]

theorem stress_dim (p : Pose n d) (b : Bars n e) :
    finrank ℝ (Stress p b) + finrank ℝ (Strains p b) = e := by
  unfold Stress
  rw [finrank_linearMap,finrank_self,mul_one,
    Submodule.finrank_quotient_add_finrank,finrank_pi,Fintype.card_fin]

/-- Number of independent internal first-order motions. The map R
parametrizes ambient translations and rotations. -/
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
  have h₃ := Submodule.finrank_mono h
  unfold internal
  omega

/-- A witness is an actual bar-preserving velocity outside the image of R. -/
def Flexible (p : Pose n d) (b : Bars n e) (R : (Fin k → ℝ) →ₗ[ℝ] Pose n d) : Prop :=
  ∃ u : Pose n d, rates p b u = 0 ∧ ¬ ∃ a, R a = u

theorem flexible_of_count (p : Pose n d) (b : Bars n e) (R : (Fin k → ℝ) →ₗ[ℝ] Pose n d)
    (h : e+k < n*d) : Flexible p b R := by
  by_contra hn
  have he : Motions p b ≤ LinearMap.range R := by
    intro u hu
    by_contra hne
    exact hn ⟨u,LinearMap.mem_ker.mp hu,hne⟩
  have h₁ := Submodule.finrank_mono he
  have h₂ := rank_nullity p b
  have h₃ := rank_le_bars p b
  have h₄ := R.finrank_range_le
  rw [finrank_pi, Fintype.card_fin] at h₄
  omega

theorem rigid_of_onto {p : Pose n d} {b : Bars n e} {R : (Fin k → ℝ) →ₗ[ℝ] Pose n d}
    (hr : LinearMap.range R ≤ Motions p b)
    (hi : Function.Injective R) (hs : Function.Surjective (rates p b))
    (he : e+k = n*d) : Motions p b = LinearMap.range R := by
  have h₁ := rank_nullity p b
  rw [rank_of_onto hs] at h₁
  symm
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

theorem plane_motion_preserves (p : Pose n 2) (b : Bars n e) :
    LinearMap.range (planeMotion p) ≤ Motions p b := by
  rintro _ ⟨a,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext j
  rw [rates_apply,Fin.sum_univ_two]
  change (p (b j).1 0 - p (b j).2 0) *
           (a 0 - a 2 * p (b j).1 1 - (a 0 - a 2 * p (b j).2 1)) +
         (p (b j).1 1 - p (b j).2 1) *
           (a 1 + a 2 * p (b j).1 0 - (a 1 + a 2 * p (b j).2 0)) = 0
  ring

theorem plane_motion_injective {p : Pose n 2} {i j : Fin n} (h : p i ≠ p j) :
    Function.Injective (planeMotion p) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have x (l : Fin n) : a 0 - a 2 * p l 1 = 0 := congrFun (congrFun ha l) 0
  have y (l : Fin n) : a 1 + a 2 * p l 0 = 0 := congrFun (congrFun ha l) 1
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
  have ha0 : a 0 = 0 := by simpa [ha2] using x i
  have ha1 : a 1 = 0 := by simpa [ha2] using y i
  funext l
  fin_cases l
  · exact ha0
  · exact ha1
  · exact ha2

theorem planar_deficit (p : Pose n 2) (b : Bars n e) (h : e+3 < 2*n) :
    Flexible p b (planeMotion p) :=
  flexible_of_count _ _ _ (by omega)

/-- Cyclic indexing joins the last vertex back to zero. -/
def polygonBars (n : ℕ) [NeZero n] : Bars n n := fun i => (i,i+1)

/-- The conclusion holds even for self-intersecting or degenerate placements. -/
theorem polygon_flexible {n : ℕ} [NeZero n] (hn : 4 ≤ n) (p : Pose n 2) :
    Flexible p (polygonBars n) (planeMotion p) :=
  planar_deficit p _ (by omega)

def area2 (x y : Fin 2 → ℝ) : ℝ := x 0 * y 1 - x 1 * y 0

/-- All consecutive triples are noncollinear. -/
def Bent {n : ℕ} [NeZero n] (p : Pose n 2) : Prop :=
  ∀ i, area2 (p i - p (i+1)) (p i - p (i-1)) ≠ 0

private def assignRate (x y : Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  ![s * y 1 / area2 x y, -s * y 0 / area2 x y]

private theorem assignRate_spec {x y : Fin 2 → ℝ} (h : area2 x y ≠ 0) (s : ℝ) :
    x 0 * assignRate x y s 0 + x 1 * assignRate x y s 1 = s ∧
    y 0 * assignRate x y s 0 + y 1 * assignRate x y s 1 = 0 := by
  simp only [assignRate,Matrix.cons_val_zero,Matrix.cons_val_one]
  constructor
  · field_simp
    unfold area2
    ring
  · field_simp <;> ring

/-- Assign each outgoing rate at its tail, keeping the incoming rate zero
there. This proves independence of all n bar constraints. -/
theorem polygon_onto {n : ℕ} [NeZero n] {p : Pose n 2} (h : Bent p) :
    Function.Surjective (rates p (polygonBars n)) := by
  intro s
  let u : Pose n 2 := fun i => assignRate (p i - p (i+1)) (p i - p (i-1)) (s i)
  refine ⟨u,?_⟩
  funext i
  have a : (p i 0 - p (i+1) 0) * u i 0 + (p i 1 - p (i+1) 1) * u i 1 = s i :=
    (assignRate_spec (h i) (s i)).1
  have b : (p (i+1) 0 - p (i+1-1) 0) * u (i+1) 0 +
      (p (i+1) 1 - p (i+1-1) 1) * u (i+1) 1 = 0 :=
    (assignRate_spec (h (i+1)) (s (i+1))).2
  rw [add_sub_cancel_right] at b
  simp only [rates_apply,Fin.sum_univ_two,polygonBars]
  linarith only [a,b]

private theorem bent_injective {n : ℕ} [NeZero n] {p : Pose n 2} (h : Bent p) :
    Function.Injective (planeMotion p) := by
  apply plane_motion_injective (i := 0) (j := 0+1)
  intro heq
  apply h 0
  rw [heq,sub_self]
  simp [area2]

/-- For a loop with no straight corners the number of internal infinitesimal
motions is exactly n minus three. -/
theorem polygon_dimensions {n : ℕ} [NeZero n] {p : Pose n 2} (h : Bent p) :
    finrank ℝ (Strains p (polygonBars n)) = n ∧
    finrank ℝ (Motions p (polygonBars n)) = n ∧
    internal p (polygonBars n) (planeMotion p) = n-3 := by
  have hr := rank_of_onto (polygon_onto h)
  have hk := rank_nullity p (polygonBars n)
  refine ⟨hr,by omega,?_⟩
  unfold internal
  rw [LinearMap.finrank_range_of_inj (bent_injective h),finrank_pi,Fintype.card_fin]
  omega

theorem triangle_bent {p : Pose 3 2}
    (h : area2 (p 1 - p 0) (p 2 - p 0) ≠ 0) : Bent p := by
  intro i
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

/-- For every noncollinear triangle the only infinitesimal motions
are translations and rotations, with a unique choice of parameters. -/
theorem triangle_rigid {p : Pose 3 2}
    (h : area2 (p 1 - p 0) (p 2 - p 0) ≠ 0) :
    Motions p (polygonBars 3) = LinearMap.range (planeMotion p) :=
  rigid_of_onto (plane_motion_preserves _ _) (bent_injective (triangle_bent h))
    (polygon_onto (triangle_bent h)) rfl

end Synergetics.Rigidity
end
