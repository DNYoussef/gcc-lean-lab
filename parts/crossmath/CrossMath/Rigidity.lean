import Synergetics.Tetravolume
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

/-!
# Rigidity of pin-jointed bars

We use the first-order equations in W. Whiteley, *Rigidity and Scene Analysis*,
§60.1. A bar constrains the derivative of its squared length. Each bar gives
one row, possibly dependent on the others. The finite rhombus motion is
proved separately. Source links refer to the supplied Fuller ledger.
-/

noncomputable section
namespace CrossMath.Rigidity
open Module LinearMap

abbrev Sites (n d : ℕ) := Fin n → Fin d → ℝ
abbrev Bars (n m : ℕ) := Fin m → Fin n × Fin n

variable {n d m : ℕ}

/-- Half the first-order change in squared length. -/
def rate (p u : Sites n d) (i j : Fin n) : ℝ :=
  ∑ k, (p i k - p j k) * (u i k - u j k)

def lengthSq (p : Sites n d) (i j : Fin n) : ℝ :=
  ∑ k, (p i k - p j k)^2

/-- An exact expansion, including the second-order term. -/
theorem length_expansion (p u : Sites n d) (i j : Fin n) (t : ℝ) :
    lengthSq (p + t • u) i j =
      lengthSq p i j + 2*t * rate p u i j + t^2 * lengthSq u i j := by
  simp only [lengthSq, rate, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The rigidity matrix, viewed as a linear map on velocities. -/
def rigidity (p : Sites n d) (e : Bars n m) : Sites n d →ₗ[ℝ] (Fin m → ℝ) where
  toFun u b := rate p u (e b).1 (e b).2
  map_add' u v := by
    funext b
    simp only [Pi.add_apply, rate, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  map_smul' t u := by
    funext b
    simp only [rate, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

theorem flex_iff (p u : Sites n d) (e : Bars n m) :
    u ∈ ker (rigidity p e) ↔ ∀ b, rate p u (e b).1 (e b).2 = 0 :=
  mem_ker.trans ⟨fun h b => congrFun h b, fun h => funext h⟩

theorem site_dimension (n d : ℕ) : finrank ℝ (Sites n d) = n*d := by
  unfold Sites
  rw [finrank_pi_fintype]
  simp [finrank_pi]

/-- The linear constraints leave at least nd − m independent velocities. -/
theorem maxwell_bound (p : Sites n d) (e : Bars n m) :
    n*d ≤ m + finrank ℝ (ker (rigidity p e)) := by
  have hr := (range (rigidity p e)).finrank_le
  rw [finrank_pi, Fintype.card_fin] at hr
  rw [← site_dimension, ← (rigidity p e).finrank_range_add_finrank_ker]
  exact Nat.add_le_add_right hr _

/-- After removing a k-parameter family of rigid motions, the number of
internal infinitesimal degrees of freedom is at least nd − m − k. -/
theorem internal_bound (p : Sites n d) (e : Bars n m) {k : ℕ}
    (T : (Fin k → ℝ) →ₗ[ℝ] Sites n d) (hT : range T ≤ ker (rigidity p e)) :
    n*d ≤ m + k + finrank ℝ ((ker (rigidity p e)) ⧸
      (range T).comap (ker (rigidity p e)).subtype) := by
  have h := ((range T).comap (ker (rigidity p e)).subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe hT).finrank_eq] at h
  have ht := T.finrank_range_le
  rw [finrank_pi, Fintype.card_fin] at ht
  have hm := maxwell_bound p e
  omega

/-- Counting can disprove first-order rigidity without genericity assumptions. -/
theorem too_few_bars (p : Sites n d) (e : Bars n m) {k : ℕ}
    (T : (Fin k → ℝ) →ₗ[ℝ] Sites n d) (hlt : m + k < n*d) :
    ¬ ker (rigidity p e) ≤ range T := by
  intro h
  have ht := (Submodule.finrank_mono h).trans T.finrank_range_le
  rw [finrank_pi, Fintype.card_fin] at ht
  have hm := maxwell_bound p e
  omega

/-- Translation (a₀,a₁) plus angular speed a₂. -/
def planeMotion (p : Sites n 2) : (Fin 3 → ℝ) →ₗ[ℝ] Sites n 2 where
  toFun a i := ![a 0 - a 2 * p i 1, a 1 + a 2 * p i 0]
  map_add' a b := by
    funext i j
    fin_cases j <;> simp <;> ring
  map_smul' t a := by
    funext i j
    fin_cases j <;> simp <;> ring

theorem planeMotion_flex (p : Sites n 2) (e : Bars n m) :
    range (planeMotion p) ≤ ker (rigidity p e) := by
  rintro _ ⟨a, rfl⟩
  rw [flex_iff]
  intro b
  simp [rate, Fin.sum_univ_two, planeMotion]
  ring

def PlaneRigid (p : Sites n 2) (e : Bars n m) : Prop :=
  ker (rigidity p e) ≤ range (planeMotion p)

/-- Covers every closed polygon, even if its placement is singular, and
also every other planar framework with the same number of bars as joints.
See syn1_06-C39, syn1_11-C39 and explainer_01-C1. -/
theorem polygon_flexible (p : Sites n 2) (e : Bars n n) (hn : 4 ≤ n) :
    ¬ PlaneRigid p e :=
  too_few_bars p e (planeMotion p) (by omega)

theorem polygon_internal (p : Sites n 2) (e : Bars n n) :
    n - 3 ≤ finrank ℝ ((ker (rigidity p e)) ⧸
      (range (planeMotion p)).comap (ker (rigidity p e)).subtype) := by
  have h := internal_bound p e _ (planeMotion_flex p e)
  omega

def triangle : Bars 3 3 := ![(0,1), (0,2), (1,2)]

/-- Signed double area. -/
def det2 (p : Sites 3 2) : ℝ :=
  (p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)

theorem triangle_flex (p u : Sites 3 2) :
    u ∈ ker (rigidity p triangle) ↔
    rate p u 0 1 = 0 ∧ rate p u 0 2 = 0 ∧ rate p u 1 2 = 0 := by
  rw [flex_iff]
  constructor
  · exact fun h => ⟨h 0, h 1, h 2⟩
  · rintro ⟨hab, hac, hbc⟩ i
    fin_cases i
    · exact hab
    · exact hac
    · exact hbc

private theorem perpendicular {a b x y : ℝ} (hne : a ≠ 0 ∨ b ≠ 0)
    (h : a*x + b*y = 0) : ∃ w, x = -w*b ∧ y = w*a := by
  rcases hne with ha | hb
  · refine ⟨y/a, ?_, ?_⟩
    · field_simp
      linear_combination h
    · exact (div_mul_cancel₀ _ ha).symm
  · refine ⟨-(x/b), ?_, ?_⟩
    · rw [neg_neg, div_mul_cancel₀ _ hb]
    · field_simp
      linear_combination h

private theorem pinned_third {p u : Sites 3 2} (hd : det2 p ≠ 0)
    (hu : u ∈ ker (rigidity p triangle)) (h0 : u 0 = 0) (h1 : u 1 = 0) :
    u 2 = 0 := by
  obtain ⟨_, h02, h12⟩ := (triangle_flex p u).mp hu
  simp only [rate, Fin.sum_univ_two, h0, h1, Pi.zero_apply] at h02 h12
  funext i
  apply mul_left_cancel₀ hd
  fin_cases i
  · change det2 p * u 2 0 = det2 p * 0
    unfold det2
    linear_combination (p 2 1 - p 1 1)*h02 - (p 2 1 - p 0 1)*h12
  · change det2 p * u 2 1 = det2 p * 0
    unfold det2
    linear_combination (p 2 0 - p 0 0)*h12 - (p 2 0 - p 1 0)*h02

theorem triangle_rigid {p : Sites 3 2} (hd : det2 p ≠ 0) : PlaneRigid p triangle := by
  intro u hu
  have h01 := ((triangle_flex p u).mp hu).1
  rw [rate, Fin.sum_univ_two] at h01
  have hn : p 1 0 - p 0 0 ≠ 0 ∨ p 1 1 - p 0 1 ≠ 0 := by
    by_contra! h
    exact hd (by simp [det2, h.1, h.2])
  obtain ⟨w,hx,hy⟩ := perpendicular (x := u 1 0 - u 0 0) (y := u 1 1 - u 0 1) hn
    (by linear_combination h01)
  let a : Fin 3 → ℝ := ![u 0 0 + w*p 0 1, u 0 1 - w*p 0 0, w]
  have h0 : (u - planeMotion p a) 0 = 0 := by
    funext j
    fin_cases j <;> simp [planeMotion, a]
  have h1 : (u - planeMotion p a) 1 = 0 := by
    funext j
    fin_cases j <;> simp [planeMotion, a]
    · linear_combination hx
    · linear_combination hy
  have h2 := pinned_third hd ((ker (rigidity p triangle)).sub_mem hu
    (planeMotion_flex p triangle ⟨a,rfl⟩)) h0 h1
  refine ⟨a, Eq.symm (sub_eq_zero.mp ?_)⟩
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem first_pair_separated {p : Sites 3 2}
    (hr : PlaneRigid p triangle) : p 1 ≠ p 0 := by
  intro hp
  have hv : ∃ x y : ℝ, (p 1 0 - p 2 0) * x + (p 1 1 - p 2 1) * y = 0 ∧
      (x ≠ 0 ∨ y ≠ 0) := by
    by_cases h : p 1 0 - p 2 0 = 0
    · exact ⟨1,0,by simp [h], Or.inl one_ne_zero⟩
    · exact ⟨-(p 1 1 - p 2 1),p 1 0 - p 2 0,by ring,Or.inr h⟩
  obtain ⟨x,y,he,hn⟩ := hv
  let u : Sites 3 2 := ![0, ![x,y], 0]
  have hu : u ∈ ker (rigidity p triangle) := by
    rw [triangle_flex]
    refine ⟨?_, ?_, ?_⟩
    · simp [rate, hp]
    · simp [rate, u, Matrix.cons_val_two]
    · simpa [rate, Fin.sum_univ_two, u, Matrix.cons_val_two] using he
  obtain ⟨a,ha⟩ := hr hu
  have h : u 1 = u 0 := by
    rw [← ha]
    simp [planeMotion, hp]
  rcases hn with hx | hy
  · exact hx (congrFun h 0)
  · exact hy (congrFun h 1)

/-- Degenerate placements are included in the converse, even coincident
joints. Loss of first-order rigidity need not give a finite flex. -/
theorem triangle_rigid_iff (p : Sites 3 2) : PlaneRigid p triangle ↔ det2 p ≠ 0 := by
  refine ⟨fun hr hd => ?_, triangle_rigid⟩
  have hp := first_pair_separated hr
  let u : Sites 3 2 := ![0,0,![-(p 1 1 - p 0 1),p 1 0 - p 0 0]]
  have hu : u ∈ ker (rigidity p triangle) := by
    rw [triangle_flex]
    unfold det2 at hd
    refine ⟨?_,?_,?_⟩
    · simp [rate, u]
    · simp [rate, Fin.sum_univ_two, u, Matrix.cons_val_two]
      linear_combination hd
    · simp [rate, Fin.sum_univ_two, u, Matrix.cons_val_two]
      linear_combination hd
  obtain ⟨a, ha⟩ := hr hu
  have h (i j) := congrFun (congrFun ha i) j
  have hx : a 2 * (p 1 0 - p 0 0) = 0 := by
    have h11 : a 1 + a 2 * p 1 0 = 0 := h 1 1
    have h01 : a 1 + a 2 * p 0 0 = 0 := h 0 1
    linear_combination h11 - h01
  have hw : a 2 = 0 := by
    by_contra hn
    apply hp
    funext j
    fin_cases j
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hn)
    · have hy : a 2 * (p 1 1 - p 0 1) = 0 := by
        have h10 : a 0 - a 2 * p 1 1 = 0 := h 1 0
        have h00 : a 0 - a 2 * p 0 1 = 0 := h 0 0
        linear_combination h00 - h10
      exact sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hn)
  have he : u 2 = u 0 := by
    rw [← ha]
    simp [planeMotion, hw]
  apply hp
  funext j
  fin_cases j
  · exact sub_eq_zero.mp (congrFun he 1)
  · exact sub_eq_zero.mp (neg_eq_zero.mp (congrFun he 0))

/-! ## A finite flex through the square -/

def fourCycle : Bars 4 4 := ![(0,1), (1,2), (2,3), (3,0)]

/-- Rational parametrization of the moving side, with square at t = 1. -/
def rhombus (t : ℝ) : Sites 4 2 :=
  let x := (1 - t^2) / (1 + t^2)
  let y := 2*t / (1 + t^2)
  ![![0,0], ![1,0], ![1+x,y], ![x,y]]

theorem rhombus_continuous : Continuous rhombus := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [rhombus, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    fun_prop (disch := intro x; positivity)

theorem rhombus_square : rhombus 1 = ![![0,0],![1,0],![1,1],![0,1]] := by
  norm_num [rhombus]

theorem rhombus_bars (t : ℝ) (i : Fin 4) :
    lengthSq (rhombus t) (fourCycle i).1 (fourCycle i).2 = 1 := by
  have h : (1 + t^2) ≠ 0 := by positivity
  fin_cases i <;>
    norm_num [lengthSq, Fin.sum_univ_two, rhombus, fourCycle,
      Matrix.cons_val_two, Matrix.cons_val_three] <;> field_simp <;> ring

theorem rhombus_diagonal (t : ℝ) :
    lengthSq (rhombus t) 0 2 = 4 / (1+t^2) := by
  have h : (1 + t^2) ≠ 0 := by positivity
  norm_num [lengthSq, Fin.sum_univ_two, rhombus, Matrix.cons_val_two]
  field_simp <;> ring

/-- Distinct positive parameters give genuinely different shapes. -/
theorem rhombus_changes {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    lengthSq (rhombus t) 0 2 < lengthSq (rhombus s) 0 2 := by
  rw [rhombus_diagonal, rhombus_diagonal]
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)

/-! ## Spatial frameworks and the regular reference tetrahedron -/

/-- Translation plus the cross product of angular velocity with position. -/
def spaceMotion (p : Sites n 3) : (Fin 6 → ℝ) →ₗ[ℝ] Sites n 3 where
  toFun a i := ![a 0 + a 4*p i 2 - a 5*p i 1,
    a 1 + a 5*p i 0 - a 3*p i 2, a 2 + a 3*p i 1 - a 4*p i 0]
  map_add' a b := by
    funext i j
    fin_cases j <;> simp [Matrix.cons_val_two] <;> ring
  map_smul' t a := by
    funext i j
    fin_cases j <;> simp [Matrix.cons_val_two] <;> ring

theorem spaceMotion_flex (p : Sites n 3) (e : Bars n m) :
    range (spaceMotion p) ≤ ker (rigidity p e) := by
  rintro _ ⟨a, rfl⟩
  rw [flex_iff]
  intro b
  simp [rate, Fin.sum_univ_three, spaceMotion, Matrix.cons_val_two]
  ring

def SpaceRigid (p : Sites n 3) (e : Bars n m) : Prop :=
  ker (rigidity p e) ≤ range (spaceMotion p)

theorem space_bar_count (p : Sites n 3) (e : Bars n m) (h : SpaceRigid p e) :
    n*3 ≤ m + 6 :=
  le_of_not_gt fun hlt => too_few_bars p e _ hlt h

/-- At equality in the bar count, first-order rigidity forces all
rows to be independent and exactly six velocities to be free. -/
theorem space_isostatic (p : Sites n 3) (e : Bars n m) (hr : SpaceRigid p e)
    (he : n*3 = m + 6) :
    finrank ℝ (range (rigidity p e)) = m ∧ finrank ℝ (ker (rigidity p e)) = 6 := by
  have ht := (Submodule.finrank_mono hr).trans (spaceMotion p).finrank_range_le
  rw [finrank_pi, Fintype.card_fin] at ht
  have hm := maxwell_bound p e
  have hd := (rigidity p e).finrank_range_add_finrank_ker
  rw [site_dimension] at hd
  omega

open Synergetics

theorem lengthSq_reference (i j : Fin 4) :
    lengthSq reference i j = 2 * edgeSq (reference i) (reference j) := by
  rw [lengthSq, Fin.sum_univ_three, edgeSq]
  ring

def tetraBars : Bars 4 6 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

theorem tetraBars_complete (i j : Fin 4) (h : i < j) :
    ∃ b, tetraBars b = (i,j) := by
  revert i j
  unfold tetraBars
  decide

private theorem cons5 {α : Type} (x : α) (u : Fin 5 → α) :
    Matrix.vecCons x u 5 = u 4 := rfl

/-- Solve the six scalar equations at the supplied reference sites. -/
theorem reference_rigid : SpaceRigid reference tetraBars := by
  intro u hu
  rw [flex_iff] at hu
  have h01 := hu 0
  have h02 := hu 1
  have h03 := hu 2
  have h12 := hu 3
  have h13 := hu 4
  have h23 := hu 5
  norm_num [rate, Fin.sum_univ_three, tetraBars, reference, v, w, z, apex,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, cons5] at h01 h02 h03 h12 h13 h23
  refine ⟨![u 0 0, u 1 1, u 2 2, u 1 2 - u 2 2, u 2 0 - u 0 0, u 0 1 - u 1 1], ?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spaceMotion, reference, v, w, z, apex, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, cons5] <;> linarith!

/-- Source syn1_03-C15. Twelve coordinate velocities decompose into six
independent constraints and six rigid motions. -/
theorem reference_count :
    finrank ℝ (Sites 4 3) = 12 ∧
    finrank ℝ (range (rigidity reference tetraBars)) = 6 ∧
    finrank ℝ (ker (rigidity reference tetraBars)) = 6 ∧
    ker (rigidity reference tetraBars) = range (spaceMotion reference) := by
  obtain ⟨hr,hk⟩ := space_isostatic _ _ reference_rigid rfl
  exact ⟨site_dimension 4 3,hr,hk,le_antisymm reference_rigid (spaceMotion_flex _ _)⟩

/-! ## Dimension balance, changes of unit and polyhedral counts -/

/-- The exact rank-nullity balance underlying Maxwell's count. The last
quotient records the dimension lost to dependent bar equations. -/
theorem dimension_balance (p : Sites n d) (e : Bars n m) {k : ℕ}
    (T : (Fin k → ℝ) →ₗ[ℝ] Sites n d) (hT : range T ≤ ker (rigidity p e)) :
    finrank ℝ ((ker (rigidity p e)) ⧸ (range T).comap (ker (rigidity p e)).subtype)
      + finrank ℝ (range T) + m =
    n*d + finrank ℝ ((Fin m → ℝ) ⧸ range (rigidity p e)) := by
  have h := ((range T).comap (ker (rigidity p e)).subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe hT).finrank_eq] at h
  have hq := (range (rigidity p e)).finrank_quotient_add_finrank
  rw [finrank_pi, Fintype.card_fin] at hq
  have hd := (rigidity p e).finrank_range_add_finrank_ker
  rw [site_dimension] at hd
  omega

/-- Translate and change length units, allowing reflections through the
origin as well. The velocity coordinates in the kernel stay unchanged. -/
def rescale (p : Sites n d) (r : ℝ) (t : Fin d → ℝ) : Sites n d :=
  fun i k => t k + r * p i k

theorem rescale_rate (p u : Sites n d) (r : ℝ) (t : Fin d → ℝ) (i j : Fin n) :
    rate (rescale p r t) u i j = r * rate p u i j := by
  rw [rate, rate, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold rescale
  ring

theorem rescale_ker (p : Sites n d) (e : Bars n m) {r : ℝ} (hr : r ≠ 0)
    (t : Fin d → ℝ) :
    ker (rigidity (rescale p r t) e) = ker (rigidity p e) := by
  ext u
  simp only [flex_iff, rescale_rate, mul_eq_zero, hr, false_or]

theorem rescale_spaceMotion (p : Sites n 3) {r : ℝ} (hr : r ≠ 0) (t : Point) :
    range (spaceMotion (rescale p r t)) = range (spaceMotion p) := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    refine ⟨![a 0 + a 4*t 2 - a 5*t 1, a 1 + a 5*t 0 - a 3*t 2,
      a 2 + a 3*t 1 - a 4*t 0, r*a 3, r*a 4, r*a 5], ?_⟩
    funext i j
    fin_cases j <;> simp [spaceMotion, rescale, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, cons5] <;> ring
  · rintro _ ⟨a,rfl⟩
    refine ⟨![a 0 - a 4/r*t 2 + a 5/r*t 1, a 1 - a 5/r*t 0 + a 3/r*t 2,
      a 2 - a 3/r*t 1 + a 4/r*t 0, a 3/r, a 4/r, a 5/r], ?_⟩
    funext i j
    fin_cases j <;> simp [spaceMotion, rescale, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, cons5] <;> field_simp <;> ring

theorem rescale_rigid_iff (p : Sites n 3) (e : Bars n m) {r : ℝ} (hr : r ≠ 0)
    (t : Point) : SpaceRigid (rescale p r t) e ↔ SpaceRigid p e := by
  rw [SpaceRigid, SpaceRigid, rescale_ker p e hr, rescale_spaceMotion p hr]

/-- Source syn1_06-C40. With Euler characteristic two and at least three
sides per face, rigidity forces equality in the face-incidence bound.
The converse requires additional geometric hypotheses. -/
theorem rigid_sphere_counts {f : ℕ} (p : Sites n 3) (e : Bars n m)
    (euler : n + f = m + 2) (inc : 3*f ≤ 2*m) (h : SpaceRigid p e) :
    3*f = 2*m ∧ n*3 = m + 6 ∧
    finrank ℝ (range (rigidity p e)) = m ∧ finrank ℝ (ker (rigidity p e)) = 6 := by
  have := space_bar_count p e h
  exact ⟨by omega, by omega, space_isostatic p e h (by omega)⟩

/-! ## Attaching a joint and bracing the cube -/

/-- Orthogonality to three independent vectors forces zero. The minors in
the proof are the entries of the cofactor matrix. -/
private theorem orthogonal_three {a b c x : Point} (ht : triple a b c ≠ 0)
    (ha : a 0 * x 0 + a 1 * x 1 + a 2 * x 2 = 0)
    (hb : b 0 * x 0 + b 1 * x 1 + b 2 * x 2 = 0)
    (hc : c 0 * x 0 + c 1 * x 1 + c 2 * x 2 = 0) : x = 0 := by
  funext i
  apply mul_left_cancel₀ ht
  fin_cases i
  · change triple a b c * x 0 = triple a b c * 0
    unfold triple
    linear_combination (b 1*c 2 - b 2*c 1)*ha + (c 1*a 2 - c 2*a 1)*hb +
      (a 1*b 2 - a 2*b 1)*hc
  · change triple a b c * x 1 = triple a b c * 0
    unfold triple
    linear_combination (b 2*c 0 - b 0*c 2)*ha + (c 2*a 0 - c 0*a 2)*hb +
      (a 2*b 0 - a 0*b 2)*hc
  · change triple a b c * x 2 = triple a b c * 0
    unfold triple
    linear_combination (b 0*c 1 - b 1*c 0)*ha + (c 0*a 1 - c 1*a 0)*hb +
      (a 0*b 1 - a 1*b 0)*hc

/-- The local 3D vertex-addition step. Three pinned neighbors fix a new
joint whenever their tetrahedron has positive tetravolume. -/
theorem pinned_joint {p u : Sites n 3} {i j k l : Fin n}
    (ht : 0 < tv (p i) (p j) (p k) (p l))
    (hj : u j = 0) (hk : u k = 0) (hl : u l = 0)
    (rj : rate p u j i = 0) (rk : rate p u k i = 0) (rl : rate p u l i = 0) :
    u i = 0 := by
  have hd : triple (p j - p i) (p k - p i) (p l - p i) ≠ 0 := by
    intro h
    simp [tv, orient, h] at ht
  apply orthogonal_three hd
  · simp only [rate, Fin.sum_univ_three, hj, Pi.zero_apply] at rj
    simp only [Pi.sub_apply]
    linear_combination -rj
  · simp only [rate, Fin.sum_univ_three, hk, Pi.zero_apply] at rk
    simp only [Pi.sub_apply]
    linear_combination -rk
  · simp only [rate, Fin.sum_univ_three, hl, Pi.zero_apply] at rl
    simp only [Pi.sub_apply]
    linear_combination -rl

/-- The first four vertices are the alternating (odd parity) corners of
the unit cube, exactly the reference sites. -/
def cube : Sites 8 3 :=
  ![v, w, z, apex, ![0,0,0], ![1,1,0], ![1,0,1], ![0,1,1]]

def cubeBars : Bars 8 12 :=
  ![(0,4),(1,4),(2,4), (0,5),(1,5),(3,5), (0,6),(2,6),(3,6), (1,7),(2,7),(3,7)]

def braced : Bars 8 18 :=
  ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),
    (0,4),(1,4),(2,4), (0,5),(1,5),(3,5), (0,6),(2,6),(3,6), (1,7),(2,7),(3,7)]

theorem braced_contains_edges (b : Fin 12) : braced (Fin.natAdd 6 b) = cubeBars b := by
  fin_cases b <;> rfl

theorem cube_flexible : ¬ SpaceRigid cube cubeBars := by
  intro h
  have := space_bar_count _ _ h
  omega

/-- Six additional bars are necessary for any eight-joint, twelve-bar
framework to become first-order rigid in ambient three-space. -/
theorem min_braces (p : Sites 8 3) {k : ℕ} (e : Bars 8 (12+k)) (h : SpaceRigid p e) :
    6 ≤ k := by
  have := space_bar_count _ _ h
  omega

private theorem corner_volumes :
    0 < tv (cube 4) (cube 0) (cube 1) (cube 2) ∧
    0 < tv (cube 5) (cube 0) (cube 1) (cube 3) ∧
    0 < tv (cube 6) (cube 0) (cube 2) (cube 3) ∧
    0 < tv (cube 7) (cube 1) (cube 2) (cube 3) := by
  change 0 < tv ![0,0,0] v w z ∧ 0 < tv ![1,1,0] v w apex ∧
    0 < tv ![1,0,1] v z apex ∧ 0 < tv ![0,1,1] w z apex
  norm_num [tv, orient, triple, v, w, z, apex, Matrix.cons_val_two]

/-- Pin the alternating tetrahedron. Three independent bars then pin
each remaining corner. -/
private theorem cube_pinned {u : Sites 8 3}
    (hu : u ∈ ker (rigidity cube braced))
    (h0 : u 0 = 0) (h1 : u 1 = 0) (h2 : u 2 = 0) (h3 : u 3 = 0) : u = 0 := by
  rw [flex_iff] at hu
  obtain ⟨d4,d5,d6,d7⟩ := corner_volumes
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact pinned_joint d4 h0 h1 h2 (hu 6) (hu 7) (hu 8)
  · exact pinned_joint d5 h0 h1 h3 (hu 9) (hu 10) (hu 11)
  · exact pinned_joint d6 h0 h2 h3 (hu 12) (hu 13) (hu 14)
  · exact pinned_joint d7 h1 h2 h3 (hu 15) (hu 16) (hu 17)

/-- Source syn1_02-C16 and explainer_02-C62. The specified six diagonals
suffice at this actual cube, with no assumption of generic position. -/
theorem braced_rigid : SpaceRigid cube braced := by
  intro u hu
  have hb := (flex_iff _ _ _).mp hu
  have ht : ![u 0,u 1,u 2,u 3] ∈ ker (rigidity reference tetraBars) := by
    rw [flex_iff]
    intro i
    fin_cases i
    · exact hb 0
    · exact hb 1
    · exact hb 2
    · exact hb 3
    · exact hb 4
    · exact hb 5
  obtain ⟨a,ha⟩ := reference_rigid ht
  refine ⟨a, sub_eq_zero.mp (cube_pinned
    ((ker (rigidity cube braced)).sub_mem (spaceMotion_flex _ _ ⟨a,rfl⟩) hu) ?_ ?_ ?_ ?_)⟩
  · exact sub_eq_zero.mpr (congrFun ha 0)
  · exact sub_eq_zero.mpr (congrFun ha 1)
  · exact sub_eq_zero.mpr (congrFun ha 2)
  · exact sub_eq_zero.mpr (congrFun ha 3)

theorem braced_count :
    finrank ℝ (range (rigidity cube braced)) = 18 ∧
    finrank ℝ (ker (rigidity cube braced)) = 6 :=
  space_isostatic _ _ braced_rigid rfl

/-- The unbraced cube has exactly six internal first-order degrees of freedom.
Surjectivity follows by prescribing zero rates on the six extra diagonals
then restricting to the original bars. -/
theorem cube_internal :
    finrank ℝ ((ker (rigidity cube cubeBars)) ⧸
      (range (spaceMotion cube)).comap (ker (rigidity cube cubeBars)).subtype) = 6 := by
  have hs : Function.Surjective (rigidity cube braced) := by
    apply range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi, Fintype.card_fin, braced_count.1]
  have hc : Function.Surjective (rigidity cube cubeBars) := by
    intro f
    obtain ⟨u,hu⟩ := hs (Fin.append (0 : Fin 6 → ℝ) f)
    refine ⟨u, ?_⟩
    funext b
    have eq := congrFun hu (Fin.natAdd 6 b)
    rw [Fin.append_right] at eq
    change rate cube u (braced (Fin.natAdd 6 b)).1 (braced (Fin.natAdd 6 b)).2 = f b at eq
    rw [braced_contains_edges] at eq
    exact eq
  have hk := (rigidity cube cubeBars).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hc, finrank_top, finrank_pi, Fintype.card_fin, site_dimension] at hk
  have hm := braced_count.2
  rw [le_antisymm braced_rigid (spaceMotion_flex cube braced)] at hm
  have hd := ((range (spaceMotion cube)).comap
    (ker (rigidity cube cubeBars)).subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe (spaceMotion_flex _ _)).finrank_eq, hm] at hd
  omega

end CrossMath.Rigidity
