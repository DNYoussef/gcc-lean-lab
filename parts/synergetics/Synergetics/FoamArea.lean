import Synergetics.KelvinTiling
import Synergetics.RationalTrig

/-!
# Comparing the facet areas of deformed Kelvin cells

A cofactor frame gives the three oriented face directions after a linear
deformation. Compare it with an orthonormal frame obtained by Gram–Schmidt.
The sum of their diagonal pairings is at least three at unit determinant.
Pairing all four body diagonals cancels every off-diagonal term. Consequently
the square faces and hexagonal faces have simultaneous sharp lower bounds.
-/

set_option autoImplicit false
namespace Synergetics.Kelvin.Area
open RationalTrig
noncomputable section

def len (x : Point) := Real.sqrt (q x)

def cross (x y : Point) : Point :=
  ![x 1*y 2-x 2*y 1, x 2*y 0-x 0*y 2, x 0*y 1-x 1*y 0]

theorem len_sq (x : Point) : len x ^ 2 = q x := Real.sq_sqrt (q_nonneg x)

theorem len_smul (t : ℝ) (x : Point) : len (t • x) = |t| * len x := by
  rw [len, q_smul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs, len]

theorem len_neg (x : Point) : len (-x) = len x := by
  simpa using len_smul (-1) x

theorem cauchy (x y : Point) : x ⬝ᵥ y ≤ len x * len y := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (q_nonneg _), Real.sq_sqrt (q_nonneg _)]
  exact sub_nonneg.mp (gram_nonneg x y)

theorem cross_dot (x y z : Point) : cross x y ⬝ᵥ z = triple x y z := by
  simp [cross, dotProduct, Fin.sum_univ_three, triple]
  ring

theorem cyclic (x y z : Point) : triple x y z = triple y z x := by
  unfold triple
  ring

theorem cross_perp (x y : Point) : cross x y ⬝ᵥ x = 0 ∧ cross x y ⬝ᵥ y = 0 := by
  rw [cross_dot, cross_dot]
  unfold triple
  constructor <;> ring

theorem cross_q (x y : Point) : q (cross x y) = q x*q y - (x ⬝ᵥ y)^2 := by
  simp [cross, q, dotProduct, Fin.sum_univ_three]
  ring

theorem cross_cross (x y z : Point) :
    cross (cross y z) (cross z x) = triple x y z • z := by
  funext i
  fin_cases i <;> simp [cross, triple] <;> ring

theorem cofactor_det (x y z : Point) :
    triple (cross y z) (cross z x) (cross x y) = triple x y z ^ 2 := by
  rw [← cross_dot, cross_cross, smul_dotProduct, smul_eq_mul, dotProduct_comm, cross_dot, sq]

def Frame (x y z : Point) : Prop :=
  q x = 1 ∧ q y = 1 ∧ q z = 1 ∧ x ⬝ᵥ y = 0 ∧ y ⬝ᵥ z = 0 ∧ z ⬝ᵥ x = 0

theorem Frame.cycle {x y z : Point} (h : Frame x y z) : Frame y z x := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact ⟨b,c,a,e,f,d⟩

private theorem norm_unit {x : Point} (h : q x = 1) : len x = 1 := by
  rw [len, h, Real.sqrt_one]

private theorem amgm {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (habc : a*b*c = 1) :
    3 ≤ a+b+c ∧ (a+b+c = 3 → a = 1 ∧ b = 1 ∧ c = 1) := by
  let t := Real.sqrt (a*b)
  have ht : 0 < t := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hs : t^2 = a*b := Real.sq_sqrt (mul_pos ha hb).le
  have hc : t^2*c = 1 := hs.symm ▸ habc
  have hp : 2*t ≤ a+b := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (a-b)]
  have id : (2*t+c-3)*t^2 = (t-1)^2*(2*t+1) := by
    linear_combination hc
  have hbnd : 0 ≤ 2*t+c-3 := by
    apply nonneg_of_mul_nonneg_left _ (pow_pos ht 2)
    rw [id]
    positivity
  refine ⟨by linarith, ?_⟩
  intro he
  have he' : (t-1)^2 = 0 := by
    apply (mul_eq_zero.mp (show (t-1)^2*(2*t+1) = 0 by
      rw [← id, show 2*t+c-3 = 0 by linarith, zero_mul])).resolve_right
    positivity
  have ht' : t = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp he')
  rw [ht'] at hs hc
  have h₁ : c = 1 := by linarith
  have h₂ : (a-b)^2 = 0 := by nlinarith [congrArg (fun s : ℝ => s^2) (show a+b=2 by linarith)]
  have h₃ := sq_eq_zero_iff.mp h₂
  exact ⟨by linarith, by linarith, h₁⟩

private theorem positive_length {x : Point} (hx : x ≠ 0) : 0 < len x :=
  Real.sqrt_pos.mpr (lt_of_le_of_ne (q_nonneg _) (q_ne_zero hx).symm)

private theorem normalize {x : Point} (hx : 0 < len x) :
    q ((len x)⁻¹ • x) = 1 ∧ ((len x)⁻¹ • x) ⬝ᵥ x = len x := by
  rw [q_smul, smul_dotProduct, smul_eq_mul]
  change _ ∧ (len x)⁻¹ * q x = len x
  rw [← len_sq]
  constructor <;> field_simp <;> ring

/-- A positively oriented volume-one basis has an orthonormal triangular
comparison basis. The three diagonal pairings have product one. -/
theorem comparison {x y z : Point} (h : triple x y z = 1) :
    ∃ u v w : Point, Frame u v w ∧ 0 < u ⬝ᵥ x ∧ 0 < v ⬝ᵥ y ∧
      (u ⬝ᵥ x)*(v ⬝ᵥ y)*(w ⬝ᵥ z) = 1 := by
  let r := cross x y
  have hz : r ⬝ᵥ z = 1 := (cross_dot x y z).trans h
  have hx : 0 < len x := by
    apply positive_length
    intro e
    simp [e, triple] at h
  have hr : 0 < len r := by
    apply positive_length
    intro e
    rw [e, zero_dotProduct] at hz
    exact zero_ne_one hz
  let u := (len x)⁻¹ • x
  let w := (len r)⁻¹ • r
  have hwu : w ⬝ᵥ u = 0 := by
    simp only [w, u, smul_dotProduct, dotProduct_smul, r, (cross_perp x y).1, smul_zero]
  have hu : q u = 1 := (normalize hx).1
  have hw : q w = 1 := (normalize hr).1
  have hv : q (cross w u) = 1 := by rw [cross_q, hwu, hu, hw]; norm_num
  have hux : u ⬝ᵥ x = len x := (normalize hx).2
  have hvy : cross w u ⬝ᵥ y = (len x)⁻¹ * len r := by
    rw [cross_dot, cyclic]
    have e : triple u y w = (len x)⁻¹ * triple x y w := by
      simp [triple, u]
      ring
    rw [e, ← cross_dot, dotProduct_comm, (normalize hr).2]
  have hwz : w ⬝ᵥ z = (len r)⁻¹ := by
    simp only [w, smul_dotProduct, smul_eq_mul, hz, mul_one]
  refine ⟨u, cross w u, w, ⟨hu,hv,hw,?_,(cross_perp w u).1,hwu⟩, ?_⟩
  · rw [dotProduct_comm, (cross_perp w u).2]
  · rw [hux, hvy, hwz]
    exact ⟨hx, by positivity, by field_simp⟩


def axes (x y z : Point) := len x + len y + len z

def diagonals (x y z : Point) :=
  len (x+y+z) + len (x-y-z) + len (x-y+z) + len (x+y-z)

private theorem diag_sq {x y z : Point} (hf : Frame x y z) :
    q (x+y+z) = 3 ∧ q (x-y-z) = 3 ∧ q (x-y+z) = 3 ∧ q (x+y-z) = 3 := by
  obtain ⟨a,b,c,d,e,f⟩ := hf
  unfold q at a b c
  simp only [q, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    dotProduct_comm y x, dotProduct_comm z y, dotProduct_comm x z, a,b,c,d,e,f]
  norm_num

theorem Frame.totals {x y z : Point} (hf : Frame x y z) :
    axes x y z = 3 ∧ diagonals x y z = 4 * Real.sqrt 3 := by
  obtain ⟨a,b,c,d⟩ := diag_sq hf
  constructor
  · rw [axes, norm_unit hf.1, norm_unit hf.2.1, norm_unit hf.2.2.1]
    norm_num
  · simp only [diagonals, len, a,b,c,d]
    ring

private theorem diag_bound {x y z u v w : Point} (hf : Frame u v w)
    (ht : 3 ≤ u ⬝ᵥ x + v ⬝ᵥ y + w ⬝ᵥ z) : 4 * Real.sqrt 3 ≤ diagonals x y z := by
  obtain ⟨a,b,c,d⟩ := diag_sq hf
  have h1 := cauchy (u+v+w) (x+y+z)
  have h2 := cauchy (u-v-w) (x-y-z)
  have h3 := cauchy (u-v+w) (x-y+z)
  have h4 := cauchy (u+v-w) (x+y-z)
  rw [len, a] at h1
  rw [len, b] at h2
  rw [len, c] at h3
  rw [len, d] at h4
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at h1 h2 h3 h4
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.sqrt 3)
  unfold diagonals
  linarith only [h1,h2,h3,h4,ht,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

private theorem aligned {x u : Point} (hu : q u = 1)
    (ha : u ⬝ᵥ x = 1) (hb : len x = 1) : x = u := by
  apply Eq.symm
  apply sub_eq_zero.mp
  apply (q_zero _).mp
  rw [q_sub, hu, ha, ← len_sq, hb]
  norm_num

/-- Sharp simultaneous inequalities. Only an orthonormal frame attains
equality in the first bound. -/
theorem bounds {x y z : Point} (h : triple x y z = 1) :
    3 ≤ axes x y z ∧ 4 * Real.sqrt 3 ≤ diagonals x y z ∧
      (axes x y z = 3 ↔ Frame x y z) := by
  obtain ⟨u,v,w,hf,hu,hv,hw⟩ := comparison h
  obtain ⟨ht,he⟩ := amgm hu hv hw
  have hx := cauchy u x
  have hy := cauchy v y
  have hz := cauchy w z
  rw [norm_unit hf.1, one_mul] at hx
  rw [norm_unit hf.2.1, one_mul] at hy
  rw [norm_unit hf.2.2.1, one_mul] at hz
  refine ⟨by unfold axes; linarith, diag_bound hf ht, ?_, fun h' => h'.totals.1⟩
  intro heq
  unfold axes at heq
  obtain ⟨e₁,e₂,e₃⟩ := he (by linarith)
  rw [aligned hf.1 e₁ (by linarith), aligned hf.2.1 e₂ (by linarith),
    aligned hf.2.2.1 e₃ (by linarith)]
  exact hf

/-- Orthonormality is preserved and reflected by passing to cofactor
directions at absolute determinant one. -/
theorem Frame.cofactors {x y z : Point} (h : Frame x y z) :
    Frame (cross y z) (cross z x) (cross x y) := by
  have step {a b c : Point} (hh : Frame a b c) :
      q (cross a b) = 1 ∧ cross a b ⬝ᵥ cross b c = 0 := by
    obtain ⟨ha,hb,_,hab,hbc,hca⟩ := hh
    constructor
    · rw [cross_q,ha,hb,hab]; norm_num
    · have e : cross a b ⬝ᵥ cross b c =
          (a ⬝ᵥ b)*(b ⬝ᵥ c) - (c ⬝ᵥ a)*q b := by
        simp [cross, q, dotProduct, Fin.sum_univ_three]
        ring
      rw [e,hab,hbc,hca]
      ring
  exact ⟨(step h.cycle).1, (step h.cycle.cycle).1, (step h).1,
    (step h.cycle).2, (step h.cycle.cycle).2, (step h).2⟩

theorem cofactor_iff {x y z : Point} (h : |triple x y z| = 1) :
    Frame (cross y z) (cross z x) (cross x y) ↔ Frame x y z := by
  refine ⟨fun hf => ?_, Frame.cofactors⟩
  have hh := hf.cofactors
  rw [cross_cross, cross_cross, cross_cross, ← cyclic x y z, cyclic z x y] at hh
  have he : triple x y z ^ 2 = 1 := by rw [← sq_abs, h, one_pow]
  have eq (a b : Point) :
      (triple x y z • a) ⬝ᵥ (triple x y z • b) = a ⬝ᵥ b := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, he, one_mul]
  simpa only [Frame, q_smul, he, one_mul, eq] using hh

end
end Synergetics.Kelvin.Area

