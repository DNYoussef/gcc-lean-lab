import Synergetics.KelvinTiling
import Synergetics.RationalTrig

/-!
# Comparing the facet areas of deformed Kelvin cells

A cofactor frame gives the three oriented face directions after a linear
deformation. Compare it with an orthonormal frame obtained by Gram–Schmidt.
The sum of their diagonal pairings is at least three at unit determinant.
Pairing all four body diagonals cancels every off-diagonal term. Consequently
the square faces and hexagonal faces have simultaneous sharp lower bounds.

For three columns of determinant one, `bounds` gives separate
lower bounds on the sum of their lengths and on the sum of
four signed diagonal lengths. An orthonormal frame attains
both. Equality in the first bound already forces such a frame.
The result `cofactor_iff` transfers that condition to the
original columns at absolute determinant one.

These two sums correspond to the square and hexagon normals
of a regular truncated octahedron. Each family separately has
isotropic second moments. Compare Petty's criterion as proved
in [ArtsteinAvidanEtAl2015], Theorem 2.3.1. Here a comparison
frame and four inner product estimates suffice. For a broader
surface-area result see [CesaroniNovaga2026], Theorem 1.1.
The link from the sums to measured areas comes later.

References
[ArtsteinAvidanEtAl2015] Shiri Artstein-Avidan, Apostolos Giannopoulos and Vitali Milman.
Asymptotic Geometric Analysis, Part I.
American Mathematical Society, Mathematical Surveys and Monographs 202, 2015.
doi:10.1090/surv/202

[CesaroniNovaga2026] Annalisa Cesaroni and Matteo Novaga.
The truncated octahedron minimizes surface area among parallelohedra of equal volume.
Preprint, version 3, 2026. arxiv:2609.02384
-/

set_option autoImplicit false
namespace Synergetics.Kelvin.Area
open RationalTrig
noncomputable section

/-- Take Euclidean length as the nonnegative square root of quadrance. -/
def len (x : Point) := Real.sqrt (q x)

/-- Compute the oriented cross product in the chosen coordinates. -/
def cross (x y : Point) : Point :=
  ![x 1*y 2-x 2*y 1, x 2*y 0-x 0*y 2, x 0*y 1-x 1*y 0]

/-- Squaring length recovers the quadrance. -/
theorem len_sq (x : Point) : len x ^ 2 = q x := Real.sq_sqrt (q_nonneg x)

/-- Scaling a vector scales its length by the absolute value of the scalar. -/
theorem len_smul (t : ℝ) (x : Point) : len (t • x) = |t| * len x := by
  rw [len, q_smul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs, len]

/-- Reversing a vector preserves its length. -/
theorem len_neg (x : Point) : len (-x) = len x := by
  simpa using len_smul (-1) x

/-- Bound the inner product above by the product of the lengths. -/
theorem cauchy (x y : Point) : x ⬝ᵥ y ≤ len x * len y := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (q_nonneg _), Real.sq_sqrt (q_nonneg _)]
  exact sub_nonneg.mp (gram_nonneg x y)

/-- Pairing a cross product with the third vector gives the scalar triple product. -/
theorem cross_dot (x y z : Point) : cross x y ⬝ᵥ z = triple x y z := by
  simp [cross, dotProduct, Fin.sum_univ_three, triple]
  ring

/-- Cycling the three arguments preserves the scalar triple product. -/
theorem cyclic (x y z : Point) : triple x y z = triple y z x := by
  unfold triple
  ring

/-- The cross product is perpendicular to both input vectors. -/
theorem cross_perp (x y : Point) : cross x y ⬝ᵥ x = 0 ∧ cross x y ⬝ᵥ y = 0 := by
  rw [cross_dot, cross_dot]
  unfold triple
  constructor <;> ring

/-- Squared cross-product length equals the two-vector Gram determinant. -/
theorem cross_q (x y : Point) : q (cross x y) = q x*q y - (x ⬝ᵥ y)^2 := by
  simp [cross, q, dotProduct, Fin.sum_univ_three]
  ring

/-- Applying the cofactor construction twice gives a column scaled by the original determinant. -/
theorem cross_cross (x y z : Point) :
    cross (cross y z) (cross z x) = triple x y z • z := by
  funext i
  fin_cases i <;> simp [cross, triple] <;> ring

/-- The determinant of the cofactor columns is the square of the original determinant. -/
theorem cofactor_det (x y z : Point) :
    triple (cross y z) (cross z x) (cross x y) = triple x y z ^ 2 := by
  rw [← cross_dot, cross_cross, smul_dotProduct, smul_eq_mul, dotProduct_comm, cross_dot, sq]

/-- Require an orthonormal triple, allowing either orientation. -/
def Frame (x y z : Point) : Prop :=
  q x = 1 ∧ q y = 1 ∧ q z = 1 ∧ x ⬝ᵥ y = 0 ∧ y ⬝ᵥ z = 0 ∧ z ⬝ᵥ x = 0

/-- Cycling an orthonormal triple preserves orthonormality. -/
theorem Frame.cycle {x y z : Point} (h : Frame x y z) : Frame y z x := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact ⟨b,c,a,e,f,d⟩

/-- A vector of unit quadrance has unit length. -/
private theorem norm_unit {x : Point} (h : q x = 1) : len x = 1 := by
  rw [len, h, Real.sqrt_one]

/-- Three factors of product one with the first two positive sum to at least three, with equality only
at unit factors. -/
private theorem amgm {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (habc : a*b*c = 1) :
    3 ≤ a+b+c ∧ (a+b+c = 3 → a = 1 ∧ b = 1 ∧ c = 1) := by
  -- First balance two factors through the square root of their product.
  let t := Real.sqrt (a*b)
  have ht : 0 < t := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hs : t^2 = a*b := Real.sq_sqrt (mul_pos ha hb).le
  have hc : t^2*c = 1 := hs.symm ▸ habc
  have hp : 2*t ≤ a+b := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (a-b)]
  -- Factor the remaining difference into a square times a positive term.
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

/-- A nonzero vector has strictly positive length. -/
private theorem positive_length {x : Point} (hx : x ≠ 0) : 0 < len x :=
  Real.sqrt_pos.mpr (lt_of_le_of_ne (q_nonneg _) (q_ne_zero hx).symm)

/-- Dividing by positive length gives a unit vector whose pairing with the original is its length. -/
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
  -- Normalize the first vector and the normal to the first two, then complete the frame by crossing
  -- them.
  let u := (len x)⁻¹ • x
  let w := (len r)⁻¹ • r
  have hwu : w ⬝ᵥ u = 0 := by
    simp only [w, u, smul_dotProduct, dotProduct_smul, r, (cross_perp x y).1, smul_zero]
  have hu : q u = 1 := (normalize hx).1
  have hw : q w = 1 := (normalize hr).1
  have hv : q (cross w u) = 1 := by rw [cross_q, hwu, hu, hw]; norm_num
  have hux : u ⬝ᵥ x = len x := (normalize hx).2
  -- Evaluate the middle pairing so that the three diagonal pairings multiply to one.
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


/-- Add the lengths of the three columns. -/
def axes (x y z : Point) := len x + len y + len z

/-- Add the lengths of the four signed combinations with the first column positive. -/
def diagonals (x y z : Point) :=
  len (x+y+z) + len (x-y-z) + len (x-y+z) + len (x+y-z)

/-- In an orthonormal frame all four signed sums have squared length three. -/
private theorem diag_sq {x y z : Point} (hf : Frame x y z) :
    q (x+y+z) = 3 ∧ q (x-y-z) = 3 ∧ q (x-y+z) = 3 ∧ q (x+y-z) = 3 := by
  obtain ⟨a,b,c,d,e,f⟩ := hf
  unfold q at a b c
  simp only [q, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    dotProduct_comm y x, dotProduct_comm z y, dotProduct_comm x z, a,b,c,d,e,f]
  norm_num

/-- Compute both length sums at an orthonormal triple. -/
theorem Frame.totals {x y z : Point} (hf : Frame x y z) :
    axes x y z = 3 ∧ diagonals x y z = 4 * Real.sqrt 3 := by
  obtain ⟨a,b,c,d⟩ := diag_sq hf
  constructor
  · rw [axes, norm_unit hf.1, norm_unit hf.2.1, norm_unit hf.2.2.1]
    norm_num
  · simp only [diagonals, len, a,b,c,d]
    ring

/-- Four comparisons with signed sums of a reference frame give the diagonal lower bound. -/
private theorem diag_bound {x y z u v w : Point} (hf : Frame u v w)
    (ht : 3 ≤ u ⬝ᵥ x + v ⬝ᵥ y + w ⬝ᵥ z) : 4 * Real.sqrt 3 ≤ diagonals x y z := by
  obtain ⟨a,b,c,d⟩ := diag_sq hf
  -- Sum all four comparisons to cancel every mixed pairing.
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

/-- A unit vector with inner product one against a unit reference equals that reference. -/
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
  -- The arithmetic and geometric mean bound controls the sum of the three diagonal pairings.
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
  -- Equality forces each pairing and each individual length to be one.
  obtain ⟨e₁,e₂,e₃⟩ := he (by linarith)
  rw [aligned hf.1 e₁ (by linarith), aligned hf.2.1 e₂ (by linarith),
    aligned hf.2.2.1 e₃ (by linarith)]
  exact hf

/-- The cofactor columns of an orthonormal triple are orthonormal. -/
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

/-- At absolute determinant one, orthonormality of the cofactor columns is equivalent to orthonormality
of the original frame. -/
theorem cofactor_iff {x y z : Point} (h : |triple x y z| = 1) :
    Frame (cross y z) (cross z x) (cross x y) ↔ Frame x y z := by
  refine ⟨fun hf => ?_, Frame.cofactors⟩
  -- Applying the cofactor operation again recovers the original columns up to a common sign.
  have hh := hf.cofactors
  rw [cross_cross, cross_cross, cross_cross, ← cyclic x y z, cyclic z x y] at hh
  have he : triple x y z ^ 2 = 1 := by rw [← sq_abs, h, one_pow]
  have eq (a b : Point) :
      (triple x y z • a) ⬝ᵥ (triple x y z • b) = a ⬝ᵥ b := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, he, one_mul]
  simpa only [Frame, q_smul, he, one_mul, eq] using hh

end
end Synergetics.Kelvin.Area

