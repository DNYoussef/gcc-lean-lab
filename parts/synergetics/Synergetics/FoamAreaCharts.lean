import Synergetics.FoamAreaDomains

/-!
# The fourteen faces as affine plane charts

For each supporting plane, the chart image is exactly the corresponding
section of the Kelvin cell. Surface area uses the standard parametric
definition on each flat face, namely the domain's two-dimensional Lebesgue
measure times its constant Gram Jacobian.
-/

set_option autoImplicit false
namespace Synergetics.Kelvin.Area
open MeasureTheory Set RationalTrig
noncomputable section

structure Chart where
  domain : Set Plane
  base : Point
  u : Point
  v : Point

def Chart.param (c : Chart) (a : Plane) : Point := c.base + a 0 • c.u + a 1 • c.v

def Chart.face (c : Chart) : Set Point := c.param '' c.domain

def Chart.area (c : Chart) : ℝ := volume.real c.domain * Real.sqrt (gram c.u c.v)

theorem Chart.area_cross (c : Chart) : c.area = volume.real c.domain * len (cross c.u c.v) := by
  rw [Chart.area, len, cross_q, gram]

def Chart.transform (c : Chart) (p : Point) (f : Point →ₗ[ℝ] Point) : Chart :=
  ⟨c.domain, p + f c.base, f c.u, f c.v⟩

theorem Chart.transformed_face (c : Chart) (p : Point) (f : Point →ₗ[ℝ] Point) :
    (c.transform p f).face = (fun x => p + f x) '' c.face := by
  rw [face, face, image_image]
  simp only [transform, param, map_add, map_smul, add_assoc]

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem abs_sign (b : Bool) : |sign b| = 1 := by
  cases b <;> norm_num [sign]

theorem sign_mul (b : Bool) (a : ℝ) : sign b * (sign b * a) = a := by
  cases b <;> simp [sign]

def squareChart (i : Fin 3) (b : Bool) : Chart :=
  let e := ![Synergetics.v, Synergetics.w, Synergetics.z]
  ⟨box 1, (2*sign b) • e i + e (i+1), e (i+2) - e (i+1), -e (i+2) - e (i+1)⟩

def hexChart (b c d : Bool) : Chart :=
  let x := sign b • Synergetics.v
  let y := sign c • Synergetics.w
  let z := sign d • Synergetics.z
  ⟨hexDomain, (3:ℝ) • z, x-z, y-z⟩

def height (b c d : Bool) (p : Point) : ℝ :=
  sign b * p 0 + sign c * p 1 + sign d * p 2

def squareFace (i : Fin 3) (b : Bool) : Set Point :=
  {p | p ∈ unitCell ∧ p i = 2*sign b}

def hexFace (b c d : Bool) : Set Point :=
  {p | p ∈ unitCell ∧ height b c d p = 3}

private theorem rotate_sum (i : Fin 3) (p : Point) :
    |p 0| + |p 1| + |p 2| = |p i| + |p (i+1)| + |p (i+2)| := by
  fin_cases i
  · rfl
  · change _ = |p 1| + |p 2| + |p 0|
    ring
  · change _ = |p 2| + |p 0| + |p 1|
    ring

theorem squareFace_iff (i : Fin 3) (b : Bool) (p : Point) :
    p ∈ squareFace i b ↔ p i = 2*sign b ∧ |p (i+1)| + |p (i+2)| ≤ 1 := by
  have hs : |2*sign b| = 2 := by rw [abs_mul, abs_sign]; norm_num
  change (Cell 1 p ∧ p i = 2*sign b) ↔ _
  rw [Cell, rotate_sum i p]
  simp only [mul_one]
  constructor
  · rintro ⟨⟨_,h⟩,e⟩
    rw [e,hs] at h
    exact ⟨e,by linarith⟩
  · rintro ⟨e,h⟩
    refine ⟨⟨?_, by rw [e,hs]; linarith⟩,e⟩
    intro j
    have he : j = i ∨ j = i+1 ∨ j = i+2 := by
      fin_cases i <;> fin_cases j <;> decide
    rcases he with rfl|rfl|rfl
    · rw [e, hs]
    · linarith [abs_nonneg (p (i+2))]
    · linarith [abs_nonneg (p (i+1))]

theorem square_param (i : Fin 3) (b : Bool) (a : Plane) :
    (squareChart i b).param a i = 2*sign b ∧
    (squareChart i b).param a (i+1) = 1-a 0-a 1 ∧
    (squareChart i b).param a (i+2) = a 0-a 1 := by
  let e := ![v,w,z]
  have he (j k : Fin 3) : e j k = if j = k then 1 else 0 := by
    fin_cases j <;> fin_cases k <;> norm_num [e,v,w,z,Matrix.cons_val_two]
  have h₁ : i+1 ≠ i := by fin_cases i <;> decide
  have h₂ : i+2 ≠ i := by fin_cases i <;> decide
  have h₃ : i+1 ≠ i+2 := by fin_cases i <;> decide
  dsimp only [e] at he
  simp only [squareChart, Chart.param, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul, he, if_true, if_false, h₁, h₂, h₃, h₁.symm, h₂.symm, h₃.symm]
  exact ⟨by ring,by ring,by ring⟩

private theorem diamond_iff (x y : ℝ) :
    |x| + |y| ≤ 1 ↔ ![(1-x+y)/2, (1-x-y)/2] ∈ box 1 := by
  rw [box_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_eq_max_neg]
  constructor
  · intro h
    have a := le_max_left x (-x)
    have b := le_max_right x (-x)
    have c := le_max_left y (-y)
    have d := le_max_right y (-y)
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c,d⟩
    rcases max_choice x (-x) with e|e <;> rcases max_choice y (-y) with f|f <;>
      rw [e,f] <;> linarith

theorem square_chart_exact (i : Fin 3) (b : Bool) :
    (squareChart i b).face = squareFace i b := by
  ext p
  rw [squareFace_iff,diamond_iff]
  constructor
  · rintro ⟨a,h,rfl⟩
    obtain ⟨e,f,g⟩ := square_param i b a
    refine ⟨e,?_⟩
    rw [f,g, show ![(1-(1-a 0-a 1)+(a 0-a 1))/2, (1-(1-a 0-a 1)-(a 0-a 1))/2] = a by
      funext j; fin_cases j <;> simp <;> ring]
    exact h
  · rintro ⟨e,h⟩
    let a : Plane := ![(1-p (i+1)+p (i+2))/2,(1-p (i+1)-p (i+2))/2]
    refine ⟨a,h,?_⟩
    obtain ⟨d,f,g⟩ := square_param i b a
    funext j
    have he : j = i ∨ j = i+1 ∨ j = i+2 := by fin_cases i <;> fin_cases j <;> decide
    rcases he with rfl|rfl|rfl
    · exact d.trans e.symm
    · rw [f]; simp [a]; ring
    · rw [g]; simp [a]; ring

theorem le_abs_sign (b : Bool) (x : ℝ) : sign b*x ≤ |x| :=
  (le_abs_self _).trans (by rw [abs_mul, abs_sign, one_mul])

theorem hexFace_iff (b c d : Bool) (p : Point) :
    p ∈ hexFace b c d ↔ height b c d p = 3 ∧
      0 ≤ sign b*p 0 ∧ sign b*p 0 ≤ 2 ∧
      0 ≤ sign c*p 1 ∧ sign c*p 1 ≤ 2 ∧
      0 ≤ sign d*p 2 ∧ sign d*p 2 ≤ 2 := by
  change (Cell 1 p ∧ height b c d p = 3) ↔ _
  rw [Cell]
  simp only [mul_one]
  constructor
  · rintro ⟨⟨h,k⟩,e⟩
    refine ⟨e,?_⟩
    unfold height at e
    have a := le_abs_sign b (p 0)
    have m := le_abs_sign c (p 1)
    have n := le_abs_sign d (p 2)
    exact ⟨by linarith [abs_nonneg (p 0)], a.trans (h 0), by linarith [abs_nonneg (p 1)],
      m.trans (h 1), by linarith [abs_nonneg (p 2)], n.trans (h 2)⟩
  · rintro ⟨e,a,a',m,m',n,n'⟩
    have aux {s : Bool} {t : ℝ} (h : 0 ≤ sign s*t) : |t| = sign s*t := by
      simpa only [abs_mul,abs_sign,one_mul] using abs_of_nonneg h
    refine ⟨⟨?_,by rw [aux a,aux m,aux n]; exact e.le⟩,e⟩
    intro i
    fin_cases i
    · exact (aux a).le.trans a'
    · exact (aux m).le.trans m'
    · exact (aux n).le.trans n'

theorem hex_param (b c d : Bool) (a : Plane) :
    (hexChart b c d).param a =
      ![sign b * a 0, sign c * a 1, sign d * (3-a 0-a 1)] := by
  funext i
  fin_cases i <;> simp [hexChart, Chart.param, v,w,z,Matrix.cons_val_two] <;> ring

theorem hex_chart_exact (b c d : Bool) : (hexChart b c d).face = hexFace b c d := by
  ext p
  rw [hexFace_iff]
  constructor
  · rintro ⟨a,h,rfl⟩
    change a ∈ hexDomain at h
    rw [hexDomain,mem_inter_iff,box_iff,mem_setOf_eq] at h
    obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅,h₆⟩ := h
    rw [hex_param]
    simp [height, Matrix.cons_val_two, sign_mul]
    exact ⟨h₁,h₃,h₂,h₄,by linarith,by linarith⟩
  · rintro ⟨e,h₁,h₂,h₃,h₄,h₅,h₆⟩
    unfold height at e
    let a : Plane := ![sign b*p 0,sign c*p 1]
    refine ⟨a,?_,?_⟩
    · change a ∈ hexDomain
      rw [hexDomain,mem_inter_iff,box_iff,mem_setOf_eq]
      simp only [a, Matrix.cons_val_zero,Matrix.cons_val_one]
      exact ⟨⟨h₁,h₃,h₂,h₄⟩,by linarith,by linarith⟩
    · rw [hex_param]
      simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one,
        show 3 - sign b * p 0 - sign c * p 1 = sign d * p 2 by linarith, sign_mul]
      funext i
      fin_cases i <;> rfl

end
end Synergetics.Kelvin.Area

