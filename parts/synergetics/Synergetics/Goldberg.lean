import Synergetics.Boundary
import Synergetics.Shells
import Synergetics.FCCShell

/-!
# Triangular lattice index, angular defects and the dual carbon cage

An incidence result for triangulations, independent of any particular embedding.
The Euler hypothesis and the size of the triangulation are explicit. Only the
abstract counts enter the ideal Caspar–Klug model.
-/
set_option autoImplicit false
namespace Synergetics.Goldberg
open Finset Boundary

/-- Squared norm in a triangular lattice with basis at 60 degrees. -/
def index (h k : ℕ) : ℕ := h^2 + h*k + k^2

theorem lattice_index (h k : ℕ) :
    (h:ℤ) * (h + (k:ℤ)) - (-(k:ℤ)) * k = (index h k : ℤ) := by
  unfold index
  push_cast
  ring

theorem rotated_norm (x y h k : ℤ) :
    let a := h*x-k*y
    let b := k*x+(h+k)*y
    a^2+a*b+b^2 = (h^2+h*k+k^2)*(x^2+x*y+y^2) := by
  dsimp
  ring

/-- A product rule with all parameters nonnegative, by conjugating the second factor. -/
theorem composition (h k u v : ℕ) (hu : h*v ≤ k*u) :
    index (h*(u+v)+k*v) (k*u-h*v) = index h k * index u v := by
  unfold index
  have e := Nat.sub_add_cancel hu
  generalize k*u-h*v = b at e ⊢
  have a : k*u = b+h*v := e.symm
  have H : (b:ℤ) = (k:ℤ)*u-h*v := by
    have eq : (k:ℤ)*u = b+(h:ℤ)*v := by exact_mod_cast a
    linarith
  zify
  rw [H]
  ring

theorem index_symm (h k : ℕ) : index h k = index k h := by unfold index; ring

theorem multiplicative (h k u v : ℕ) : ∃ a b, index a b = index h k * index u v := by
  rcases le_total (h*v) (k*u) with e|e
  · exact ⟨_,_,composition h k u v e⟩
  · rw [Nat.mul_comm h v, Nat.mul_comm k u] at e
    rw [Nat.mul_comm]
    exact ⟨_,_,composition u v h k e⟩

theorem residue (h k : ℕ) : index h k % 3 = 0 ∨ index h k % 3 = 1 := by
  have a : h % 3 = 0 ∨ h % 3 = 1 ∨ h % 3 = 2 := by omega
  have b : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  unfold index
  simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rcases a with a|a|a <;> rcases b with b|b|b <;> rw [a,b] <;> decide

theorem no_two (h k : ℕ) : index h k ≠ 2 := by
  have := residue h k
  omega

theorem class_I (f : ℕ) (hf : 0 < f) :
    (Lattice.shell f).ncard = 10*index f 0+2 := by
  rw [Lattice.shell_eq_mesh, Shells.positive_frequency hf]
  simp [index]

/-- The number of triangular faces incident on a vertex. -/
def valence {α : Type*} [DecidableEq α] (fs : Finset (Finset α)) (v : α) : ℕ :=
  (fs.filter fun f => v ∈ f).card

variable {α : Type*} [DecidableEq α] {fs : Finset (Finset α)}

theorem incidence (h : ∀ f ∈ fs, f.card = 3) :
    ∑ v ∈ vertices fs, valence fs v = 3*fs.card := by
  calc
    _ = ∑ v ∈ vertices fs, ∑ f ∈ fs, if v ∈ f then 1 else 0 := by
      simp [valence]
    _ = ∑ _f ∈ fs, 3 := by
      rw [sum_comm]
      refine sum_congr rfl fun f hf => ?_
      have sub : f ⊆ vertices fs := fun x hx => mem_biUnion.mpr ⟨f,hf,hx⟩
      rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr sub, h f hf, Nat.cast_id]
    _ = _ := by simp [mul_comm]

/-- Discrete curvature in units of sixty degrees. No degree restriction. -/
theorem curvature (cl : closedTriangles fs)
    (eu : (vertices fs).card + fs.card = (edges fs).card + 2) :
    ∑ v ∈ vertices fs, (6 - (valence fs v : ℤ)) = 12 := by
  have cnt := double_count fs cl
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← Nat.cast_sum, incidence cl.1]
  omega

def sites (fs : Finset (Finset α)) (d : ℕ) := (vertices fs).filter fun v => valence fs v = d

/-- Each heptavalent defect needs an extra pentavalent defect. -/
theorem pentagon_excess (cl : closedTriangles fs)
    (eu : (vertices fs).card + fs.card = (edges fs).card + 2)
    (dv : ∀ v ∈ vertices fs, 5 ≤ valence fs v ∧ valence fs v ≤ 7) :
    (sites fs 5).card = 12 + (sites fs 7).card := by
  have h : (∑ v ∈ vertices fs, (6 - (valence fs v : ℤ))) =
      ∑ v ∈ vertices fs, ((if valence fs v = 5 then (1:ℤ) else 0) -
        (if valence fs v = 7 then 1 else 0)) := by
    refine sum_congr rfl fun v hv => ?_
    have := dv v hv
    split_ifs <;> omega
  rw [curvature cl eu, sum_sub_distrib, sum_boole, sum_boole] at h
  unfold sites
  omega

/-- Counts for the triangulation and its cubic dual. The 60T term counts
face corners, the positions in the ideal quasi-equivalence model. -/
theorem counts {t : ℕ} (cl : closedTriangles fs)
    (eu : (vertices fs).card + fs.card = (edges fs).card + 2)
    (dv : ∀ v ∈ vertices fs, valence fs v = 5 ∨ valence fs v = 6)
    (size : fs.card = 20*t) :
    (vertices fs).card = 10*t+2 ∧ (edges fs).card = 30*t ∧
    (sites fs 5).card = 12 ∧ (sites fs 6).card + 10 = 10*t ∧
    5*(sites fs 5).card + 6*(sites fs 6).card = 60*t := by
  have cnt := double_count fs cl
  have hp := pentagon_excess cl eu (by intro v hv; have := dv v hv; omega)
  have hz : sites fs 7 = ∅ := by
    ext v
    simp only [sites, mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨hv,hv'⟩
    have := dv v hv
    omega
  rw [hz,card_empty] at hp
  have eq : sites fs 6 = (vertices fs).filter (fun v => ¬valence fs v = 5) := by
    refine filter_congr ?_
    intro v hv
    have := dv v hv
    omega
  have sum : (sites fs 5).card + (sites fs 6).card = (vertices fs).card := by
    rw [eq]
    exact filter_card_add_filter_neg_card_eq_card .. 
  omega

/-- A constant positive defect forces one of the three classical triangle counts. -/
theorem regular_triangle_counts (cl : closedTriangles fs)
    (eu : (vertices fs).card + fs.card = (edges fs).card + 2)
    {d : ℕ} (hd : 3 ≤ d) (reg : ∀ v ∈ vertices fs, valence fs v = d) :
    (d = 3 ∧ (vertices fs).card = 4 ∧ fs.card = 4) ∨
    (d = 4 ∧ (vertices fs).card = 6 ∧ fs.card = 8) ∨
    (d = 5 ∧ (vertices fs).card = 12 ∧ fs.card = 20) := by
  have cnt := double_count fs cl
  have sum := incidence cl.1
  rw [sum_congr rfl reg, sum_const, smul_eq_mul] at sum
  have h : d < 6 := by
    by_contra! h
    have := Nat.mul_le_mul_left (vertices fs).card h
    omega
  have hd' : d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hd' with rfl|rfl|rfl <;> omega

/-- All subsystem mesh counts 2Nf²+2 with 4N initial triangles. -/
theorem frequency_count (n k : ℕ) :
    Fintype.card (Shells.Mesh (2*n+2) (6*n) (4*n) 0 k) = 2*n*(k+1)^2+2 := by
  rw [Shells.mesh_count]
  have := congrArg (fun x : ℕ => 2*n*x) (twice_choose_two k)
  dsimp at this
  nlinarith

end Synergetics.Goldberg
