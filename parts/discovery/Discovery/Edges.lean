import Discovery.Heat
import Discovery.SharpRate

/-! Exact comparison between the library's recursive form and an edge list.
There are three edges per cell and the conductance is (5/3)^n. -/
noncomputable section
namespace Discovery.Gasket
open Finset Real GK GK.Gasket GK.EntropyMixing
open Discovery.Entropy (prod)

theorem sum_cells (f : Cell → ℝ) (n : ℕ) :
    (∑ w ∈ cells n, f w) = levelSum f n .root := by
  induction n generalizing f with
  | zero => simp [cells,levelSum]
  | succ n ih =>
    have ab : Disjoint ((cells n).image Cell.first) ((cells n).image Cell.second) := by
      rw [disjoint_left]
      intro w hw hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hw
      simp at hy
    have abc : Disjoint ((cells n).image Cell.first ∪ (cells n).image Cell.second)
        ((cells n).image Cell.third) := by
      rw [disjoint_left]
      intro w hw hv
      obtain ⟨x,_,rfl⟩ := mem_image.mp hv
      simp at hw
    rw [cells,sum_union abc,sum_union ab,
      sum_image (fun _ _ _ _ h => Cell.first.inj h),
      sum_image (fun _ _ _ _ h => Cell.second.inj h),
      sum_image (fun _ _ _ _ h => Cell.third.inj h),
      ← sum_add_distrib,← sum_add_distrib,levelSum_next,ih]

abbrev Edge (n : ℕ) := ↥(cells n) × Fin 3

def src (n : ℕ) (e : Edge n) : Vertex :=
  if e.2 = 0 then (vertices e.1.val).a else
    if e.2 = 1 then (vertices e.1.val).b else (vertices e.1.val).c

def dst (n : ℕ) (e : Edge n) : Vertex :=
  if e.2 = 0 then (vertices e.1.val).b else
    if e.2 = 1 then (vertices e.1.val).c else (vertices e.1.val).a

def weight (n : ℕ) (_ : Edge n) : ℝ := (5/3:ℝ)^n

theorem weight_nonneg (n : ℕ) (e : Edge n) : 0 ≤ weight n e := by
  unfold weight
  positivity

theorem energy_eq (n : ℕ) (h : Data) :
    Discovery.Entropy.energy (src n) (dst n) (weight n) h = graphEnergy h n := by
  unfold Discovery.Entropy.energy graphEnergy rawEnergy
  rw [Fintype.sum_prod_type,← sum_cells,← sum_coe_sort (cells n),mul_sum]
  apply sum_congr rfl
  intro w _
  rw [Fin.sum_univ_three]
  simp [src,dst,weight,energy,boundary,mul_add]

theorem prod_eq (n : ℕ) (u : Vertex → Pos) :
    Discovery.Entropy.prod (src n) (dst n) (weight n) u = dissipation u n := by
  unfold Discovery.Entropy.prod dissipation form
  rw [Fintype.sum_prod_type,← sum_cells,← sum_coe_sort (cells n),mul_sum]
  apply sum_congr rfl
  intro w _
  rw [Fin.sum_univ_three]
  simp [src,dst,weight,cross,boundary,mul_add,mul_assoc]
end Discovery.Gasket
