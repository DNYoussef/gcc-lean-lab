import Discovery.Cell

/-! Exact resistance diameter on every finite Sierpiński gasket level.
Two different children communicate both through their common junction and
through the remaining child. The dual test uses weights 2 and 1. -/
noncomputable section
namespace Discovery.Gasket
open GK.Gasket GK.EntropyMixing

def Load (y L E : ℝ) : Prop := ∀ t : ℝ, 2*t*(3*y-L) ≤ E + (14/3:ℝ)*t^2

def SideBound (p q E : ℝ) : Prop := ∀ t : ℝ, 2*t*(p-q) ≤ E + (2/3:ℝ)*t^2

private theorem weld {y z r p q A B C : ℝ}
    (a : Load y (2*r+p) A) (b : Load z (2*r+q) B) (c : SideBound p q C) :
    (y-z)^2 ≤ (10/9:ℝ)*(A+B+C) := by
  let t := 3*(y-z)/10
  have h : 6*t*(y-z) ≤ A+B+C+10*t^2 := by linarith only [a t,b (-t),c t]
  unfold t at h
  linarith only [h]

private theorem sides (u : Data) (n : ℕ) (w : Cell) :
    SideBound (boundary u w).a (boundary u w).b (cost u n w) ∧
    SideBound (boundary u w).a (boundary u w).c (cost u n w) ∧
    SideBound (boundary u w).b (boundary u w).c (cost u n w) := by
  refine ⟨?_,?_,?_⟩ <;> intro t <;>
    linarith only [(side (boundary u w) (5*t/3)).1,(side (boundary u w) (5*t/3)).2.1,
      (side (boundary u w) (5*t/3)).2.2,cost_ge u n w]

variable {n : ℕ} {w : Cell} {v z : Vertex}

private theorem load_ab (u : Data) (hv : inside n w v) :
    Load (u v) (2*(boundary u w).a+(boundary u w).b) (cost u n w) := by
  intro t
  have h := radius u hv (t := t) (d := ⟨2*t/3,t/3,0⟩)
    (by simp only [Compatible]; exact ⟨by nlinarith [sq_nonneg t],by nlinarith [sq_nonneg t],
      by nlinarith [sq_nonneg t]⟩)
  simp only [total,plus,shiftCost,energy] at h
  linarith only [h]

private theorem load_ac (u : Data) (hv : inside n w v) :
    Load (u v) (2*(boundary u w).a+(boundary u w).c) (cost u n w) := by
  intro t
  have h := radius u hv (t := t) (d := ⟨2*t/3,0,t/3⟩)
    (by simp only [Compatible]; exact ⟨by nlinarith [sq_nonneg t],by nlinarith [sq_nonneg t],
      by nlinarith [sq_nonneg t]⟩)
  simp only [total,plus,shiftCost,energy] at h
  linarith only [h]

private theorem load_ba (u : Data) (hv : inside n w v) :
    Load (u v) (2*(boundary u w).b+(boundary u w).a) (cost u n w) := by
  intro t
  have h := radius u hv (t := t) (d := ⟨t/3,2*t/3,0⟩)
    (by simp only [Compatible]; exact ⟨by nlinarith [sq_nonneg t],by nlinarith [sq_nonneg t],
      by nlinarith [sq_nonneg t]⟩)
  simp only [total,plus,shiftCost,energy] at h
  linarith only [h]

private theorem load_bc (u : Data) (hv : inside n w v) :
    Load (u v) (2*(boundary u w).b+(boundary u w).c) (cost u n w) := by
  intro t
  have h := radius u hv (t := t) (d := ⟨0,2*t/3,t/3⟩)
    (by simp only [Compatible]; exact ⟨by nlinarith [sq_nonneg t],by nlinarith [sq_nonneg t],
      by nlinarith [sq_nonneg t]⟩)
  simp only [total,plus,shiftCost,energy] at h
  linarith only [h]

private theorem load_ca (u : Data) (hv : inside n w v) :
    Load (u v) (2*(boundary u w).c+(boundary u w).a) (cost u n w) := by
  intro t
  have h := radius u hv (t := t) (d := ⟨t/3,0,2*t/3⟩)
    (by simp only [Compatible]; exact ⟨by nlinarith [sq_nonneg t],by nlinarith [sq_nonneg t],
      by nlinarith [sq_nonneg t]⟩)
  simp only [total,plus,shiftCost,energy] at h
  linarith only [h]

private theorem load_cb (u : Data) (hv : inside n w v) :
    Load (u v) (2*(boundary u w).c+(boundary u w).b) (cost u n w) := by
  intro t
  have h := radius u hv (t := t) (d := ⟨0,t/3,2*t/3⟩)
    (by simp only [Compatible]; exact ⟨by nlinarith [sq_nonneg t],by nlinarith [sq_nonneg t],
      by nlinarith [sq_nonneg t]⟩)
  simp only [total,plus,shiftCost,energy] at h
  linarith only [h]

private theorem first_second (u : Data) (hv : inside n w.first v) (hz : inside n w.second z) :
    (u v-u z)^2 ≤ (2/3:ℝ)*cost u (n+1) w := by
  have h := weld (r := (mid u w).c) (p := (mid u w).b) (q := (mid u w).a)
    (load_bc u hv) (load_ac u hz) (sides u n w.third).1
  rw [cost_next]
  linarith only [h]

private theorem first_third (u : Data) (hv : inside n w.first v) (hz : inside n w.third z) :
    (u v-u z)^2 ≤ (2/3:ℝ)*cost u (n+1) w := by
  have h := weld (r := (mid u w).b) (p := (mid u w).c) (q := (mid u w).a)
    (load_cb u hv) (load_ab u hz) (sides u n w.second).2.1
  rw [cost_next]
  linarith only [h]

private theorem second_third (u : Data) (hv : inside n w.second v) (hz : inside n w.third z) :
    (u v-u z)^2 ≤ (2/3:ℝ)*cost u (n+1) w := by
  have h := weld (r := (mid u w).a) (p := (mid u w).c) (q := (mid u w).b)
    (load_ca u hv) (load_ba u hz) (sides u n w.first).2.2
  rw [cost_next]
  linarith only [h]

private theorem base (u : Data) (hv : inside 0 w v) (hz : inside 0 w z) :
    (u v-u z)^2 ≤ (2/3:ℝ)*cost u 0 w := by
  rw [inside] at hv hz
  have a := sq_nonneg ((boundary u w).a+(boundary u w).b-2*(boundary u w).c)
  have b := sq_nonneg ((boundary u w).b+(boundary u w).c-2*(boundary u w).a)
  have c := sq_nonneg ((boundary u w).c+(boundary u w).a-2*(boundary u w).b)
  have d := cost_pos u 0 w
  simp only [cost,levelSum,pow_zero,one_mul,energy,boundary] at a b c d ⊢
  rcases hv with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl <;> linarith only [a,b,c,d]

theorem cell_bound (u : Data) (hv : inside n w v) (hz : inside n w z) :
    (u v-u z)^2 ≤ (2/3:ℝ)*cost u n w := by
  induction n generalizing w with
  | zero => exact base u hv hz
  | succ n ih =>
    rw [inside] at hv hz
    have p := cost_pos u n w.first
    have q := cost_pos u n w.second
    have r := cost_pos u n w.third
    rcases hv with a|a|a <;> rcases hz with b|b|b
    · rw [cost_next]; linarith only [p,q,r,ih a b]
    · exact first_second u a b
    · exact first_third u a b
    · rw [sub_sq_comm]; exact first_second u b a
    · rw [cost_next]; linarith only [p,q,r,ih a b]
    · exact second_third u a b
    · rw [sub_sq_comm]; exact first_third u b a
    · rw [sub_sq_comm]; exact second_third u b a
    · rw [cost_next]; linarith only [p,q,r,ih a b]

theorem sharp_osc (u : Data) (n : ℕ) {v z : Vertex} (hv : birth v ≤ n) (hz : birth z ≤ n) :
    (u v-u z)^2 ≤ (2/3:ℝ)*graphEnergy u n :=
  cell_bound u (root_cover hv) (root_cover hz)

/-- One and the same harmonic field witnesses all levels. -/
def extremal : Data := extension ⟨1,-1,0⟩

theorem extremal_energy (n : ℕ) : graphEnergy extremal n = 6 := by
  unfold extremal
  rw [(extension_harmonic _).energy_constant, boundary_extension]
  norm_num [targets,energy]

theorem diameter_exact (n : ℕ) (R : ℝ) :
    (∀ (u : Data) (v z : Vertex), birth v ≤ n → birth z ≤ n →
      (u v-u z)^2 ≤ R*graphEnergy u n) ↔ 2/3 ≤ R := by
  constructor
  · intro h
    have a := h extremal (.outer .a) (.outer .b) (Nat.zero_le _) (Nat.zero_le _)
    rw [extremal_energy] at a
    change ((1:ℝ) - -1)^2 ≤ R*6 at a
    linarith
  · intro h u i j hi hj
    exact (sharp_osc u n hi hj).trans (mul_le_mul_of_nonneg_right h (cost_pos u n .root))

/-- The same diameter holds on the countable union with finite Dirichlet energy. -/
theorem limit_osc {u : Data} (hu : FiniteEnergy u) (v z : Vertex) :
    (u v-u z)^2 ≤ (2/3:ℝ)*dirichlet u :=
  (sharp_osc u (max (birth v) (birth z)) (le_max_left _ _) (le_max_right _ _)).trans
    (mul_le_mul_of_nonneg_left (hu.le _) (by norm_num))
end Discovery.Gasket
