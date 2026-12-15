import Synergetics.WalkLattice
import Synergetics.WalkHistory

/-!
# The polyhedral Kelvin cell and the earlier walk graph

A BCC lattice of cell side 4r has two cosets. Comparing all squared
distances to the origin gives exactly the six square and eight diagonal
half spaces. This concerns the flat-faced progenitor of Kelvin foam.
-/
set_option autoImplicit false
namespace Synergetics.Kelvin
open Lattice
noncomputable section

def BCC (a : Site) : Prop := (∀ i, 2 ∣ a i) ∨ (∀ i, 2 ∣ a i - 1)

def center (r : ℝ) (a : Site) : Point := fun i => 2*r*(a i:ℝ)

def Cell (r : ℝ) (x : Point) : Prop :=
  (∀ i, |x i| ≤ 2*r) ∧ |x 0| + |x 1| + |x 2| ≤ 3*r

def Voronoi (r : ℝ) (x : Point) : Prop :=
  ∀ a : Site, BCC a → edgeSq 0 x ≤ edgeSq (center r a) x

private def cost (r x : ℝ) (n : ℤ) : ℝ := r*(n:ℝ)^2 - x*n

private theorem compare (x : Point) {r : ℝ} (hr : 0 < r) (a : Site) :
    edgeSq 0 x ≤ edgeSq (center r a) x ↔
    0 ≤ cost r (x 0) (a 0) + cost r (x 1) (a 1) + cost r (x 2) (a 2) := by
  rw [← sub_nonneg]
  have e : edgeSq (center r a) x - edgeSq 0 x =
      2*r*(cost r (x 0) (a 0) + cost r (x 1) (a 1) + cost r (x 2) (a 2)) := by
    simp [edgeSq, center, cost]
    ring
  rw [e, mul_nonneg_iff_of_pos_left (by positivity : 0 < 2*r)]

private theorem even_cost {r x : ℝ} (hr : 0 < r) (hx : |x| ≤ 2*r)
    {n : ℤ} (h : 2 ∣ n) : 0 ≤ cost r x n := by
  by_cases hn : n = 0
  · simp [cost, hn]
  have m : (2:ℝ) ≤ |(n:ℝ)| := by
    have : 2 ≤ |n| := by rw [abs_eq_max_neg]; omega
    exact_mod_cast this
  have h' := mul_le_mul_of_nonneg_left m hr.le
  have k := mul_le_mul_of_nonneg_right (hx.trans (by linarith : 2*r ≤ r*|(n:ℝ)|))
    (abs_nonneg (n:ℝ))
  rw [mul_assoc, ← sq, sq_abs, ← abs_mul] at k
  exact sub_nonneg.mpr ((le_abs_self _).trans k)

private theorem odd_cost {r x : ℝ} (hr : 0 < r) (hx : |x| ≤ 2*r)
    {n : ℤ} (h : 2 ∣ n-1) : r-|x| ≤ cost r x n := by
  have m : (1:ℝ) ≤ |(n:ℝ)| := by
    have : 1 ≤ |n| := by rw [abs_eq_max_neg]; omega
    exact_mod_cast this
  have a := mul_le_mul_of_nonneg_left m hr.le
  have b : 0 ≤ (|(n:ℝ)|-1)*(r*(|(n:ℝ)|+1)-|x|) := by
    apply mul_nonneg (by linarith)
    linarith
  have t := le_abs_self (x*(n:ℝ))
  rw [abs_mul] at t
  unfold cost
  nlinarith [congrArg (fun u : ℝ => r*u) (sq_abs (n:ℝ))]

private def sgn (x : ℝ) : ℤ := if x < 0 then -1 else 1

private theorem sgn_odd (x : ℝ) : 2 ∣ sgn x - 1 := by
  unfold sgn
  split <;> decide

private theorem sgn_cost (r x : ℝ) : cost r x (sgn x) = r-|x| := by
  unfold cost sgn
  split
  · rename_i h
    rw [abs_of_neg h]
    norm_num
  · rename_i h
    rw [abs_of_nonneg (not_lt.mp h)]
    norm_num

private theorem square_cost (r x : ℝ) : cost r x (2*sgn x) = 2*(2*r-|x|) := by
  unfold cost sgn
  split
  · rename_i h
    rw [abs_of_neg h]
    norm_num
    ring
  · rename_i h
    rw [abs_of_nonneg (not_lt.mp h)]
    norm_num
    ring

theorem cell_iff {r : ℝ} (hr : 0 < r) (x : Point) : Cell r x ↔ Voronoi r x := by
  constructor
  · rintro ⟨hx,hm⟩ a ha
    rw [compare x hr a]
    rcases ha with h|h
    · exact add_nonneg (add_nonneg (even_cost hr (hx 0) (h 0)) (even_cost hr (hx 1) (h 1)))
        (even_cost hr (hx 2) (h 2))
    · linarith [odd_cost hr (hx 0) (h 0), odd_cost hr (hx 1) (h 1), odd_cost hr (hx 2) (h 2)]
  · intro h
    have get (a : Site) (ha : BCC a) := (compare x hr a).mp (h a ha)
    have z (y : ℝ) : cost r y 0 = 0 := by simp [cost]
    constructor
    · intro i
      have c := get (fun j => if j = i then 2*sgn (x i) else 0)
        (.inl (fun j => by dsimp; split <;> simp))
      fin_cases i <;> simp [z, square_cost, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide] at c ⊢ <;> linarith
    · have c := get (fun i => sgn (x i)) (.inr (fun i => sgn_odd _))
      simp only [sgn_cost] at c
      linarith

/-- A parity slice of the cell is exactly the graph previously studied. -/
theorem inside_iff {m : ℕ} (hm : 0 < m) (p : FCC.Point) :
    FCC.Inside m p ↔ Voronoi m (embed (FCC.site p)) ∧
      2 ∣ FCC.site p 0 + FCC.site p 1 + FCC.site p 2 - (m:ℤ) := by
  rw [FCC.inside_coordinates, ← cell_iff (by exact_mod_cast hm : 0 < (m:ℝ))]
  unfold Cell embed
  rw [and_assoc]
  norm_cast

theorem classify {m : ℕ} (hm : 0 < m) {p q : FCC.Point}
    (hp : Voronoi m (embed (FCC.site p))) (hq : Voronoi m (embed (FCC.site q)))
    (ep : 2 ∣ FCC.site p 0 + FCC.site p 1 + FCC.site p 2 - (m:ℤ))
    (eq : 2 ∣ FCC.site q 0 + FCC.site q 1 + FCC.site q 2 - (m:ℤ)) :
    (∀ t ≤ FCC.depth m, FCC.walks m t p = FCC.walks m t q) ↔ FCC.SameOrbit m p q :=
  FCC.history_iff_orbit hm ((inside_iff hm p).mpr ⟨hp,ep⟩) ((inside_iff hm q).mpr ⟨hq,eq⟩)

end
end Synergetics.Kelvin
