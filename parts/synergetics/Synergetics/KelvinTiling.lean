import Synergetics.Kelvin
import Synergetics.Dissection

/-!
# A dissection of all of space by the closed truncated octahedra

Minimize in each of two translated cubic grids by rounding, then take the
closer choice. Interiors are disjoint by a strict perturbation toward
a competing center. Boundary ties are allowed.

Why do the truncated octahedra leave no gaps? A body-centered
cubic lattice consists of two offset cubic grids. Round each
coordinate on each grid and compare the two candidates. At
positive scale `nearest` identifies membership in a translated
cell with being a nearest center, allowing ties. If two nearest
centers tied at an interior point of the first cell, a short step
parallel to the line of centers, in the direction from the first
center to the second, would leave that cell. Thus `tiling` gives
a cover with disjoint interiors.

[SabariegoSantos2010], pp. 8-9, Figure 6 and the inequalities
below it, gives the origin cell. Scaling their coordinates by
eight times the parameter here gives the same support planes.

References
[SabariegoSantos2010] Pilar Sabariego and Francisco Santos.
On the number of facets of three-dimensional Dirichlet stereohedra IV: Quarter cubic groups.
Preprint, version 2, 2010. arxiv:0708.2114
-/
set_option autoImplicit false
namespace Synergetics.Kelvin
open Lattice Topology Filter Set
noncomputable section

/-- Use lattice sites with a common parity in all coordinates to label the cells. -/
abbrev Index := {a : Site // BCC a}

/-- Translate the closed origin cell to its labeled center. -/
def tile (r : ℝ) (a : Index) : Set Point := {x | Cell r (x - center r a.val)}

/-- Adding two lattice sites preserves the common parity condition. -/
private theorem add_bcc {a b : Site} (ha : BCC a) (hb : BCC b) : BCC (a+b) := by
  rcases ha with h|h <;> rcases hb with k|k
  · left; intro i; simp only [Pi.add_apply]; have := h i; have := k i; omega
  · right; intro i; simp only [Pi.add_apply]; have := h i; have := k i; omega
  · right; intro i; simp only [Pi.add_apply]; have := h i; have := k i; omega
  · left; intro i; simp only [Pi.add_apply]; have := h i; have := k i; omega

/-- Negation preserves the lattice. -/
private theorem neg_bcc {a : Site} (ha : BCC a) : BCC (-a) := by
  rcases ha with h|h
  · left; intro i; simp only [Pi.neg_apply]; have := h i; omega
  · right; intro i; simp only [Pi.neg_apply]; have := h i; omega

/-- Translate both squared distances by the negative of the first center. -/
private theorem transport (r : ℝ) (x : Point) (a b : Site) :
    edgeSq (center r a) x = edgeSq 0 (x-center r a) ∧
    edgeSq (center r (a+b)) x = edgeSq (center r b) (x-center r a) := by
  simp [edgeSq,center]
  ring

/-- At positive scale, tile membership means its center is at least as close as every other center. -/
theorem nearest {r : ℝ} (hr : 0 < r) (a : Index) (x : Point) :
    x ∈ tile r a ↔ ∀ b : Site, BCC b → edgeSq (center r a.val) x ≤ edgeSq (center r b) x := by
  change Cell _ _ ↔ _
  rw [cell_iff hr, (transport r x a.val 0).1]
  constructor
  · intro h b hb
    have f := h (-a.val+b) (add_bcc (neg_bcc a.property) hb)
    rw [← (transport r x a.val _).2, add_neg_cancel_left] at f
    exact f
  · intro h b hb
    rw [← (transport r x a.val b).2]
    exact h _ (add_bcc a.property hb)

/-- Round one coordinate to a nearest index in a chosen parity class. -/
private theorem nearest_axis {r : ℝ} (hr : 0 < r) (x : ℝ) (b : ℤ) :
    ∃ a : ℤ, 2 ∣ a-b ∧ ∀ c : ℤ, 2 ∣ c-b →
      (x-2*r*a)^2 ≤ (x-2*r*c)^2 := by
  -- Shift by half a grid interval before taking the floor, so ties are allowed.
  let t := (x - 2*r*b + 2*r)/(4*r)
  let a := 2*⌊t⌋+b
  have lo := (le_div_iff₀ (by positivity : 0 < 4*r)).mp (Int.floor_le t)
  have hi := (div_lt_iff₀ (by positivity : 0 < 4*r)).mp (Int.lt_floor_add_one t)
  have hx : |x-2*r*a| ≤ 2*r := by
    unfold a
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have ha : 2 ∣ a-b := by unfold a; omega
  refine ⟨a,ha,?_⟩
  intro c hc
  by_cases h : a = c
  · rw [h]
  rw [sq_le_sq]
  apply hx.trans
  -- Other indices of this parity differ by at least two.
  rcases lt_or_gt_of_ne h with lt|lt
  · have g : (a:ℝ) + 2 ≤ c := by exact_mod_cast (show a + 2 ≤ c by omega)
    apply le_trans _ (neg_le_abs _)
    nlinarith [(abs_le.mp hx).2]
  · have g : (c:ℝ) + 2 ≤ a := by exact_mod_cast (show c + 2 ≤ a by omega)
    apply le_trans _ (le_abs_self _)
    nlinarith [(abs_le.mp hx).1]

/-- Combine three independent coordinate minima on the same parity grid. -/
private theorem nearest_grid {r : ℝ} (hr : 0 < r) (x : Point) (b : ℤ) :
    ∃ a : Site, (∀ i, 2 ∣ a i-b) ∧ ∀ c : Site, (∀ i, 2 ∣ c i-b) →
      edgeSq (center r a) x ≤ edgeSq (center r c) x := by
  choose a prop using fun i => nearest_axis hr (x i) b
  refine ⟨a, fun i => (prop i).1, ?_⟩
  intro c h
  have k (i : Fin 3) := (prop i).2 (c i) (h i)
  simp only [edgeSq,center]
  linarith [k 0,k 1,k 2]

/-- The nearer of the two grid candidates supplies a tile containing the point. -/
theorem covering {r : ℝ} (hr : 0 < r) (x : Point) : ∃ a, x ∈ tile r a := by
  -- Minimize separately on the all-even and all-odd grids.
  obtain ⟨a,ha,u⟩ := nearest_grid hr x 0
  obtain ⟨b,hb,v⟩ := nearest_grid hr x 1
  simp only [sub_zero] at ha u
  rcases le_total (edgeSq (center r a) x) (edgeSq (center r b) x) with h | h
  · refine ⟨⟨a,.inl ha⟩,(nearest hr _ _).mpr ?_⟩
    rintro c (hc|hc)
    · exact u c hc
    · exact h.trans (v c hc)
  · refine ⟨⟨b,.inr hb⟩,(nearest hr _ _).mpr ?_⟩
    rintro c (hc|hc)
    · exact h.trans (u c hc)
    · exact v c hc

/-- Distinct points have positive squared distance. -/
private theorem positive {a b : Point} (h : a ≠ b) : 0 < edgeSq a b := by
  have hd : ∃ i, b i ≠ a i := by
    by_contra! k
    exact h (funext k).symm
  obtain ⟨i,hi⟩ := hd
  have g := sq_pos_of_ne_zero (sub_ne_zero.mpr hi)
  have k (j) : 0 ≤ (b j-a j)^2 := sq_nonneg _
  unfold edgeSq
  have cases3 : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases cases3 with rfl|rfl|rfl <;> linarith [k 0,k 1,k 2]

/-- Moving along the line of centers changes the difference of squared distances linearly. -/
private theorem gap (a b x : Point) (t : ℝ) :
    edgeSq a (x + t • (b-a)) - edgeSq b (x + t • (b-a)) =
      edgeSq a x - edgeSq b x + 2*t*edgeSq a b := by
  simp only [edgeSq,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

/-- At positive scale an interior point of a tile lies strictly closer to its own
center than to any other center. -/
theorem strict {r : ℝ} (hr : 0 < r) {a b : Index} (hne : a ≠ b)
    {x : Point} (hx : x ∈ interior (tile r a)) :
    edgeSq (center r a.val) x < edgeSq (center r b.val) x := by
  have diff : center r a.val ≠ center r b.val := by
    intro h
    apply hne
    apply Subtype.ext
    funext i
    have eq := congrFun h i
    simp only [center] at eq
    exact_mod_cast mul_left_cancel₀ (by positivity : (2:ℝ)*r ≠ 0) eq
  -- A short move toward the second center stays inside the first tile.
  let y := fun t : ℝ => x + t • (center r b.val - center r a.val)
  have cont : Continuous y := continuous_const.add (continuous_id.smul continuous_const)
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), y t ∈ tile r a := by
    apply mem_nhdsWithin_of_mem_nhds
    apply cont.continuousAt.preimage_mem_nhds
    simpa [y] using mem_interior_iff_mem_nhds.mp hx
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,h⟩ := (pos.and ev).exists
  -- Compare the resulting nearest-center inequality with the strict change in the distance gap.
  have k := (nearest hr a _).mp h b.val b.property
  unfold y at k
  have p := mul_pos (by positivity : 0 < 2*t) (positive diff)
  linarith [gap (center r a.val) (center r b.val) x t]

/-- For every positive scale the translated cells cover space and distinct cells have disjoint
interiors. -/
theorem tiling {r : ℝ} (hr : 0 < r) : Dissection Set.univ (tile r) := by
  constructor
  · exact Set.eq_univ_of_forall (fun x => mem_iUnion.mpr (covering hr x))
  · intro a b h
    exact Set.disjoint_left.mpr fun _ ha hb =>
      not_le_of_gt (strict hr h ha) ((nearest hr b _).mp (interior_subset hb) a.val a.property)

end
end Synergetics.Kelvin
