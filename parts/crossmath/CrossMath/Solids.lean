import CrossMath.Symmetry
import CrossMath.Units

/-!
# The five volumes with their actual size conventions

Use the coordinates of Synergetics.Tetravolume. The cube has raw side 1,
so its face diagonal, not its edge, matches the reference tetrahedron's edge.
The rhombic dodecahedron uses the FCC Voronoi inequalities. The cuboctahedron
is the intersection of the raw side-2 cube with the ℓ¹ ball of radius 2.
-/
noncomputable section
namespace CrossMath.Solids
open Synergetics Set MeasureTheory CrossMath.Symmetry

def box (r : ℝ) : Set Point := {x | ∀ i, |x i| ≤ r}
def oct (r : ℝ) : Set Point := {x | (∑ i, |x i|) ≤ r}
def rhombic : Set Point := {x | ∀ i j, i ≠ j → |x i| + |x j| ≤ 1}
def ve := box 1 ∩ oct 2

theorem sym_box (r : ℝ) : symmetric (box r) := by
  intro g x
  simp only [box, mem_setOf, abs_turn]
  exact ⟨fun h i => by simpa using h (g.2 i), fun h i => h _⟩

theorem sym_oct (r : ℝ) : symmetric (oct r) := by
  intro g x
  simp only [oct, mem_setOf, abs_turn]
  rw [Equiv.sum_comp g.2.symm (fun i => |x i|)]

theorem sym_rhombic : symmetric rhombic := by
  intro g x
  simp only [rhombic, mem_setOf, abs_turn]
  constructor
  · intro h i j hij
    simpa using h (g.2 i) (g.2 j) (g.2.injective.ne hij)
  · intro h i j hij
    exact h _ _ (g.2.symm.injective.ne hij)

theorem sym_ve : symmetric ve :=
  fun g x => and_congr (sym_box 1 g x) (sym_oct 2 g x)

/-- On a sorted absolute chamber, only the largest coordinates matter. -/
theorem box_iff {x : Point} (hx : x ∈ cone) (r : ℝ) :
    x ∈ box r ↔ x 0 ≤ r := by
  simp only [box, mem_setOf, abs_of_nonneg (hx.2 _)]
  exact ⟨fun h => h 0, fun h i => (hx.1 (Fin.zero_le i)).trans h⟩

theorem oct_iff {x : Point} (hx : x ∈ cone) (r : ℝ) :
    x ∈ oct r ↔ x 0 + x 1 + x 2 ≤ r := by
  simp only [oct, mem_setOf, abs_of_nonneg (hx.2 _), Fin.sum_univ_three]

theorem rhombic_iff {x : Point} (hx : x ∈ cone) :
    x ∈ rhombic ↔ x 0 + x 1 ≤ 1 := by
  simp only [rhombic, mem_setOf, abs_of_nonneg (hx.2 _)]
  refine ⟨fun h => h 0 1 (by decide), ?_⟩
  intro h i j hij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact (add_le_add (hx.1 (Fin.zero_le i)) (hx.1 (by omega : (1:Fin 3) ≤ j))).trans h
  · rw [add_comm]
    exact (add_le_add (hx.1 (Fin.zero_le j)) (hx.1 (by omega : (1:Fin 3) ≤ i))).trans h

/-- Extract the three non-origin barycentric weights from an actual hull. -/
theorem hull_weights {x a b c : Point} (hx : x ∈ hull 0 a b c) :
    ∃ s t u : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ u ∧ s+t+u ≤ 1 ∧ x = s • a + t • b + u • c := by
  let p : Flags.Frame := ![0,a,b,c]
  have hp : x ∈ Flags.region p := by rw [Flags.region_eq]; exact hx
  obtain ⟨w, hw, hsum, he⟩ := Flags.weights hp
  rw [Fin.sum_univ_four] at hsum he
  refine ⟨w 1, w 2, w 3, hw 1, hw 2, hw 3, by linarith [hw 0], ?_⟩
  change w 0 • (0 : Point) + w 1 • a + w 2 • b + w 3 • c = x at he
  simpa only [smul_zero, zero_add] using he.symm

theorem in_hull (a b c : Point) (s t u : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hsu : s+t+u ≤ 1) :
    s • a + t • b + u • c ∈ hull 0 a b c := by
  simpa only [smul_zero, zero_add] using Flags.mix_mem 0 a b c (1-s-t-u) s t u
    (by linarith) hs ht hu (by ring)

def cubePart : Set Point := hull 0 ![1/2,0,0] ![1/2,1/2,0] ![1/2,1/2,1/2]

theorem cubePart_iff (x : Point) : x ∈ cubePart ↔ x ∈ cone ∧ x 0 ≤ 1/2 := by
  rw [cone_iff]
  constructor
  · intro hx
    unfold cubePart at hx
    obtain ⟨s,t,u,hs,ht,hu,hsu,rfl⟩ := hull_weights hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨h₁,h₂,h₃⟩,h₄⟩
    convert in_hull ![1/2,0,0] ![1/2,1/2,0] ![1/2,1/2,1/2]
      (2*(x 0-x 1)) (2*(x 1-x 2)) (2*x 2)
      (by linarith) (by linarith) (by linarith) (by linarith) using 1
    ext i
    fin_cases i <;> norm_num [Matrix.cons_val_two] <;> ring!

def octaPart : Set Point := hull 0 ![1,0,0] ![1/2,1/2,0] ![1/3,1/3,1/3]

theorem octaPart_iff (x : Point) : x ∈ octaPart ↔ x ∈ cone ∧ x 0+x 1+x 2 ≤ 1 := by
  rw [cone_iff]
  constructor
  · intro hx
    unfold octaPart at hx
    obtain ⟨s,t,u,hs,ht,hu,hsu,rfl⟩ := hull_weights hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨h₁,h₂,h₃⟩,h₄⟩
    convert in_hull ![1,0,0] ![1/2,1/2,0] ![1/3,1/3,1/3]
      (x 0-x 1) (2*(x 1-x 2)) (3*x 2)
      (by linarith) (by linarith) (by linarith) (by linarith) using 1
    ext i
    fin_cases i <;> norm_num [Matrix.cons_val_two] <;> ring!

def rdPart : Set Point := hull 0 ![1,0,0] ![1/2,1/2,0] ![1/2,1/2,1/2]

theorem rdPart_iff (x : Point) : x ∈ rdPart ↔ x ∈ cone ∧ x 0+x 1 ≤ 1 := by
  rw [cone_iff]
  constructor
  · intro hx
    unfold rdPart at hx
    obtain ⟨s,t,u,hs,ht,hu,hsu,rfl⟩ := hull_weights hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨h₁,h₂,h₃⟩,h₄⟩
    convert in_hull ![1,0,0] ![1/2,1/2,0] ![1/2,1/2,1/2]
      (x 0-x 1) (2*(x 1-x 2)) (2*x 2)
      (by linarith) (by linarith) (by linarith) (by linarith) using 1
    ext i
    fin_cases i <;> norm_num [Matrix.cons_val_two] <;> ring!

def squarePart : Set Point := hull 0 ![1,0,0] ![1,1,0] ![1,1/2,1/2]

theorem squarePart_iff (x : Point) : x ∈ squarePart ↔ x ∈ cone ∧ x 0 ≤ 1 ∧ x 1 + x 2 ≤ x 0 := by
  rw [cone_iff]
  constructor
  · intro hx
    unfold squarePart at hx
    obtain ⟨s,t,u,hs,ht,hu,hsu,rfl⟩ := hull_weights hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    exact ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h₁,h₂,h₃⟩,⟨h₄,h₅⟩⟩
    convert in_hull ![1,0,0] ![1,1,0] ![1,1/2,1/2]
      (x 0-x 1-x 2) (x 1-x 2) (2*x 2)
      (by linarith) (by linarith) (by linarith) (by linarith) using 1
    ext i
    fin_cases i <;> norm_num [Matrix.cons_val_two] <;> ring!

def trianglePart : Set Point := hull 0 ![1,1,0] ![1,1/2,1/2] ![2/3,2/3,2/3]

theorem trianglePart_iff (x : Point) : x ∈ trianglePart ↔ x ∈ cone ∧ x 0+x 1+x 2 ≤ 2 ∧ x 0 ≤ x 1+x 2 := by
  rw [cone_iff]
  constructor
  · intro hx
    unfold trianglePart at hx
    obtain ⟨s,t,u,hs,ht,hu,hsu,rfl⟩ := hull_weights hx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    exact ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h₁,h₂,h₃⟩,⟨h₄,h₅⟩⟩
    convert in_hull ![1,1,0] ![1,1/2,1/2] ![2/3,2/3,2/3]
      (x 1-x 2) (2*(x 0-x 1)) (3/2*(x 1+x 2-x 0))
      (by linarith) (by linarith) (by linarith) (by linarith) using 1
    ext i
    fin_cases i <;> norm_num [Matrix.cons_val_two] <;> ring!

theorem cube_volume : relativeVolume (box (1/2)) = 3 := by
  have he : (box (1/2)) ∩ cone = cubePart := by
    ext x
    rw [mem_inter_iff, cubePart_iff]
    by_cases hx : x ∈ cone
    · simp only [hx, box_iff hx, and_true, true_and]
    · simp [hx]
  rw [chamber_volume (sym_box _) he (hull_compact _ _ _ _) (convex_convexHull ℝ _)]
  norm_num [cubePart, hull_relative, tv, orient, triple, Matrix.cons_val_two, abs_div]

theorem octa_volume : relativeVolume (oct 1) = 4 := by
  have he : (oct 1) ∩ cone = octaPart := by
    ext x
    rw [mem_inter_iff, octaPart_iff]
    by_cases hx : x ∈ cone
    · simp only [hx, oct_iff hx, and_true, true_and]
    · simp [hx]
  rw [chamber_volume (sym_oct _) he (hull_compact _ _ _ _) (convex_convexHull ℝ _)]
  norm_num [octaPart, hull_relative, tv, orient, triple, Matrix.cons_val_two, abs_div]

theorem rd_volume : relativeVolume (rhombic) = 6 := by
  have he : (rhombic) ∩ cone = rdPart := by
    ext x
    rw [mem_inter_iff, rdPart_iff]
    by_cases hx : x ∈ cone
    · simp only [hx, rhombic_iff hx, and_true, true_and]
    · simp [hx]
  rw [chamber_volume (sym_rhombic) he (hull_compact _ _ _ _) (convex_convexHull ℝ _)]
  norm_num [rdPart, hull_relative, tv, orient, triple, Matrix.cons_val_two, abs_div]

def sector := ve ∩ cone

theorem sector_iff (x : Point) :
    x ∈ sector ↔ x ∈ cone ∧ x 0 ≤ 1 ∧ x 0+x 1+x 2 ≤ 2 := by
  unfold sector ve
  by_cases h : x ∈ cone
  · simp only [mem_inter_iff, box_iff h, oct_iff h, h, and_true, true_and]
  · simp [h]

theorem sector_convex : Convex ℝ sector := by
  intro x hx y hy a b ha hb hab
  rw [sector_iff, cone_iff] at hx hy ⊢
  obtain ⟨⟨x₁,x₂,x₃⟩,x₄,x₅⟩ := hx
  obtain ⟨⟨y₁,y₂,y₃⟩,y₄,y₅⟩ := hy
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨⟨add_le_add (mul_le_mul_of_nonneg_left x₁ ha) (mul_le_mul_of_nonneg_left y₁ hb),
    add_le_add (mul_le_mul_of_nonneg_left x₂ ha) (mul_le_mul_of_nonneg_left y₂ hb),
    add_nonneg (mul_nonneg ha x₃) (mul_nonneg hb y₃)⟩, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left x₄ ha, mul_le_mul_of_nonneg_left y₄ hb]
  · linarith [mul_le_mul_of_nonneg_left x₅ ha, mul_le_mul_of_nonneg_left y₅ hb]

theorem sector_split : sector = squarePart ∪ trianglePart := by
  ext x
  rw [sector_iff, mem_union, squarePart_iff, trianglePart_iff]
  by_cases h : x ∈ cone
  · simp only [h, true_and]
    constructor
    · intro hx
      rcases le_total (x 1 + x 2) (x 0) with h' | h'
      · exact Or.inl ⟨hx.1, h'⟩
      · exact Or.inr ⟨hx.2, h'⟩
    · rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩) <;> constructor <;> linarith
  · simp [h]

theorem sector_disjoint : Disjoint (interior squarePart) (interior trianglePart) := by
  rw [Set.disjoint_iff]
  intro x hx
  obtain ⟨t, ht, hh⟩ := retreat hx.1 ![1,0,0]
  have h := ((squarePart_iff _).mp hh).2.2
  have k := ((trianglePart_iff _).mp (interior_subset hx.2)).2.2
  norm_num [Matrix.cons_val_two] at h
  linarith

theorem ve_volume : relativeVolume ve = 20 := by
  let pieces (b : Bool) := if b then squarePart else trianglePart
  have D : Dissection sector pieces := by
    refine ⟨?_, ?_⟩
    · ext x
      simp [pieces, sector_split, Bool.exists_bool, or_comm]
    intro i j hij
    cases i <;> cases j
    · contradiction
    · exact sector_disjoint.symm
    · exact sector_disjoint
    · contradiction
  have hc (b : Bool) : IsCompact (pieces b) := by
    cases b <;> exact hull_compact _ _ _ _
  have hv (b : Bool) : Convex ℝ (pieces b) := by
    cases b <;> exact convex_convexHull ℝ _
  have hs : IsCompact sector := by rw [sector_split]; exact (hc true).union (hc false)
  rw [chamber_volume sym_ve (D := sector) rfl hs sector_convex, dissection_sum D hc hv]
  norm_num [Fintype.sum_bool, pieces, squarePart, trianglePart, hull_relative,
    tv, orient, triple, Matrix.cons_val_two, abs_div]

theorem hierarchy :
    relativeVolume (hull v w z apex) = 1 ∧ relativeVolume (box (1/2)) = 3 ∧
    relativeVolume (oct 1) = 4 ∧ relativeVolume rhombic = 6 ∧ relativeVolume ve = 20 :=
  ⟨(hull_relative _ _ _ _).trans reference_tv, cube_volume, octa_volume, rd_volume, ve_volume⟩

theorem volume_reference : volume.real (hull v w z apex) = 1/3 := by
  have h : box (1/2) = Icc (fun _ => -(1/2)) (fun _ => 1/2) := by
    ext x
    exact ⟨fun hx => ⟨fun i => (abs_le.mp (hx i)).1, fun i => (abs_le.mp (hx i)).2⟩,
      fun hx i => abs_le.mpr ⟨hx.1 i, hx.2 i⟩⟩
  have hc := cube_volume
  rw [relativeVolume, h, div_eq_iff unit_measure_pos.ne', measureReal_def,
     Real.volume_Icc_pi_toReal (by intro i; norm_num)] at hc
  norm_num at hc
  linarith

theorem actual_conversion (K : Set Point) :
    relativeVolume K = 3 * volume.real K := by
  rw [relativeVolume, volume_reference]
  ring

end CrossMath.Solids
