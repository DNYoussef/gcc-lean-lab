import Synergetics.Consequences
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.LinearCombination

/-!
# The equal-edge icosahedron in reference tetrahedra

The twelve points are a Cartesian model of the regular icosahedron.
We compute the measure of their convex hull by twenty pyramids from the
center. Linear support functions prove both coverage and separation.
Raw edges have length two. A final rescaling matches the supplied
reference tetrahedron whose raw edges have length √2.
-/
noncomputable section

namespace CrossMath.Icosa
open Synergetics goldenRatio

inductive Vertex where
  | a (y z : Bool)
  | b (x y : Bool)
  | c (x z : Bool)
  deriving DecidableEq, Fintype

inductive Face where
  | corner (x y z : Bool)
  | east (x y : Bool)
  | north (y z : Bool)
  | top (x z : Bool)
  deriving DecidableEq, Fintype

theorem vertex_count : Fintype.card Vertex = 12 := by decide
theorem face_count : Fintype.card Face = 20 := by decide

def s (x : Bool) : ℝ := if x then 1 else -1
@[simp] theorem s_true : s true = 1 := rfl
@[simp] theorem s_false : s false = -1 := rfl
@[simp] theorem s_sq (x : Bool) : s x ^ 2 = 1 := by cases x <;> norm_num
@[simp] theorem s_ne (x : Bool) : s x ≠ 0 := by cases x <;> norm_num
@[simp] theorem s_abs (x : Bool) : |s x| = 1 := by cases x <;> norm_num
@[simp] theorem s_inj {x y : Bool} : s x = s y ↔ x = y := by
  cases x <;> cases y <;> norm_num

def pt : Vertex → Point
  | .a y z => ![0, s y, φ*s z]
  | .b x y => ![s x, φ*s y, 0]
  | .c x z => ![φ*s x, 0, s z]

def first : Face → Vertex
  | .corner _ y z => .a y z
  | .east x _ => .c x true
  | .north y _ => .b true y
  | .top _ z => .a true z

def second : Face → Vertex
  | .corner x y _ => .b x y
  | .east x _ => .c x false
  | .north y _ => .b false y
  | .top _ z => .a false z

def third : Face → Vertex
  | .corner x _ z => .c x z
  | .east x y => .b x y
  | .north y z => .a y z
  | .top x z => .c x z

def normal : Face → Point
  | .corner x y z => ![φ*s x, φ*s y, φ*s z]
  | .east x y => ![(φ+1)*s x, s y, 0]
  | .north y z => ![0, (φ+1)*s y, s z]
  | .top x z => ![s x, 0, (φ+1)*s z]

def L (i : Face) : Point →ₗ[ℝ] ℝ :=
  normal i 0 • LinearMap.proj 0 + normal i 1 • LinearMap.proj 1 +
  normal i 2 • LinearMap.proj 2

theorem L_apply (i : Face) (p : Point) :
    L i p = normal i 0 * p 0 + normal i 1 * p 1 + normal i 2 * p 2 := rfl

private theorem gold_next : φ+1 ≠ 0 := by linarith [gold_pos]

private theorem s0 (x : Bool) : 0 ≠ s x := (s_ne x).symm
private theorem hroot : (1 : ℝ)+Real.sqrt 5 ≠ 0 := by positivity

theorem pt_injective : Function.Injective pt := by
  intro i j h
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 2
  cases i <;> cases j <;>
    simp [pt, Matrix.cons_val_two, s0, hroot] at a b c ⊢ <;> tauto

theorem normal_injective : Function.Injective normal := by
  intro i j h
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 2
  cases i <;> cases j <;>
    simp [normal, Matrix.cons_val_two, s0, hroot, gold_next] at a b c ⊢ <;> tauto

def height : ℝ := 2*φ + 1

private theorem height_pos : 0 < height := by unfold height; linarith [gold_pos]

theorem support (i : Face) (j : Vertex) : L i (pt j) ≤ height := by
  let a := normal i
  let p := pt j
  have h (k : Fin 3) : a k * p k ≤ |a k| * |p k| := by
    rw [← abs_mul]
    exact le_abs_self _
  refine (add_le_add (add_le_add (h 0) (h 1)) (h 2)).trans ?_
  have hp : 0 < φ + 1 := by linarith [gold_pos]
  cases i <;> cases j <;>
    simp [a, p, normal, pt, height, Matrix.cons_val_two, abs_mul,
      abs_of_pos gold_pos, abs_of_pos hp] <;> nlinarith only [gold_sq, one_lt_gold]

theorem on_face (i : Face) :
    L i (pt (first i)) = height ∧ L i (pt (second i)) = height ∧
    L i (pt (third i)) = height := by
  cases i <;>
    simp [L_apply, height, normal, first, second, third, pt, Matrix.cons_val_two] <;>
    ring_nf <;> simp only [s_sq, gold_sq] <;> ring_nf <;> simp <;> ring

theorem face_edges_raw (i : Face) :
    edgeSq (pt (first i)) (pt (second i)) = 2 ∧
    edgeSq (pt (second i)) (pt (third i)) = 2 ∧
    edgeSq (pt (third i)) (pt (first i)) = 2 := by
  cases i <;>
    simp [edgeSq, first, second, third, pt, Matrix.cons_val_two] <;>
    ring_nf <;> simp only [s_sq, gold_sq] <;> ring_nf <;> simp <;> ring

private theorem gold_cube : φ^3 = 2*φ+1 := by
  linear_combination (φ+1)*gold_sq

theorem face_tv (i : Face) :
    tv 0 (pt (first i)) (pt (second i)) (pt (third i)) = φ + 1 := by
  have hp : 0 < φ + 1 := by linarith [gold_pos]
  cases i with
  | corner x y z =>
    have h : orient 0 (pt (.a y z)) (pt (.b x y)) (pt (.c x z)) =
        -(2*(φ+1)) * s x * s y * s z := by
      simp [orient, triple, pt, Matrix.cons_val_two]
      linear_combination -(s x*s y*s z)*gold_cube
    rw [tv, first, second, third, h]
    simp [abs_mul, abs_of_pos hp]
  | east x y =>
    have h : orient 0 (pt (.c x true)) (pt (.c x false)) (pt (.b x y)) =
        2*(φ+1) * s x * s y := by
      simp [orient, triple, pt, Matrix.cons_val_two]
      linear_combination (2*s x*s y)*gold_sq
    rw [tv, first, second, third, h]
    simp [abs_mul, abs_of_pos hp]
  | north y z =>
    have h : orient 0 (pt (.b true y)) (pt (.b false y)) (pt (.a y z)) =
        2*(φ+1) * s y * s z := by
      simp [orient, triple, pt, Matrix.cons_val_two]
      linear_combination (2*s y*s z)*gold_sq
    rw [tv, first, second, third, h]
    simp [abs_mul, abs_of_pos hp]
  | top x z =>
    have h : orient 0 (pt (.a true z)) (pt (.a false z)) (pt (.c x z)) =
        2*(φ+1) * s x * s z := by
      simp [orient, triple, pt, Matrix.cons_val_two]
      linear_combination (2*s x*s z)*gold_sq
    rw [tv, first, second, third, h]
    simp [abs_mul, abs_of_pos hp]

def raw : Set Point := convexHull ℝ (Set.range pt)
def part (i : Face) : Set Point :=
  hull 0 (pt (first i)) (pt (second i)) (pt (third i))

theorem support_raw (i : Face) {p : Point} (hp : p ∈ raw) : L i p ≤ height := by
  refine convexHull_min ?_ (convex_halfSpace_le (L i).isLinear height) hp
  rintro _ ⟨j,rfl⟩
  exact support i j

theorem center_mem : (0 : Point) ∈ raw := by
  have h (j : Vertex) : pt j ∈ raw :=
    subset_convexHull ℝ _ (Set.mem_range_self _)
  have hm := (convex_convexHull ℝ (Set.range pt)) (h (.a true true)) (h (.a false false))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  convert hm using 1
  funext i
  fin_cases i <;> simp [pt, Matrix.cons_val_two]

theorem part_subset (i : Face) : part i ⊆ raw := by
  apply convexHull_min _ (convex_convexHull ℝ _)
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact center_mem
  all_goals exact subset_convexHull ℝ _ (Set.mem_range_self _)

/-- In the pyramid under face i, the i-th linear form is maximal. -/
theorem dominates (i j : Face) {p : Point} (hp : p ∈ part i) : L j p ≤ L i p := by
  apply sub_nonpos.mp
  change (L j - L i) p ≤ 0
  refine convexHull_min ?_ (convex_halfSpace_le (L j - L i).isLinear 0) hp
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  change (L j - L i) x ≤ 0
  rw [LinearMap.sub_apply, sub_nonpos]
  obtain ⟨ha,hb,hc⟩ := on_face i
  rcases hx with rfl|rfl|rfl|rfl
  · simp
  · exact (support j _).trans_eq ha.symm
  · exact (support j _).trans_eq hb.symm
  · exact (support j _).trans_eq hc.symm

private theorem L_injective : Function.Injective L := by
  intro i j h
  apply normal_injective
  have a := DFunLike.congr_fun h v
  have b := DFunLike.congr_fun h w
  have c := DFunLike.congr_fun h z
  simp [L_apply, v,w,z, Matrix.cons_val_two] at a b c
  funext k
  fin_cases k
  · exact a
  · exact b
  · exact c

/-- A tie between different maximal forms lies in a proper hyperplane. -/
theorem separate (i j : Face) (hij : i ≠ j) :
    Disjoint (interior (part i)) (interior (part j)) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  intro h
  have htop := (isOpen_interior.inter isOpen_interior).affineSpan_eq_top h
  have hsub : affineSpan ℝ (interior (part i) ∩ interior (part j)) ≤
      (LinearMap.ker (L i - L j)).toAffineSubspace := by
    rw [affineSpan_le]
    rintro x ⟨hi,hj⟩
    apply LinearMap.mem_ker.mpr
    exact sub_eq_zero.mpr (le_antisymm (dominates j i (interior_subset hj))
      (dominates i j (interior_subset hi)))
  rw [htop] at hsub
  apply hij
  apply L_injective
  apply LinearMap.ext
  intro p
  have hm : p ∈ LinearMap.ker (L i - L j) := hsub (show p ∈ (⊤ : AffineSubspace ℝ Point) by simp)
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp hm)

/-! ## Every ray meets one of the twenty triangles -/

/-- Nonnegative coefficients put the point in the cone. The support
inequality bounds their sum, so it belongs to the truncated cone. -/
private theorem combo {p : Point} {i : Face} (h : L i p ≤ height)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : a • pt (first i) + b • pt (second i) + c • pt (third i) = p) :
    p ∈ part i := by
  obtain ⟨hx,hy,hz⟩ := on_face i
  rw [← he, map_add, map_add, map_smul, map_smul, map_smul, hx, hy, hz,
    smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  have hd : 0 ≤ 1-a-b-c := by
    apply nonneg_of_mul_nonneg_right _ height_pos
    linarith
  have hm := Flags.mix_mem 0 (pt (first i)) (pt (second i)) (pt (third i))
    _ _ _ _ hd ha hb hc (by ring)
  rw [smul_zero,zero_add,he] at hm
  exact hm

private def octant (x y z : Bool) (X Y Z : ℝ) : Point :=
  ![s x * X, s y * Y, s z * Z]

/-- First barycentric coordinate in the cone on the corner triangle. -/
private def coeff (X Y Z : ℝ) :=
  (φ - 1) * (-X + (φ - 1)*Y + φ*Z) / 2

private theorem coeff_identity (X Y Z : ℝ) :
    coeff Z X Y + φ * coeff Y Z X = X := by
  unfold coeff
  linear_combination ((φ+1)*X + (φ-1)*Z) / 2 * gold_sq

private theorem through_corner {x y z : Bool} {X Y Z : ℝ}
    (hp : L (.corner x y z) (octant x y z X Y Z) ≤ height)
    (ha : 0 ≤ coeff X Y Z) (hb : 0 ≤ coeff Z X Y) (hc : 0 ≤ coeff Y Z X) :
    octant x y z X Y Z ∈ part (.corner x y z) := by
  apply combo hp ha hb hc
  funext i
  fin_cases i <;> simp [first,second,third,pt,octant,Matrix.cons_val_two]
  · linear_combination (s x)*coeff_identity X Y Z
  · linear_combination (s y)*coeff_identity Y Z X
  · linear_combination (s z)*coeff_identity Z X Y

private theorem axial {X Y Z : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (h : coeff X Y Z ≤ 0) (z : Bool) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    φ*(a+b)+c = X ∧ φ*c = Y ∧ a-b = s z * Z := by
  refine ⟨(Z+s z*Z)/2 - coeff X Y Z, (Z-s z*Z)/2 - coeff X Y Z, (φ-1)*Y,
    ?_, ?_, mul_nonneg (sub_nonneg.mpr one_lt_gold.le) hY, ?_, ?_, ?_⟩
  · cases z <;> simp only [s_true, s_false] <;> linarith
  · cases z <;> simp only [s_true, s_false] <;> linarith
  · unfold coeff
    linear_combination (X - (φ-1)*Y - φ*Z)*gold_sq
  · linear_combination Y*gold_sq
  · ring

/-- The central cone is selected by three nonnegative coordinates.
A negative coordinate selects the neighboring axial triangle. -/
private theorem through_octant (x y z : Bool) {X Y Z : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (h : ∀ i, L i (octant x y z X Y Z) ≤ height) :
    ∃ i, octant x y z X Y Z ∈ part i := by
  rcases le_total (coeff X Y Z) 0 with he|ha
  · obtain ⟨a,b,c,ha,hb,hc,h₁,h₂,h₃⟩ := axial hY hZ he z
    refine ⟨.east x y, combo (h (.east x y)) ha hb hc ?_⟩
    funext i
    fin_cases i <;> simp [first,second,third,pt,octant,Matrix.cons_val_two]
    · linear_combination (s x)*h₁
    · linear_combination (s y)*h₂
    · linear_combination h₃
  rcases le_total (coeff Y Z X) 0 with hn|hc
  · obtain ⟨a,b,c,h₁,h₂,h₃,h₄,h₅,h₆⟩ := axial hZ hX hn x
    refine ⟨.north y z, combo (h (.north y z)) h₁ h₂ h₃ ?_⟩
    funext i
    fin_cases i <;> simp [first,second,third,pt,octant,Matrix.cons_val_two]
    · linear_combination h₆
    · linear_combination (s y)*h₄
    · linear_combination (s z)*h₅
  rcases le_total (coeff Z X Y) 0 with ht|hb
  · obtain ⟨a,b,c,h₁,h₂,h₃,h₄,h₅,h₆⟩ := axial hX hY ht y
    refine ⟨.top x z, combo (h (.top x z)) h₁ h₂ h₃ ?_⟩
    funext i
    fin_cases i <;> simp [first,second,third,pt,octant,Matrix.cons_val_two]
    · linear_combination (s x)*h₅
    · linear_combination h₆
    · linear_combination (s z)*h₄
  exact ⟨.corner x y z, through_corner (h _) ha hb hc⟩

private theorem choose_sign (r : ℝ) : ∃ x : Bool, s x * |r| = r := by
  rcases le_total 0 r with h|h
  · exact ⟨true, by simp [abs_of_nonneg h]⟩
  · exact ⟨false, by simp [abs_of_nonpos h]⟩

theorem through_face {p : Point} (hp : ∀ i, L i p ≤ height) : ∃ i, p ∈ part i := by
  obtain ⟨x,hx⟩ := choose_sign (p 0)
  obtain ⟨y,hy⟩ := choose_sign (p 1)
  obtain ⟨z,hz⟩ := choose_sign (p 2)
  have he : octant x y z |p 0| |p 1| |p 2| = p := by
    funext k
    fin_cases k
    · exact hx
    · exact hy
    · exact hz
  rw [← he] at hp ⊢
  exact through_octant _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hp

theorem raw_iff (p : Point) : p ∈ raw ↔ ∀ i, L i p ≤ height := by
  refine ⟨fun h i => support_raw i h, fun h => ?_⟩
  obtain ⟨i,hi⟩ := through_face h
  exact part_subset i hi

theorem dissection : Dissection raw part := by
  refine ⟨Set.Subset.antisymm (Set.iUnion_subset part_subset) ?_, separate⟩
  intro p hp
  exact Set.mem_iUnion.mpr (through_face ((raw_iff p).mp hp))

theorem raw_volume : relativeVolume raw = 20 * (φ+1) := by
  rw [dissection_sum dissection (fun _ => hull_compact _ _ _ _)
    (fun _ => convex_convexHull _ _)]
  simp [part, hull_relative, face_tv, face_count]
  ring

/-! ## Match the reference edge -/

open scoped Pointwise
open MeasureTheory

def scale : ℝ := Real.sqrt 2 / 2

def vertex (j : Vertex) : Point := scale • pt j

def solid : Set Point := convexHull ℝ (Set.range vertex)

theorem scale_pos : 0 < scale := by unfold scale; positivity

theorem scale_sq : scale ^ 2 = 1/2 := by
  rw [scale, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem vertex_injective : Function.Injective vertex := by
  intro i j h
  apply pt_injective
  exact (smul_right_injective _ scale_pos.ne') h

theorem edge_scaled (i j : Vertex) :
    edgeSq (vertex i) (vertex j) = 1/2 * edgeSq (pt i) (pt j) := by
  rw [← scale_sq]
  simp only [edgeSq, vertex, Pi.smul_apply, smul_eq_mul]
  ring

/-- All twenty support triangles have the six-edge reference scale. -/
theorem face_edges (i : Face) :
    edgeSq (vertex (first i)) (vertex (second i)) = 1 ∧
    edgeSq (vertex (second i)) (vertex (third i)) = 1 ∧
    edgeSq (vertex (third i)) (vertex (first i)) = 1 := by
  obtain ⟨ha,hb,hc⟩ := face_edges_raw i
  rw [edge_scaled, edge_scaled, edge_scaled, ha, hb, hc]
  norm_num

theorem solid_scaled : solid = scale • raw := by
  have he : Set.range vertex = scale • Set.range pt := by
    change Set.range ((fun p : Point => scale • p) ∘ pt) =
      (fun p : Point => scale • p) '' Set.range pt
    rw [Set.range_comp]
  rw [solid, he, convexHull_smul, raw]

theorem volume_scaled : relativeVolume solid = scale^3 * (20 * (φ+1)) := by
  rw [solid_scaled, ← raw_volume]
  have h : Module.finrank ℝ Point = 3 := by rw [Module.finrank_pi, Fintype.card_fin]
  simp only [relativeVolume, measureReal_def]
  rw [Measure.addHaar_smul_of_nonneg _ scale_pos.le, h, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg scale_pos.le 3)]
  ring

/-- Lebesgue volume of the actual convex hull divided by the volume of
the supplied regular tetrahedron of the same edge length. -/
theorem relative_volume :
    relativeVolume solid = 5 * (3 + Real.sqrt 5) / Real.sqrt 2 := by
  rw [volume_scaled, pow_succ, scale_sq, scale, Real.goldenRatio]
  apply (eq_div_iff (by positivity : Real.sqrt 2 ≠ 0)).mpr
  linear_combination (5 * (3+Real.sqrt 5) / 2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

/-! ## Exact exposed faces and incidence counts -/

private theorem pair_match (a b c d : Bool) :
    φ*s a*s b + (φ+1)*s c*s d = height ↔ a=b ∧ c=d := by
  have hm (x y : Bool) : s x * s y = if x=y then 1 else -1 := by
    cases x <;> cases y <;> norm_num
  rw [mul_assoc, mul_assoc (φ+1), hm, hm, height]
  by_cases h : a = b <;> by_cases k : c = d <;> simp [h,k] <;> linarith [gold_pos,Real.sqrt_nonneg 5]

private theorem pair_corner (a b c d : Bool) :
    φ*s a*s b + φ*s c*(φ*s d) = height ↔ a=b ∧ c=d := by
  rw [show φ*s c*(φ*s d) = (φ+1)*s c*s d by linear_combination (s c*s d)*gold_sq]
  exact pair_match _ _ _ _

private theorem pair_axis (a b c d : Bool) :
    (φ+1)*s a*s b + s c*(φ*s d) = height ↔ a=b ∧ c=d := by
  rw [add_comm, show s c*(φ*s d) = φ*s c*s d by ring, pair_match, and_comm]

private theorem corner_reverse (a b c d : Bool) :
    φ*s c*(φ*s d) + φ*s a*s b = height ↔ a=b ∧ c=d := by
  rw [add_comm, pair_corner]

private theorem axis_reverse (a b c d : Bool) :
    s c*(φ*s d) + (φ+1)*s a*s b = height ↔ a=b ∧ c=d := by
  rw [add_comm, pair_axis]

private theorem one_axis (a b : Bool) :
    (φ+1)*s a*(φ*s b) = height ↔ a=b := by
  rw [show (φ+1)*s a*(φ*s b) = height * (s a*s b) by
    unfold height
    linear_combination (s a*s b)*gold_sq]
  have hh : 0 < height := by unfold height; linarith [gold_pos,Real.sqrt_nonneg 5]
  cases a <;> cases b <;> simp <;> linarith

private theorem off_axis (a b : Bool) : s a*s b ≠ height := by
  cases a <;> cases b <;> simp [height] <;> linarith [gold_pos,Real.sqrt_nonneg 5]

/-- The indicated plane contains exactly the three designated vertices. -/
theorem support_eq_iff (i : Face) (j : Vertex) :
    L i (pt j) = height ↔ j = first i ∨ j = second i ∨ j = third i := by
  have bits (p : Prop) (b : Bool) : p ↔ (p ∧ b = true ∨ p ∧ b = false) := by
    cases b <;> simp
  cases i <;> cases j <;>
    simp [L_apply,normal,pt,first,second,third,Matrix.cons_val_two,
      pair_corner, pair_axis,one_axis,off_axis,corner_reverse,axis_reverse] <;>
    simp [eq_comm, and_comm] <;> exact bits _ _

def triangle (i : Face) : Set Point :=
  convexHull ℝ {pt (first i), pt (second i), pt (third i)}

private theorem convex_with_face (f : Point →ₗ[ℝ] ℝ) (r : ℝ) {t : Set Point}
    (ht : Convex ℝ t) :
    Convex ℝ {p | f p ≤ r ∧ (f p = r → p ∈ t)} := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
  refine ⟨convex_halfSpace_le f.isLinear r hx hy ha hb hab, ?_⟩
  intro he
  rcases ha.eq_or_lt with ha|ha
  · rw [← ha, show b = 1 by linarith, zero_smul, zero_add, one_smul] at he ⊢
    exact hy' he
  rcases hb.eq_or_lt with hb|hb
  · rw [← hb, show a = 1 by linarith, zero_smul, add_zero, one_smul] at he ⊢
    exact hx' he
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  have hx0 : f x = r := by
    apply hx.antisymm
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [he, mul_le_mul_of_nonneg_left hy hb.le,
      congrArg (fun z => z * r) hab]
  have hy0 : f y = r := by
    apply hy.antisymm
    apply le_of_mul_le_mul_left _ hb
    nlinarith only [he, mul_le_mul_of_nonneg_left hx ha.le,
      congrArg (fun z => z * r) hab]
  exact ht (hx' hx0) (hy' hy0) ha.le hb.le hab

theorem exposed (i : Face) : raw ∩ {p | L i p = height} = triangle i := by
  apply Set.Subset.antisymm
  · have h : raw ⊆ {p | L i p ≤ height ∧ (L i p = height → p ∈ triangle i)} := by
      refine convexHull_min ?_ (convex_with_face _ _ (convex_convexHull _ _))
      rintro _ ⟨j,rfl⟩
      refine ⟨support _ _, fun he => ?_⟩
      apply subset_convexHull
      rcases (support_eq_iff _ _).mp he with rfl|rfl|rfl <;> simp
    exact fun _ hp => (h hp.1).2 hp.2
  · apply convexHull_min _ ((convex_convexHull ℝ _).inter
      (convex_hyperplane (L i).isLinear height))
    intro x hx
    obtain ⟨ha,hb,hc⟩ := on_face i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨subset_convexHull ℝ _ (Set.mem_range_self _),ha⟩
    · exact ⟨subset_convexHull ℝ _ (Set.mem_range_self _),hb⟩
    · exact ⟨subset_convexHull ℝ _ (Set.mem_range_self _),hc⟩

def labels (i : Face) : Finset Vertex := {first i, second i, third i}
def faceFamily : Finset (Finset Vertex) := Finset.univ.image labels


private theorem closed_raw : IsClosed raw := by
  have eq : raw = ⋂ i, {p | L i p ≤ height} := by
    ext p
    simp only [raw_iff,Set.mem_iInter,Set.mem_setOf_eq]
  rw [eq]
  exact isClosed_iInter (fun i =>
    isClosed_le (L i).continuous_of_finiteDimensional continuous_const)

theorem interior_iff (p : Point) : p ∈ interior raw ↔ ∀ i, L i p < height := by
  constructor
  · intro hp i
    have ho : IsOpen {t : ℝ | t • p ∈ interior raw} :=
      isOpen_interior.preimage (continuous_id.smul (continuous_const (y := p)))
    obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp ho (1:ℝ) (by simpa using hp)
    have hm : 1 + ε/2 ∈ Metric.ball (1:ℝ) ε := by
      rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (by positivity)]
      linarith
    have hm' : (1+ε/2) • p ∈ interior raw := hsub hm
    have hle := support_raw i (interior_subset hm')
    rw [map_smul,smul_eq_mul] at hle
    have hh : 0 < height := by unfold height; linarith [gold_pos]
    by_contra! h
    nlinarith [mul_pos hε (hh.trans_le h)]
  · intro hp
    have ho : IsOpen (⋂ i, {p | L i p < height}) :=
      isOpen_iInter_of_finite (fun i =>
        isOpen_lt (L i).continuous_of_finiteDimensional continuous_const)
    apply interior_maximal _ ho (Set.mem_iInter.mpr hp)
    intro x hx
    exact (raw_iff x).mpr (fun i => le_of_lt (Set.mem_iInter.mp hx i))

theorem boundary_raw : frontier raw = ⋃ i, triangle i := by
  rw [frontier,closed_raw.closure_eq]
  ext p
  simp only [Set.mem_diff,interior_iff,Set.mem_iUnion,← exposed,Set.mem_inter_iff,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨hp, hn⟩
    push_neg at hn
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,hp,le_antisymm (support_raw i hp) hi⟩
  · rintro ⟨i,hp,he⟩
    exact ⟨hp,fun h => (h i).ne he⟩

/-- For the scaled solid as well, the entire topological boundary consists
of the twenty listed triangles. -/
theorem boundary_solid : frontier solid = ⋃ i, convexHull ℝ
    {vertex (first i), vertex (second i), vertex (third i)} := by
  have he : scale • frontier raw = frontier (scale • raw) :=
    (Homeomorph.smulOfNeZero scale scale_pos.ne').image_frontier raw
  rw [solid_scaled, ← he, boundary_raw, Set.smul_set_iUnion]
  simp only [triangle, ← convexHull_smul, Set.smul_set_insert,
    Set.smul_set_singleton, vertex]

/-! ## Combinatorial incidence -/

theorem labels_injective : Function.Injective labels := by
  have h : ∀ i j : Face, labels i = labels j → i = j := by decide
  exact fun _ _ => h _ _

theorem faceFamily_count : faceFamily.card = 20 := by
  rw [faceFamily, Finset.card_image_of_injective _ labels_injective,
    Finset.card_univ,face_count]

theorem five_triangles (j : Vertex) : (faceFamily.filter (fun f => j ∈ f)).card = 5 := by
  rw [faceFamily, Finset.filter_image, Finset.card_image_of_injective _ labels_injective]
  revert j
  decide

theorem all_vertices : Boundary.vertices faceFamily = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro j
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0 < (faceFamily.filter (fun f => j ∈ f)).card by
    rw [five_triangles]; decide)
  obtain ⟨hf,hj⟩ := Finset.mem_filter.mp hf
  exact Finset.mem_biUnion.mpr ⟨f,hf,hj⟩

private theorem listed :
    ∀ i : Face, pairs (labels i) = {{first i, second i},
      {second i, third i}, {third i, first i}} := by decide

private theorem ab : ∀ i : Face,
    ((Finset.univ : Finset Face).filter fun j => first i ∈ labels j ∧ second i ∈ labels j).card = 2 := by
  decide

private theorem bc : ∀ i : Face,
    ((Finset.univ : Finset Face).filter fun j => second i ∈ labels j ∧ third i ∈ labels j).card = 2 := by
  decide

private theorem ca : ∀ i : Face,
    ((Finset.univ : Finset Face).filter fun j => third i ∈ labels j ∧ first i ∈ labels j).card = 2 := by
  decide

private theorem two_owners (i : Face) (e : Finset Vertex) (he : e ∈ pairs (labels i)) :
    ((Finset.univ : Finset Face).filter fun j => e ⊆ labels j).card = 2 := by
  rw [listed] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using ab i
  · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using bc i
  · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using ca i

theorem closed_triangles : Boundary.closedTriangles faceFamily := by
  constructor
  · intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    revert i
    decide
  · intro e he
    obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    have hc := (mem_pairs.mp he).2
    rw [faceFamily, Finset.filter_image, Finset.card_image_of_injective _ labels_injective]
    simpa only [mem_pairs, hc, and_true] using two_owners i e he

theorem edge_count : (Boundary.edges faceFamily).card = 30 := by
  have h := Boundary.double_count faceFamily closed_triangles
  rw [faceFamily_count] at h
  omega

end CrossMath.Icosa
