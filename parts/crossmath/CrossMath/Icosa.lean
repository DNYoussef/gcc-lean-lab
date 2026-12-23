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

The coordinates in `pt` are those of [CotfasGazeau2009], Section 3.3. For the supporting planes
compare [Onaka2006], equations (10) and (11). There are four opposite pairs with three equal
absolute coefficients and six pairs with one zero coefficient. The common `height` is a
functional value. The normals are not unit vectors.

Each candidate plane meets the convex hull in the hull of just the vertices on it [ETH2025],
Lemma 10.4. For the reverse inclusion in `raw_iff`, `through_face` gives nonnegative coordinates
in a pyramid over one of the triangles. The support bound leaves a nonnegative weight for the
origin. A point shared by two pyramids ties their two linear forms, so their interiors are
disjoint.

Summing twenty pyramids as in [EpsilonCamp2011], p. 46 of the electronic copy, gives
`raw_volume`. Shrinking the lengths by the square root of one half matches the reference edge.
The ratio in `relative_volume` is five times the square root of two times the square of the
golden ratio [Gray2007], p. 3, with equal edge lengths. The boundary statement `boundary_solid`
and the counts use the same twenty triangles. Compare the incidence lists on pp. 5-6 of
[Gray2007].

References
[CotfasGazeau2009] N. Cotfas and J. P. Gazeau, Finite tight frames and some applications,
Preprint version 4, 2009, arXiv:0803.0077.
[Onaka2006] S. Onaka, Simple equations giving shapes of various convex polyhedra: the regular
polyhedra and polyhedra composed of crystallographically low-index planes, Philosophical
Magazine Letters, 2006, doi:10.1080/09500830600603050.
[ETH2025] ETH Zurich, Convex Polytopes, Geometry C and A course notes, Chapter 10, 2025.
[EpsilonCamp2011] Epsilon Camp, Euclid's Elements: Introduction to Proofs, University of Georgia
hosted notes, 2011.
[Gray2007] R. W. Gray, Icosahedron, Encyclopedia Polyhedra, 2007.
-/
noncomputable section

namespace CrossMath.Icosa
open Synergetics goldenRatio

/-- Choose the zero coordinate and the signs of the other two coordinates. -/
inductive Vertex where
  | a (y z : Bool)
  | b (x y : Bool)
  | c (x z : Bool)
  deriving DecidableEq, Fintype

/-- Use eight corner triangles and three groups of four triangles near the coordinate axes. -/
inductive Face where
  | corner (x y z : Bool)
  | east (x y : Bool)
  | north (y z : Bool)
  | top (x z : Bool)
  deriving DecidableEq, Fintype

/-- The three coordinate choices with four sign choices give twelve vertex labels. -/
theorem vertex_count : Fintype.card Vertex = 12 := by decide
/-- The four face constructors together give twenty labels. -/
theorem face_count : Fintype.card Face = 20 := by decide

/-- Convert a Boolean choice to a sign. -/
def s (x : Bool) : ℝ := if x then 1 else -1
/-- True selects positive one. -/
@[simp] theorem s_true : s true = 1 := rfl
/-- False selects negative one. -/
@[simp] theorem s_false : s false = -1 := rfl
/-- Squaring removes the sign. -/
@[simp] theorem s_sq (x : Bool) : s x ^ 2 = 1 := by cases x <;> norm_num
/-- A chosen sign never vanishes. -/
@[simp] theorem s_ne (x : Bool) : s x ≠ 0 := by cases x <;> norm_num
/-- Both sign values have absolute value one. -/
@[simp] theorem s_abs (x : Bool) : |s x| = 1 := by cases x <;> norm_num
/-- The sign determines the Boolean choice. -/
@[simp] theorem s_inj {x y : Bool} : s x = s y ↔ x = y := by
  cases x <;> cases y <;> norm_num

/-- Use the three cyclic arrangements of zero, one and the golden ratio with independent signs. -/
def pt : Vertex → Point
  | .a y z => ![0, s y, φ*s z]
  | .b x y => ![s x, φ*s y, 0]
  | .c x z => ![φ*s x, 0, s z]

/-- Select the first vertex of each proposed face. -/
def first : Face → Vertex
  | .corner _ y z => .a y z
  | .east x _ => .c x true
  | .north y _ => .b true y
  | .top _ z => .a true z

/-- Select the second vertex of each proposed face. -/
def second : Face → Vertex
  | .corner x y _ => .b x y
  | .east x _ => .c x false
  | .north y _ => .b false y
  | .top _ z => .a false z

/-- Complete each triangle with its third vertex. -/
def third : Face → Vertex
  | .corner x _ z => .c x z
  | .east x y => .b x y
  | .north y z => .a y z
  | .top x z => .c x z

/-- An outward normal for each proposed face, scaled to give the same support value on every
face. -/
def normal : Face → Point
  | .corner x y z => ![φ*s x, φ*s y, φ*s z]
  | .east x y => ![(φ+1)*s x, s y, 0]
  | .north y z => ![0, (φ+1)*s y, s z]
  | .top x z => ![s x, 0, (φ+1)*s z]

/-- Pair a point with the chosen face normal to get a linear functional. -/
def L (i : Face) : Point →ₗ[ℝ] ℝ :=
  normal i 0 • LinearMap.proj 0 + normal i 1 • LinearMap.proj 1 +
  normal i 2 • LinearMap.proj 2

/-- Expand that pairing in the three coordinates. -/
theorem L_apply (i : Face) (p : Point) :
    L i p = normal i 0 * p 0 + normal i 1 * p 1 + normal i 2 * p 2 := rfl

/-- The coefficient one above the golden ratio is nonzero. -/
private theorem gold_next : φ+1 ≠ 0 := by linarith [gold_pos]

/-- A sign differs from zero in either comparison order. -/
private theorem s0 (x : Bool) : 0 ≠ s x := (s_ne x).symm
/-- The numerator of the golden ratio is nonzero. -/
private theorem hroot : (1 : ℝ)+Real.sqrt 5 ≠ 0 := by positivity

/-- Different labels specify different points. -/
theorem pt_injective : Function.Injective pt := by
  intro i j h
  -- Read each coordinate separately to distinguish zero positions and then signs.
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 2
  cases i <;> cases j <;>
    simp [pt, Matrix.cons_val_two, s0, hroot] at a b c ⊢ <;> tauto

/-- The twenty proposed outward normals are distinct. -/
theorem normal_injective : Function.Injective normal := by
  intro i j h
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 2
  cases i <;> cases j <;>
    simp [normal, Matrix.cons_val_two, s0, hroot, gold_next] at a b c ⊢ <;> tauto

/-- Common value of the linear functionals on their face planes. -/
def height : ℝ := 2*φ + 1

/-- The support value is strictly positive. -/
private theorem height_pos : 0 < height := by unfold height; linarith [gold_pos]

/-- Every listed vertex satisfies every proposed supporting inequality. -/
theorem support (i : Face) (j : Vertex) : L i (pt j) ≤ height := by
  let a := normal i
  let p := pt j
  -- First bound each signed product by its magnitude. Only the coordinate patterns remain.
  have h (k : Fin 3) : a k * p k ≤ |a k| * |p k| := by
    rw [← abs_mul]
    exact le_abs_self _
  refine (add_le_add (add_le_add (h 0) (h 1)) (h 2)).trans ?_
  have hp : 0 < φ + 1 := by linarith [gold_pos]
  cases i <;> cases j <;>
    simp [a, p, normal, pt, height, Matrix.cons_val_two, abs_mul,
      abs_of_pos gold_pos, abs_of_pos hp] <;> nlinarith only [gold_sq, one_lt_gold]

/-- The three designated vertices attain the support value. -/
theorem on_face (i : Face) :
    L i (pt (first i)) = height ∧ L i (pt (second i)) = height ∧
    L i (pt (third i)) = height := by
  cases i <;>
    simp [L_apply, height, normal, first, second, third, pt, Matrix.cons_val_two] <;>
    ring_nf <;> simp only [s_sq, gold_sq] <;> ring_nf <;> simp <;> ring

/-- The three raw sides have normalized squared length two, hence Euclidean length two. -/
theorem face_edges_raw (i : Face) :
    edgeSq (pt (first i)) (pt (second i)) = 2 ∧
    edgeSq (pt (second i)) (pt (third i)) = 2 ∧
    edgeSq (pt (third i)) (pt (first i)) = 2 := by
  cases i <;>
    simp [edgeSq, first, second, third, pt, Matrix.cons_val_two] <;>
    ring_nf <;> simp only [s_sq, gold_sq] <;> ring_nf <;> simp <;> ring

/-- Reduce the cube of the golden ratio to the common support value. -/
private theorem gold_cube : φ^3 = 2*φ+1 := by
  linear_combination (φ+1)*gold_sq

/-- Each pyramid from the origin to a raw triangle has relative volume one plus the golden
ratio. -/
theorem face_tv (i : Face) :
    tv 0 (pt (first i)) (pt (second i)) (pt (third i)) = φ + 1 := by
  have hp : 0 < φ + 1 := by linarith [gold_pos]
  cases i with
  -- For a corner all three signs enter the determinant.
  | corner x y z =>
    have h : orient 0 (pt (.a y z)) (pt (.b x y)) (pt (.c x z)) =
        -(2*(φ+1)) * s x * s y * s z := by
      simp [orient, triple, pt, Matrix.cons_val_two]
      linear_combination -(s x*s y*s z)*gold_cube
    rw [tv, first, second, third, h]
    simp [abs_mul, abs_of_pos hp]
  -- The axial cases need only the two signs fixing the axis and the adjacent side.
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

/-- The unscaled solid is the convex hull of the twelve points. -/
def raw : Set Point := convexHull ℝ (Set.range pt)
/-- Join one face triangle to the origin. -/
def part (i : Face) : Set Point :=
  hull 0 (pt (first i)) (pt (second i)) (pt (third i))

/-- The vertex bounds extend to the entire raw convex hull. -/
theorem support_raw (i : Face) {p : Point} (hp : p ∈ raw) : L i p ≤ height := by
  refine convexHull_min ?_ (convex_halfSpace_le (L i).isLinear height) hp
  rintro _ ⟨j,rfl⟩
  exact support i j

/-- The origin is the midpoint of two opposite vertices. -/
theorem center_mem : (0 : Point) ∈ raw := by
  have h (j : Vertex) : pt j ∈ raw :=
    subset_convexHull ℝ _ (Set.mem_range_self _)
  -- Average a vertex with its negative.
  have hm := (convex_convexHull ℝ (Set.range pt)) (h (.a true true)) (h (.a false false))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  convert hm using 1
  funext i
  fin_cases i <;> simp [pt, Matrix.cons_val_two]

/-- Every pyramid lies in the raw convex hull. -/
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
  -- Compare the two functionals at the four generating points of the pyramid.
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

/-- The values on three coordinate vectors recover the face normal and hence the label. -/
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
  -- A nonempty open intersection would span the ambient affine space.
  have htop := (isOpen_interior.inter isOpen_interior).affineSpan_eq_top h
  have hsub : affineSpan ℝ (interior (part i) ∩ interior (part j)) ≤
      (LinearMap.ker (L i - L j)).toAffineSubspace := by
    rw [affineSpan_le]
    rintro x ⟨hi,hj⟩
    apply LinearMap.mem_ker.mpr
    -- Both functionals dominate there, so their difference vanishes throughout this
    -- intersection.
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
  -- The unused coefficient is the weight of the origin.
  have hd : 0 ≤ 1-a-b-c := by
    apply nonneg_of_mul_nonneg_right _ height_pos
    linarith
  have hm := Flags.mix_mem 0 (pt (first i)) (pt (second i)) (pt (third i))
    _ _ _ _ hd ha hb hc (by ring)
  rw [smul_zero,zero_add,he] at hm
  exact hm

/-- Apply the prescribed signs to the three coordinates. -/
private def octant (x y z : Bool) (X Y Z : ℝ) : Point :=
  ![s x * X, s y * Y, s z * Z]

/-- First barycentric coordinate in the cone on the corner triangle. -/
private def coeff (X Y Z : ℝ) :=
  (φ - 1) * (-X + (φ - 1)*Y + φ*Z) / 2

/-- The cyclic coefficient formulas recover the first coordinate. -/
private theorem coeff_identity (X Y Z : ℝ) :
    coeff Z X Y + φ * coeff Y Z X = X := by
  unfold coeff
  linear_combination ((φ+1)*X + (φ-1)*Z) / 2 * gold_sq

/-- Three nonnegative corner coefficients and the support bound put a point in the corner
pyramid. -/
private theorem through_corner {x y z : Bool} {X Y Z : ℝ}
    (hp : L (.corner x y z) (octant x y z X Y Z) ≤ height)
    (ha : 0 ≤ coeff X Y Z) (hb : 0 ≤ coeff Z X Y) (hc : 0 ≤ coeff Y Z X) :
    octant x y z X Y Z ∈ part (.corner x y z) := by
  apply combo hp ha hb hc
  funext i
  fin_cases i <;> simp [first,second,third,pt,octant,Matrix.cons_val_two]
  -- Rotate the first-coordinate identity to recover all three signed coordinates.
  · linear_combination (s x)*coeff_identity X Y Z
  · linear_combination (s y)*coeff_identity Y Z X
  · linear_combination (s z)*coeff_identity Z X Y

/-- A nonpositive first corner coefficient gives three nonnegative coordinates for an axial cone
when the other two input magnitudes are nonnegative. -/
private theorem axial {X Y Z : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (h : coeff X Y Z ≤ 0) (z : Bool) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    φ*(a+b)+c = X ∧ φ*c = Y ∧ a-b = s z * Z := by
  -- Split the last magnitude between two weights and subtract the nonpositive coefficient from
  -- both.
  refine ⟨(Z+s z*Z)/2 - coeff X Y Z, (Z-s z*Z)/2 - coeff X Y Z, (φ-1)*Y,
    ?_, ?_, mul_nonneg (sub_nonneg.mpr one_lt_gold.le) hY, ?_, ?_, ?_⟩
  · cases z <;> simp only [s_true, s_false] <;> linarith
  · cases z <;> simp only [s_true, s_false] <;> linarith
  · unfold coeff
    linear_combination (X - (φ-1)*Y - φ*Z)*gold_sq
  · linear_combination Y*gold_sq
  · ring

/-- Under the support bounds three nonnegative corner coefficients give membership in the
corner pyramid. A nonpositive coefficient allows the corresponding axial pyramid. -/
private theorem through_octant (x y z : Bool) {X Y Z : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (h : ∀ i, L i (octant x y z X Y Z) ≤ height) :
    ∃ i, octant x y z X Y Z ∈ part i := by
  -- Test the corner coefficients in turn. At zero either incident cone can be used.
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
  -- The remaining case supplies all three nonnegative corner weights.
  exact ⟨.corner x y z, through_corner (h _) ha hb hc⟩

/-- Choose a sign recovering a real number from its magnitude, also at zero. -/
private theorem choose_sign (r : ℝ) : ∃ x : Bool, s x * |r| = r := by
  rcases le_total 0 r with h|h
  · exact ⟨true, by simp [abs_of_nonneg h]⟩
  · exact ⟨false, by simp [abs_of_nonpos h]⟩

/-- Every point satisfying all twenty inequalities lies in at least one listed pyramid. -/
theorem through_face {p : Point} (hp : ∀ i, L i p ≤ height) : ∃ i, p ∈ part i := by
  obtain ⟨x,hx⟩ := choose_sign (p 0)
  obtain ⟨y,hy⟩ := choose_sign (p 1)
  obtain ⟨z,hz⟩ := choose_sign (p 2)
  -- Separate magnitudes from signs before applying the octant argument.
  have he : octant x y z |p 0| |p 1| |p 2| = p := by
    funext k
    fin_cases k
    · exact hx
    · exact hy
    · exact hz
  rw [← he] at hp ⊢
  exact through_octant _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hp

/-- The twenty closed half-spaces intersect in exactly the raw convex hull. -/
theorem raw_iff (p : Point) : p ∈ raw ↔ ∀ i, L i p ≤ height := by
  refine ⟨fun h i => support_raw i h, fun h => ?_⟩
  -- A pyramid containing the point is enough for membership in the hull.
  obtain ⟨i,hi⟩ := through_face h
  exact part_subset i hi

/-- The pyramids cover the hull and distinct pyramids have disjoint interiors. -/
theorem dissection : Dissection raw part := by
  refine ⟨Set.Subset.antisymm (Set.iUnion_subset part_subset) ?_, separate⟩
  intro p hp
  exact Set.mem_iUnion.mpr (through_face ((raw_iff p).mp hp))

/-- Sum the twenty equal relative volumes at raw edge length two. -/
theorem raw_volume : relativeVolume raw = 20 * (φ+1) := by
  -- The dissection justifies adding the pyramid measures despite shared faces.
  rw [dissection_sum dissection (fun _ => hull_compact _ _ _ _)
    (fun _ => convex_convexHull _ _)]
  simp [part, hull_relative, face_tv, face_count]
  ring

/-! ## Match the reference edge -/

open scoped Pointwise
open MeasureTheory

/-- Shrink lengths by the reciprocal of the square root of two. -/
def scale : ℝ := Real.sqrt 2 / 2

/-- Scale a vertex to match the reference edge length. -/
def vertex (j : Vertex) : Point := scale • pt j

/-- Take the convex hull of the scaled vertices. -/
def solid : Set Point := convexHull ℝ (Set.range vertex)

/-- This length scale is positive. -/
theorem scale_pos : 0 < scale := by unfold scale; positivity

/-- Squared distances acquire a factor of one half. -/
theorem scale_sq : scale ^ 2 = 1/2 := by
  rw [scale, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

/-- Nonzero scaling preserves distinctness of the vertices. -/
theorem vertex_injective : Function.Injective vertex := by
  intro i j h
  apply pt_injective
  exact (smul_right_injective _ scale_pos.ne') h

/-- Scaling halves the normalized squared distance of any pair. -/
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

/-- Scaling commutes with taking the convex hull. -/
theorem solid_scaled : solid = scale • raw := by
  -- First move the scale through the vertex range, then through the convex hull.
  have he : Set.range vertex = scale • Set.range pt := by
    change Set.range ((fun p : Point => scale • p) ∘ pt) =
      (fun p : Point => scale • p) '' Set.range pt
    rw [Set.range_comp]
  rw [solid, he, convexHull_smul, raw]

/-- Three-dimensional volume acquires the cube of the length factor. -/
theorem volume_scaled : relativeVolume solid = scale^3 * (20 * (φ+1)) := by
  rw [solid_scaled, ← raw_volume]
  have h : Module.finrank ℝ Point = 3 := by rw [Module.finrank_pi, Fintype.card_fin]
  simp only [relativeVolume, measureReal_def]
  -- Haar measure scales by the length factor raised to the ambient dimension.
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

/-- A weighted sum of two sign products reaches its upper bound exactly when both pairs match. -/
private theorem pair_match (a b c d : Bool) :
    φ*s a*s b + (φ+1)*s c*s d = height ↔ a=b ∧ c=d := by
  have hm (x y : Bool) : s x * s y = if x=y then 1 else -1 := by
    cases x <;> cases y <;> norm_num
  rw [mul_assoc, mul_assoc (φ+1), hm, hm, height]
  by_cases h : a = b <;> by_cases k : c = d <;> simp [h,k] <;> linarith [gold_pos,Real.sqrt_nonneg 5]

/-- Apply the sign-pair test to a corner normal. -/
private theorem pair_corner (a b c d : Bool) :
    φ*s a*s b + φ*s c*(φ*s d) = height ↔ a=b ∧ c=d := by
  rw [show φ*s c*(φ*s d) = (φ+1)*s c*s d by linear_combination (s c*s d)*gold_sq]
  exact pair_match _ _ _ _

/-- Apply the sign-pair test to an axial normal. -/
private theorem pair_axis (a b c d : Bool) :
    (φ+1)*s a*s b + s c*(φ*s d) = height ↔ a=b ∧ c=d := by
  rw [add_comm, show s c*(φ*s d) = φ*s c*s d by ring, pair_match, and_comm]

/-- Use the corner test with the summands reversed. -/
private theorem corner_reverse (a b c d : Bool) :
    φ*s c*(φ*s d) + φ*s a*s b = height ↔ a=b ∧ c=d := by
  rw [add_comm, pair_corner]

/-- Use the axial test with the summands reversed. -/
private theorem axis_reverse (a b c d : Bool) :
    s c*(φ*s d) + (φ+1)*s a*s b = height ↔ a=b ∧ c=d := by
  rw [add_comm, pair_axis]

/-- In the single-coordinate case one matching sign suffices for equality and is necessary. -/
private theorem one_axis (a b : Bool) :
    (φ+1)*s a*(φ*s b) = height ↔ a=b := by
  rw [show (φ+1)*s a*(φ*s b) = height * (s a*s b) by
    unfold height
    linear_combination (s a*s b)*gold_sq]
  have hh : 0 < height := by unfold height; linarith [gold_pos,Real.sqrt_nonneg 5]
  cases a <;> cases b <;> simp <;> linarith

/-- A bare product of two signs cannot attain the support value. -/
private theorem off_axis (a b : Bool) : s a*s b ≠ height := by
  cases a <;> cases b <;> simp [height] <;> linarith [gold_pos,Real.sqrt_nonneg 5]

/-- The indicated plane contains exactly the three designated vertices. -/
theorem support_eq_iff (i : Face) (j : Vertex) :
    L i (pt j) = height ↔ j = first i ∨ j = second i ∨ j = third i := by
  -- An unused sign can be either Boolean value.
  have bits (p : Prop) (b : Bool) : p ↔ (p ∧ b = true ∨ p ∧ b = false) := by
    cases b <;> simp
  cases i <;> cases j <;>
    simp [L_apply,normal,pt,first,second,third,Matrix.cons_val_two,
      pair_corner, pair_axis,one_axis,off_axis,corner_reverse,axis_reverse] <;>
    simp [eq_comm, and_comm] <;> exact bits _ _

/-- The filled raw triangle spanned by the three designated points. -/
def triangle (i : Face) : Set Point :=
  convexHull ℝ {pt (first i), pt (second i), pt (third i)}

/-- Restricting the equality plane of a closed half-space to a convex subset preserves
convexity. -/
private theorem convex_with_face (f : Point →ₗ[ℝ] ℝ) (r : ℝ) {t : Set Point}
    (ht : Convex ℝ t) :
    Convex ℝ {p | f p ≤ r ∧ (f p = r → p ∈ t)} := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
  refine ⟨convex_halfSpace_le f.isLinear r hx hy ha hb hab, ?_⟩
  intro he
  -- A zero weight leaves just one endpoint to check.
  rcases ha.eq_or_lt with ha|ha
  · rw [← ha, show b = 1 by linarith, zero_smul, zero_add, one_smul] at he ⊢
    exact hy' he
  rcases hb.eq_or_lt with hb|hb
  · rw [← hb, show a = 1 by linarith, zero_smul, add_zero, one_smul] at he ⊢
    exact hx' he
  -- With both weights positive, equality forces both supporting values to be maximal.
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

/-- The supporting plane cuts out exactly the filled triangle in the raw hull. -/
theorem exposed (i : Face) : raw ∩ {p | L i p = height} = triangle i := by
  apply Set.Subset.antisymm
  -- Restrict the equality plane on the generators and extend by convexity.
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

/-- Forget the order of the three vertex labels of a face. -/
def labels (i : Face) : Finset Vertex := {first i, second i, third i}
/-- Collect the resulting unordered triples. -/
def faceFamily : Finset (Finset Vertex) := Finset.univ.image labels


/-- The raw convex hull is closed by its half-space description. -/
private theorem closed_raw : IsClosed raw := by
  have eq : raw = ⋂ i, {p | L i p ≤ height} := by
    ext p
    simp only [raw_iff,Set.mem_iInter,Set.mem_setOf_eq]
  rw [eq]
  exact isClosed_iInter (fun i =>
    isClosed_le (L i).continuous_of_finiteDimensional continuous_const)

/-- A point lies in the interior exactly when all support inequalities are strict. -/
theorem interior_iff (p : Point) : p ∈ interior raw ↔ ∀ i, L i p < height := by
  constructor
  · intro hp i
    -- A small outward scaling remains inside. Equality at a positive support value would prevent
    -- this.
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
    -- Conversely the finite intersection of the strict half-spaces is open.
    have ho : IsOpen (⋂ i, {p | L i p < height}) :=
      isOpen_iInter_of_finite (fun i =>
        isOpen_lt (L i).continuous_of_finiteDimensional continuous_const)
    apply interior_maximal _ ho (Set.mem_iInter.mpr hp)
    intro x hx
    exact (raw_iff x).mpr (fun i => le_of_lt (Set.mem_iInter.mp hx i))

/-- The topological boundary is the union of the twenty raw triangles. -/
theorem boundary_raw : frontier raw = ⋃ i, triangle i := by
  rw [frontier,closed_raw.closure_eq]
  ext p
  simp only [Set.mem_diff,interior_iff,Set.mem_iUnion,← exposed,Set.mem_inter_iff,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨hp, hn⟩
    -- Failure of strictness at a point in the closed hull forces at least one equality.
    push_neg at hn
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,hp,le_antisymm (support_raw i hp) hi⟩
  · rintro ⟨i,hp,he⟩
    exact ⟨hp,fun h => (h i).ne he⟩

/-- For the scaled solid as well, the entire topological boundary consists
of the twenty listed triangles. -/
theorem boundary_solid : frontier solid = ⋃ i, convexHull ℝ
    {vertex (first i), vertex (second i), vertex (third i)} := by
  -- Nonzero scaling is a homeomorphism and carries the entire frontier along with it.
  have he : scale • frontier raw = frontier (scale • raw) :=
    (Homeomorph.smulOfNeZero scale scale_pos.ne').image_frontier raw
  rw [solid_scaled, ← he, boundary_raw, Set.smul_set_iUnion]
  simp only [triangle, ← convexHull_smul, Set.smul_set_insert,
    Set.smul_set_singleton, vertex]

/-! ## Combinatorial incidence -/

/-- The unordered triple still determines the face label. -/
theorem labels_injective : Function.Injective labels := by
  have h : ∀ i j : Face, labels i = labels j → i = j := by decide
  exact fun _ _ => h _ _

/-- The family contains twenty distinct triples. -/
theorem faceFamily_count : faceFamily.card = 20 := by
  rw [faceFamily, Finset.card_image_of_injective _ labels_injective,
    Finset.card_univ,face_count]

/-- Exactly five triples contain each vertex. -/
theorem five_triangles (j : Vertex) : (faceFamily.filter (fun f => j ∈ f)).card = 5 := by
  rw [faceFamily, Finset.filter_image, Finset.card_image_of_injective _ labels_injective]
  revert j
  decide

/-- Every vertex label occurs in the family. -/
theorem all_vertices : Boundary.vertices faceFamily = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro j
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0 < (faceFamily.filter (fun f => j ∈ f)).card by
    rw [five_triangles]; decide)
  obtain ⟨hf,hj⟩ := Finset.mem_filter.mp hf
  exact Finset.mem_biUnion.mpr ⟨f,hf,hj⟩

/-- List all unordered pairs of one face. -/
private theorem listed :
    ∀ i : Face, pairs (labels i) = {{first i, second i},
      {second i, third i}, {third i, first i}} := by decide

/-- The first and second vertices occur together in exactly two faces. -/
private theorem ab : ∀ i : Face,
    ((Finset.univ : Finset Face).filter fun j => first i ∈ labels j ∧ second i ∈ labels j).card = 2 := by
  decide

/-- The second and third vertices occur together in exactly two faces. -/
private theorem bc : ∀ i : Face,
    ((Finset.univ : Finset Face).filter fun j => second i ∈ labels j ∧ third i ∈ labels j).card = 2 := by
  decide

/-- The third and first vertices occur together in exactly two faces. -/
private theorem ca : ∀ i : Face,
    ((Finset.univ : Finset Face).filter fun j => third i ∈ labels j ∧ first i ∈ labels j).card = 2 := by
  decide

/-- Every pair from a face belongs to exactly two labeled faces. -/
private theorem two_owners (i : Face) (e : Finset Vertex) (he : e ∈ pairs (labels i)) :
    ((Finset.univ : Finset Face).filter fun j => e ⊆ labels j).card = 2 := by
  rw [listed] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using ab i
  · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using bc i
  · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using ca i

/-- The family consists of triangles, with each edge counted by exactly two of them. -/
theorem closed_triangles : Boundary.closedTriangles faceFamily := by
  constructor
  · intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    revert i
    decide
  · intro e he
    -- Choose a face containing the edge, then transfer the count from labels to triples.
    obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    have hc := (mem_pairs.mp he).2
    rw [faceFamily, Finset.filter_image, Finset.card_image_of_injective _ labels_injective]
    simpa only [mem_pairs, hc, and_true] using two_owners i e he

/-- Double counting face-edge incidences gives thirty distinct edges. -/
theorem edge_count : (Boundary.edges faceFamily).card = 30 := by
  have h := Boundary.double_count faceFamily closed_triangles
  rw [faceFamily_count] at h
  omega

end CrossMath.Icosa
