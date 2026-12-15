import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Synergetics.Tetravolume

/-!
# Geometric products, tensor diagrams and twistor incidence

The Grassmann and Clifford sections both specialize to the coordinates
and units of the supplied Synergetics package. The Penrose section gives
finite tensor identities, then the twistor section treats projective incidence.
-/
set_option autoImplicit false
noncomputable section
namespace CrossMath

/-! ### 27. Grassmann exterior algebra and Hestenes geometric product

Use the sign convention v² = Q(v). The polar form is twice the inner
product. Only results using the half-sum and half-difference require a
scalar h with h+h = 1. Reflection and the two-vector rotor formula work
without it. See D. Hestenes, *Reforming the mathematical language of
physics*, Am. J. Phys. 71 (2003), 104–121. -/
namespace Grassmann
open ExteriorAlgebra Module
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Signed area change under a two-by-two change of generators.
The determinant controls the whole bivector, including the degenerate case. -/
theorem wedge_change (x y : M) (a b c d : R) :
    ι R (a • x + b • y) * ι R (c • x + d • y) =
    (a*d - b*c) • (ι R x * ι R y) := by
  have swap : ι R y * ι R x = -(ι R x * ι R y) :=
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap y x)
  simp only [map_add, map_smul, mul_add, add_mul, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, ι_sq_zero, smul_zero, zero_add, add_zero, smul_smul,
    swap, smul_neg, sub_smul]
  rw [mul_comm c b, mul_comm d a, add_comm, sub_eq_add_neg]

/-- Coplanar triples annihilate the trivector, over any commutative ring. -/
theorem coplanar (x y : M) (a b : R) :
    ι R x * ι R y * ι R (a • x + b • y) = 0 := by
  have hy : ι R x * ι R y * ι R y = 0 := by rw [mul_assoc, ι_sq_zero, mul_zero]
  have hx : ι R x * ι R y * ι R x = 0 := by
    rw [show ι R x * ι R y = -(ι R y * ι R x) from
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap x y), neg_mul, mul_assoc, ι_sq_zero,
      mul_zero, neg_zero]
  rw [map_add, map_smul, map_smul, mul_add, Algebra.mul_smul_comm,
    Algebra.mul_smul_comm, hx, hy, smul_zero, smul_zero, add_zero]

/-- The top exterior power transforms by the determinant in any finite rank.
Checking the alternating maps on permutations of a basis suffices. -/
theorem top_wedge
    {n : ℕ} (e : Basis (Fin n) R M) (v : Fin n → M) :
    ιMulti R n v = e.det v • ιMulti R n e := by
  have h : ιMulti R n = e.det.smulRight (ιMulti R n e) := by
    refine e.ext_alternating fun i hi => ?_
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change ιMulti R n (e ∘ σ) = (e.det.smulRight (ιMulti R n e)) (e ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    congr 1
    change ιMulti R n e = e.det e • ιMulti R n e
    rw [Basis.det_self, one_smul]
  exact DFunLike.congr_fun h v

open Synergetics

/-- The exterior product of the three outgoing edges of a tetrahedron. -/
def edgeBlade (a b c d : Point) : ExteriorAlgebra ℝ Point :=
  ιMulti ℝ 3 ![b-a, c-a, d-a]

theorem edgeBlade_orientation (a b c d : Point) :
    edgeBlade a b c d = orient a b c d • ιMulti ℝ 3 (Pi.basisFun ℝ (Fin 3)) := by
  rw [edgeBlade, top_wedge (Pi.basisFun ℝ (Fin 3)), Pi.basisFun_det_apply,
    ← edgeMatrix_det, edgeMatrix, Matrix.det_transpose]

/-- Calibrating the top blade by the regular reference tetrahedron recovers
a signed coefficient with absolute value equal to tetravolume. -/
theorem edgeBlade_reference (a b c d : Point) :
    edgeBlade a b c d = (orient a b c d / 2) • edgeBlade v w z apex := by
  rw [edgeBlade_orientation, edgeBlade_orientation v, reference_det, smul_smul,
    div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Read the determinant on grade three and give all other grades weight zero.
The factor 1/2 normalizes the reference blade to one. -/
def calibratedForm : ∀ n : ℕ, Point [⋀^Fin n]→ₗ[ℝ] ℝ
  | 3 => (1/2 : ℝ) • (Pi.basisFun ℝ (Fin 3)).det
  | _ => 0

def signedTV : ExteriorAlgebra ℝ Point →ₗ[ℝ] ℝ := liftAlternating calibratedForm

theorem signedTV_edgeBlade (a b c d : Point) :
    signedTV (edgeBlade a b c d) = orient a b c d / 2 := by
  rw [signedTV, edgeBlade, liftAlternating_apply_ιMulti]
  change (1/2 : ℝ) * (Pi.basisFun ℝ (Fin 3)).det ![b-a, c-a, d-a] = _
  rw [Pi.basisFun_det_apply, ← edgeMatrix_det, edgeMatrix, Matrix.det_transpose]
  ring

/-- The reference trivector is a genuine unit for signed coefficients. -/
theorem edgeBlade_reference_iff (a b c d : Point) (r : ℝ) :
    edgeBlade a b c d = r • edgeBlade v w z apex ↔ r = orient a b c d / 2 := by
  constructor
  · intro h
    have t := congrArg signedTV h
    rw [map_smul, signedTV_edgeBlade, signedTV_edgeBlade, reference_det, smul_eq_mul,
      div_self (by norm_num : (2 : ℝ) ≠ 0), mul_one] at t
    exact t.symm
  · rintro rfl
    exact edgeBlade_reference a b c d

theorem edgeBlade_tv (a b c d : Point) : |signedTV (edgeBlade a b c d)| = tv a b c d := by
  rw [signedTV_edgeBlade, tv, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

open MeasureTheory in
/-- Calibrated Grassmann volume agrees with the ratio of Lebesgue volumes. -/
theorem edgeBlade_measure (a b c d : Point) :
    |signedTV (edgeBlade a b c d)| =
      volume.real (hull a b c d) / volume.real (hull v w z apex) :=
  (edgeBlade_tv a b c d).trans (tv_eq_volume_ratio a b c d)

end Grassmann

namespace Geometric
open CliffordAlgebra
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M)

def dot (h : R) (x y : M) : R := h * QuadraticMap.polar Q x y

def blade (h : R) (x y : M) : CliffordAlgebra Q :=
  h • (ι Q x * ι Q y - ι Q y * ι Q x)

theorem blade_swap (h : R) (x y : M) : blade Q h y x = -blade Q h x y := by
  unfold blade
  rw [← smul_neg, neg_sub]

theorem geometric_product {h : R} (hh : h + h = 1) (x y : M) :
    ι Q x * ι Q y = algebraMap R _ (dot Q h x y) + blade Q h x y := by
  rw [dot, blade, map_mul, ← Algebra.smul_def, ← ι_mul_ι_add_swap, ← smul_add]
  rw [show ι Q x * ι Q y + ι Q y * ι Q x + (ι Q x * ι Q y - ι Q y * ι Q x) =
    ι Q x * ι Q y + ι Q x * ι Q y by abel, smul_add, ← add_smul, hh, one_smul]

/-- The bivector part in the zero quadratic form is Grassmann's product. -/
theorem blade_zero_form {h : R} (hh : h + h = 1) (x y : M) :
    blade (0 : QuadraticForm R M) h x y = ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y := by
  simpa [dot, QuadraticMap.polar] using
    (geometric_product (0 : QuadraticForm R M) hh x y).symm

theorem product_reverse (x y : M) :
    ι Q x * ι Q y * (ι Q y * ι Q x) = algebraMap R _ (Q x * Q y) := by
  rw [← mul_assoc, mul_assoc (ι Q x) (ι Q y) (ι Q y), ι_sq_scalar, ← Algebra.commutes, mul_assoc,
    ι_sq_scalar, ← map_mul, mul_comm (Q y)]

/-- A simple bivector squares to minus its two-by-two Gram determinant. -/
theorem blade_square {h : R} (hh : h + h = 1) (x y : M) :
    blade Q h x y ^ 2 = algebraMap R _ ((dot Q h x y)^2 - Q x * Q y) := by
  have hc : Commute (algebraMap R _ (dot Q h x y)) (blade Q h x y) :=
    Algebra.commutes _ _
  have e := product_reverse Q x y
  rw [geometric_product Q hh x y, geometric_product Q hh y x, blade_swap Q h x y,
    show dot Q h y x = dot Q h x y from by rw [dot, dot, QuadraticMap.polar_comm Q y x],
    ← sub_eq_add_neg, ← hc.sq_sub_sq] at e
  rw [map_sub, map_pow, eq_sub_iff_add_eq']
  exact (sub_eq_iff_eq_add.mp e).symm

theorem orthonormal_square {h : R} (hh : h + h = 1) {x y : M}
    (hx : Q x = 1) (hy : Q y = 1) (ho : Q.IsOrtho x y) :
    blade Q h x y ^ 2 = -1 := by
  rw [blade_square Q hh, dot, ho.polar_eq_zero, hx, hy]
  simp

/-- The reflection in the hyperplane normal to a vector of square one. -/
def reflect (n x : M) : M := x - QuadraticMap.polar Q n x • n

theorem reflect_preserves {n : M} (hn : Q n = 1) (x : M) :
    Q (reflect Q n x) = Q x := by
  rw [reflect, sub_eq_add_neg, QuadraticMap.map_add Q, Q.map_neg, Q.map_smul,
    QuadraticMap.polar_neg_right, QuadraticMap.polar_smul_right,
    QuadraticMap.polar_comm Q x n, hn, smul_eq_mul, smul_eq_mul]
  ring

theorem reflect_involution {n : M} (hn : Q n = 1) (x : M) :
    reflect Q n (reflect Q n x) = x := by
  rw [reflect, reflect, QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right,
    QuadraticMap.polar_self, hn, two_smul, smul_eq_mul, mul_add, mul_one,
    sub_add_cancel_left, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem reflect_sandwich {n : M} (hn : Q n = 1) (x : M) :
    ι Q (reflect Q n x) = -(ι Q n * ι Q x * ι Q n) := by
  rw [ι_mul_ι_mul_ι, hn, one_smul, ← map_neg, neg_sub]
  rfl

/-- The reverse product is the inverse even when the normals are not perpendicular. -/
theorem rotor_inverse {a b : M} (ha : Q a = 1) (hb : Q b = 1) :
    ι Q b * ι Q a * (ι Q a * ι Q b) = 1 := by
  rw [product_reverse, ha, hb, one_mul, map_one]

/-- Composition of two reflections acts by conjugation with the rotor ba. -/
theorem rotor_action {a b : M} (ha : Q a = 1) (hb : Q b = 1) (x : M) :
    ι Q (reflect Q b (reflect Q a x)) =
    (ι Q b * ι Q a) * ι Q x * (ι Q a * ι Q b) := by
  rw [reflect_sandwich Q hb, reflect_sandwich Q ha, mul_neg, neg_mul, neg_neg]
  simp only [mul_assoc]

open Synergetics

/-- The quadratic form with Fuller's nearest-neighbor length normalization. -/
def metric : QuadraticForm ℝ Point :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : Fin 3 => (1/2 : ℝ))

theorem metric_apply (x : Point) :
    metric x = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / 2 := by
  rw [metric, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]
  simp only [smul_eq_mul]
  ring

theorem metric_edge (a b : Point) : metric (b-a) = edgeSq a b := by
  rw [metric_apply]
  rfl

theorem dot_edges (a b c : Point) :
    dot metric (1/2) (b-a) (c-a) = (edgeSq a b + edgeSq a c - edgeSq b c) / 2 := by
  simp only [dot, QuadraticMap.polar, metric_apply, Pi.add_apply, Pi.sub_apply, edgeSq]
  ring

/-- A sum of squares verifies the sign of the Heron radicand even for
collinear or coincident points. -/
theorem heron_nonneg (a b c : Point) :
    0 ≤ 4 * edgeSq a b * edgeSq a c - (edgeSq a b + edgeSq a c - edgeSq b c)^2 := by
  have h (x y : Point) :
      4 * metric x * metric y - (metric x + metric y - metric (y-x))^2 =
      (x 0 * y 1 - x 1 * y 0)^2 + (x 0 * y 2 - x 2 * y 0)^2 +
      (x 1 * y 2 - x 2 * y 1)^2 := by
    simp only [metric_apply, Pi.sub_apply]
    ring
  rw [← metric_edge a b, ← metric_edge a c, ← metric_edge b c,
    show c - b = (c - a) - (b - a) by abel, h]
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

/-- The parallelogram bivector squares to minus four times the squared
area of the triangle computed from its three edge lengths. -/
theorem triangle_blade_square (a b c : Point) :
    blade metric (1/2) (b-a) (c-a) ^ 2 =
    algebraMap ℝ _ (-4 * (Real.sqrt
      (4 * edgeSq a b * edgeSq a c - (edgeSq a b + edgeSq a c - edgeSq b c)^2) / 4)^2) := by
  rw [blade_square metric (by norm_num), dot_edges, metric_edge, metric_edge,
    div_pow (Real.sqrt _) 4 2, Real.sq_sqrt (heron_nonneg a b c)]
  apply congrArg (algebraMap ℝ _)
  ring

end Geometric

/-! ### 33a. Finite-index semantics for Penrose diagrams

A bundled input or output is a product type. Joining ports of a shared type sums
over that index. We work in fixed bases, with the Kronecker pairing between a
basis and its dual. Parallel boxes multiply. -/
namespace Penrose
variable {R A B C D E F : Type*} [CommSemiring R]

/-- Put two boxes in series along the entire middle bundle. -/
def join [Fintype B] (f : A → B → R) (g : B → C → R) : A → C → R :=
  fun a c => ∑ b, f a b * g b c

/-- Disjoint juxtaposition, with the two bundles ordered left to right. -/
def tensor (f : A → B → R) (g : C → D → R) : A × C → B × D → R :=
  fun a b => f a.1 b.1 * g a.2 b.2

def wire [DecidableEq A] (a b : A) : R := if a = b then 1 else 0

/-- Connect a box's output back to its input. -/
def close [Fintype A] (f : A → A → R) : R := ∑ a, f a a

theorem join_assoc [Fintype B] [Fintype C] (f : A → B → R) (g : B → C → R)
    (h : C → D → R) : join (join f g) h = join f (join g h) := by
  funext a d
  simp only [join, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem wire_left [Fintype A] [DecidableEq A] (f : A → B → R) :
    join wire f = f := by
  funext a b
  simp [join, wire]

theorem wire_right [Fintype B] [DecidableEq B] (f : A → B → R) :
    join f wire = f := by
  funext a b
  simp [join, wire]

theorem relabel [Fintype B] [Fintype D] (e : D ≃ B)
    (f : A → B → R) (g : B → C → R) :
    join (fun a d => f a (e d)) (fun d c => g (e d) c) = join f g := by
  funext a c
  exact e.sum_comp (fun b => f a b * g b c)

theorem interchange [Fintype B] [Fintype E]
    (f : A → B → R) (g : B → C → R) (h : D → E → R) (k : E → F → R) :
    join (tensor f h) (tensor g k) = tensor (join f g) (join h k) := by
  funext a c
  simp only [join, tensor, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

theorem loop (R A : Type*) [CommSemiring R] [Fintype A] [DecidableEq A] :
    close (wire : A → A → R) = Fintype.card A := by
  simp [close, wire]

theorem slide [Fintype A] [Fintype B] (f : A → B → R) (g : B → A → R) :
    close (join f g) = close (join g f) := by
  unfold close join
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A cup and cap cancel. The two bent wires and the straight wire use
the same Kronecker entries in dual bases. -/
theorem snake (R A : Type*) [CommSemiring R] [Fintype A] [DecidableEq A] (i j : A) :
    (∑ a : A, ∑ b : A, ∑ c : A,
      (wire i a * wire b c) * (wire a b * wire c j) : R) = wire i j := by
  simp [wire]

end Penrose

/-! ### 33b. Lines of twistors over flat spacetime

Use the convention μ = Xλ, absorbing the common nonzero scalar in μ. Here
the twistor is a point of projective 3-space, not a chosen vector. The graph
condition automatically excludes the line λ = 0. For complexified spacetime
the matrix X is arbitrary over ℂ. The real Lorentzian slice follows below.
See Atiyah, Dunajski and Mason, *Twistor theory at fifty*, §2.1. -/
namespace Twistor
open Matrix Projectivization
open scoped LinearAlgebra.Projectivization

abbrev Spin (K : Type*) := Fin 2 → K
abbrev Event (K : Type*) := Matrix (Fin 2) (Fin 2) K
abbrev Point (K : Type*) [Field K] := ℙ K (Spin K × Spin K)

variable {K : Type*} [Field K]

def graph (X : Event K) : Spin K →ₗ[K] Spin K × Spin K := X.mulVecLin.prod LinearMap.id

theorem graph_injective (X : Event K) : Function.Injective (graph X) :=
  fun _ _ h => congrArg Prod.snd h

def line (X : Event K) : ℙ K (Spin K) → Point K :=
  Projectivization.map (graph X) (graph_injective X)

theorem line_injective (X : Event K) : Function.Injective (line X) :=
  Projectivization.map_injective _ _

def Incident (X : Event K) (z : Point K) : Prop := z ∈ Set.range (line X)

/-- Equality of the two projective graph points forces the same projective
spinor parameter, and the difference matrix annihilates its representative. -/
theorem line_eq {X Y : Event K} {p q : Spin K} (hp : p ≠ 0) (hq : q ≠ 0) :
    line X (mk K p hp) = line Y (mk K q hq) ↔
    mk K p hp = mk K q hq ∧ (X - Y) *ᵥ p = 0 := by
  rw [Matrix.sub_mulVec, sub_eq_zero]
  constructor
  · intro h
    rw [line, line, Projectivization.map_mk, Projectivization.map_mk,
      mk_eq_mk_iff'] at h
    obtain ⟨a, ha⟩ := h
    rw [← map_smul] at ha
    have he : a • q = p := congrArg Prod.snd ha
    rw [he] at ha
    exact ⟨(mk_eq_mk_iff' K _ _ hp hq).mpr ⟨a, he⟩, (congrArg Prod.fst ha).symm⟩
  · rintro ⟨e, h⟩
    rw [← e, line, line, Projectivization.map_mk, Projectivization.map_mk,
      mk_eq_mk_iff']
    exact ⟨1, by rw [one_smul]; exact Prod.ext h.symm rfl⟩

theorem common_iff_kernel (X Y : Event K) (z : Point K) :
    Incident X z ∧ Incident Y z ↔
    ∃ (p : Spin K) (hp : p ≠ 0), (X - Y) *ᵥ p = 0 ∧ line X (mk K p hp) = z := by
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨t, h⟩⟩
    induction s using Projectivization.ind with | h p hp =>
    induction t using Projectivization.ind with | h q hq =>
    exact ⟨p, hp, ((line_eq hp hq).mp h.symm).2, rfl⟩
  · rintro ⟨p, hp, k, rfl⟩
    exact ⟨⟨_, rfl⟩, ⟨_, ((line_eq hp hp).mpr ⟨rfl, k⟩).symm⟩⟩

/-- Flat twistor incidence detects the null cone, including coincident events. -/
theorem common_iff_null (X Y : Event K) :
    (∃ z, Incident X z ∧ Incident Y z) ↔ (X - Y).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨p, hp, k, _⟩ := (common_iff_kernel X Y z).mp hz
    exact ⟨p, hp, k⟩
  · rintro ⟨p, hp, k⟩
    exact ⟨_, (common_iff_kernel X Y _).mpr ⟨p, hp, k, rfl⟩⟩

/-- A nonzero two-by-two matrix killing a nonzero vector kills just its span. -/
theorem common_direction {A : Event K} (ha : A ≠ 0)
    {p q : Spin K} (hp : p ≠ 0) (kp : A *ᵥ p = 0) (kq : A *ᵥ q = 0) :
    ∃ a : K, a • p = q := by
  let U := LinearMap.ker A.mulVecLin
  let u : U := ⟨p, kp⟩
  have hu : u ≠ 0 := fun h => hp (congrArg Subtype.val h)
  have hpos : 0 < Module.finrank K U :=
    Module.finrank_pos_iff.mpr ⟨u, 0, hu⟩
  have hlt : Module.finrank K U < Module.finrank K (Spin K) := by
    apply lt_of_le_of_ne U.finrank_le
    intro h
    have hz : A.mulVecLin = 0 :=
      LinearMap.ker_eq_top.mp (Submodule.eq_top_of_finrank_eq h)
    apply ha
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVecLin_apply, hz, LinearMap.zero_apply, Matrix.zero_mulVec]
  have hdim : Module.finrank K U = 1 := by
    rw [Module.finrank_fin_fun] at hlt
    omega
  obtain ⟨a, h⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp hdim ⟨q, kq⟩
  exact ⟨a, congrArg Subtype.val h⟩

/-- For distinct events null separation is equivalent to a *unique*
projective intersection. -/
theorem unique_common_iff_null {X Y : Event K} (hne : X ≠ Y) :
    (∃! z, Incident X z ∧ Incident Y z) ↔ (X - Y).det = 0 := by
  refine ⟨fun h => (common_iff_null X Y).mp h.exists, fun h => ?_⟩
  obtain ⟨z, hz⟩ := (common_iff_null X Y).mpr h
  refine ⟨z, hz, ?_⟩
  intro w hw
  obtain ⟨p, hp, kp, rfl⟩ := (common_iff_kernel X Y z).mp hz
  obtain ⟨q, hq, kq, rfl⟩ := (common_iff_kernel X Y w).mp hw
  exact congrArg (line X) ((mk_eq_mk_iff' K q p hq hp).mpr
    (common_direction (sub_ne_zero.mpr hne) hp kp kq))

/-- Time comes first and c = 1. -/
def minkowski (p : Fin 4 → ℝ) : Event ℂ :=
  !![(p 0 : ℂ) + p 3, (p 1 : ℂ) + p 2 * Complex.I;
     (p 1 : ℂ) - p 2 * Complex.I, (p 0 : ℂ) - p 3]

def intervalSq (p q : Fin 4 → ℝ) : ℝ :=
  (p 0 - q 0)^2 - (p 1 - q 1)^2 - (p 2 - q 2)^2 - (p 3 - q 3)^2

theorem det_minkowski (p q : Fin 4 → ℝ) :
    (minkowski p - minkowski q).det = (intervalSq p q : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, minkowski, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.of_apply, intervalSq, Complex.ofReal_sub, Complex.ofReal_pow]
  linear_combination ((p 2 : ℂ) - q 2)^2 * Complex.I_sq

theorem light_cone (p q : Fin 4 → ℝ) :
    (∃ z, Incident (minkowski p) z ∧ Incident (minkowski q) z) ↔ intervalSq p q = 0 := by
  rw [common_iff_null, det_minkowski, Complex.ofReal_eq_zero]

end Twistor
end CrossMath
