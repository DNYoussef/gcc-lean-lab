import Synergetics.Consequences
import Mathlib.Tactic.FunProp

/-!
# Signed coordinate chambers

A compact convex chamber in x ≥ y ≥ z ≥ 0 has 48 copies, with only
null overlaps. The argument permits lower-dimensional and empty chambers.

Eight sign choices and six permutations give the 48 transformations in `G`. The cone is the
closed type B chamber in [GodlandKabluchko2022], Section 3.2. The open chambers are separated by
zero coordinates and ties of absolute values [KabluchkoEtAl2017], p. 3.

Sorting magnitudes proves `cover` even on a tie. At an interior point of a chamber image,
`canonical_interior` recovers its unique sign and permutation data. The 48 images are indexed
with multiplicity. Empty or lower-dimensional pieces may coincide.

For `invariant`, apply the linear image formula [VanDoornGouezel2021] to the cube from minus one
to one in each coordinate. The cube stays fixed, so the absolute determinant is one. The proof
of Corollary 1 in [KabluchkoEtAl2023] uses the same volume factor for Lorentz balls. Here
`chamber_volume` assumes signed permutation invariance of the set and compactness and convexity
of its intersection with the cone.

References
[KabluchkoEtAl2017] Z. Kabluchko, V. Vysotsky and D. Zaporozhets, Convex hulls of random walks,
hyperplane arrangements, and Weyl chambers, Preprint version 4, 2017, arXiv:1510.04073.
[GodlandKabluchko2022] T. Godland and Z. Kabluchko, Conic intrinsic volumes of Weyl chambers,
Preprint version 3, 2022, arXiv:2005.06205.
[VanDoornGouezel2021] F. van Doorn and S. Gouezel, MeasureTheory.Measure.Lebesgue.EqHaar,
Mathlib, file copyright year, 2021.
[KabluchkoEtAl2023] Z. Kabluchko, J. Prochno and M. Sonnleitner, A probabilistic approach to
Lorentz balls, Preprint version 1, 2023, arXiv:2303.04728.
-/
noncomputable section
namespace CrossMath.Symmetry
open Synergetics Set MeasureTheory Filter Topology

/-- A choice of three signs and a permutation of three coordinates. -/
abbrev G := (Fin 3 → Bool) × Equiv.Perm (Fin 3)
/-- Convert the sign bit to positive or negative one. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- Permute coordinates by pulling back along the inverse permutation and sign each output. -/
def turn (g : G) : Point →ₗ[ℝ] Point where
  toFun x i := sgn (g.1 i) * x (g.2.symm i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' a x := by ext i; simp [mul_left_comm]

/-- Evaluate a signed permutation at one coordinate. -/
theorem turn_val (g : G) (x : Point) (i : Fin 3) :
    turn g x i = sgn (g.1 i) * x (g.2.symm i) := rfl

/-- Absolute value removes the chosen sign. -/
theorem abs_turn (g : G) (x : Point) (i : Fin 3) :
    |turn g x i| = |x (g.2.symm i)| := by
  rw [turn_val]
  cases h : g.1 i <;> simp [sgn]

/-- Read off the input at each permuted index and cancel the nonzero sign. -/
theorem turn_inj (g : G) : Function.Injective (turn g) := by
  intro x y h
  ext i
  have hi := congrFun h (g.2 i)
  rw [turn_val, turn_val, Equiv.symm_apply_apply] at hi
  exact mul_left_cancel₀ (by unfold sgn; split <;> norm_num) hi

/-- Undo the permutation and sign changes to find a preimage. -/
theorem turn_surj (g : G) : Function.Surjective (turn g) := by
  intro x
  refine ⟨fun i => sgn (g.1 (g.2 i)) * x (g.2 i), ?_⟩
  ext i
  rw [turn_val, Equiv.apply_symm_apply]
  cases h : g.1 i <;> simp [sgn]

/-- Calibration on a box of positive, finite volume. -/
theorem invariant (g : G) (S : Set Point) :
    relativeVolume (turn g '' S) = relativeVolume S := by
  let K : Set Point := Icc (fun _ => -1) (fun _ => 1)
  have iffK (x : Point) : x ∈ K ↔ ∀ i, |x i| ≤ 1 :=
    ⟨fun h i => abs_le.mpr ⟨h.1 i, h.2 i⟩,
     fun h => ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩⟩
  -- An absolute bound of one on every coordinate survives every signed permutation.
  have eK : turn g '' K = K := by
    ext y
    obtain ⟨x,rfl⟩ := turn_surj g y
    rw [(turn_inj g).mem_set_image, iffK, iffK]
    simp only [abs_turn]
    exact g.2.symm.surjective.forall
  have vk : volume.real K = 8 := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal (by intro i; norm_num : (fun _ : Fin 3 => (-1:ℝ)) ≤ (fun _ => 1))]
    norm_num
  -- Apply the change of variables formula to a set of known positive finite measure.
  have identity : volume.real K = |LinearMap.det (turn g)| * volume.real K := by
    conv_lhs => rw [← eK]
    rw [measureReal_def, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _)]
    rfl
  rw [vk] at identity
  have hdet : |LinearMap.det (turn g)| = 1 := by linarith
  rw [relativeVolume, measureReal_def, Measure.addHaar_image_linearMap, hdet,
    ENNReal.ofReal_one, one_mul]
  rfl

/-- The chamber of nonnegative coordinates in decreasing order, with ties allowed. -/
def cone : Set Point := {x | Antitone x ∧ ∀ i, 0 ≤ x i}
/-- Membership is unchanged by every signed permutation. -/
def symmetric (K : Set Point) : Prop := ∀ g x, turn g x ∈ K ↔ x ∈ K

/-- Choose signs from the original coordinates and sort their magnitudes from largest to
smallest. -/
def canonical (x : Point) : G :=
  (fun i => decide (0 ≤ x i), Tuple.sort (fun i => -|x i|))

/-- The signed images of the ordered part cover exactly the invariant set. -/
theorem cover {K : Set Point} (hs : symmetric K) :
    (⋃ g : G, turn g '' (K ∩ cone)) = K := by
  apply Subset.antisymm
  · refine iUnion_subset fun g => ?_
    rintro _ ⟨x,hx,rfl⟩
    exact (hs g x).mpr hx.1
  · intro x hx
    -- Recover the ordered point by reading the original absolute values in sorted order.
    let g := canonical x
    let y : Point := fun i => |x (g.2 i)|
    have he : turn g y = x := by
      ext i
      rw [turn_val]
      simp only [y, Equiv.apply_symm_apply]
      change sgn (decide (0 ≤ x i)) * |x i| = x i
      by_cases h : 0 ≤ x i
      · simp [h, sgn, abs_of_nonneg h]
      · simp [h, sgn, abs_of_neg (lt_of_not_ge h)]
    refine mem_iUnion.mpr ⟨g,y,⟨(hs g y).mp (he.symm ▸ hx), ?_⟩,he⟩
    exact ⟨fun i j h => neg_le_neg_iff.mp (Tuple.monotone_sort (fun k => -|x k|) h),
      fun _ => abs_nonneg _⟩

/-- From an interior point a positive step opposite to a given vector stays in the set. -/
theorem retreat {D : Set Point} {x : Point} (h : x ∈ interior D) (d : Point) :
    ∃ t : ℝ, 0 < t ∧ x - t • d ∈ D := by
  have hc : Continuous (fun t : ℝ => x - t • d) := by fun_prop
  have ht : Tendsto (fun t : ℝ => x - t • d) (𝓝[>] 0) (𝓝 x) := by
    simpa using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  exact (eventually_mem_nhdsWithin.and
    (ht.eventually (mem_interior_iff_mem_nhds.mp h))).exists

/-- In three dimensions two adjacent comparisons and nonnegativity of the last entry suffice. -/
theorem cone_iff {x : Point} :
    x ∈ cone ↔ x 1 ≤ x 0 ∧ x 2 ≤ x 1 ∧ 0 ≤ x 2 := by
  constructor
  · intro h
    exact ⟨h.1 (by decide), h.1 (by decide), h.2 _⟩
  · rintro ⟨h₁,h₂,h₃⟩
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact h₁ | exact h₂ | exact h₂.trans h₁ | (exfalso; revert hij; decide)
    · intro i
      fin_cases i
      · exact h₃.trans (h₂.trans h₁)
      · exact h₃.trans h₂
      · exact h₃

/-- At a point in the ambient interior of the image of any subset of the cone, the point
determines the transformation uniquely. -/
theorem canonical_interior {D : Set Point} (hD : D ⊆ cone) (g : G) {p : Point}
    (hp : p ∈ interior (turn g '' D)) : canonical p = g := by
  obtain ⟨x, hx, rfl⟩ := interior_subset hp
  -- Subtract a small multiple of the strictly decreasing vector in the original chamber
  -- coordinates.
  let d : Point := ![3,2,1]
  obtain ⟨t, ht, ht'⟩ := retreat hp (turn g d)
  rw [← map_smul, ← map_sub, (turn_inj g).mem_set_image] at ht'
  obtain ⟨a,b,c⟩ := cone_iff.mp (hD ht')
  simp [d, Matrix.cons_val_two] at a b c
  -- The perturbed point satisfies the weak inequalities. Adding the step back makes them
  -- strict.
  have h₁ : x 1 < x 0 := by linarith
  have h₂ : x 2 < x 1 := by linarith
  have h₃ : 0 < x 2 := by linarith
  have pos (i : Fin 3) : 0 < x i := by
    fin_cases i
    · exact h₃.trans (h₂.trans h₁)
    · exact h₃.trans h₂
    · exact h₃
  have ha : StrictAnti x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact h₁ | exact h₂ | exact h₂.trans h₁ | (exfalso; revert hij; decide)
  apply Prod.ext
  · ext i
    change decide (0 ≤ turn g x i) = g.1 i
    rw [turn_val]
    cases e : g.1 i
    · simp [sgn, pos]
    · simp [sgn, (pos _).le]
  · symm
    -- Strict ordering of the magnitudes determines the sorting permutation.
    apply Tuple.eq_sort_iff.mpr
    have hm : StrictMono ((fun i => -|turn g x i|) ∘ g.2) := by
      intro i j hij
      simp only [Function.comp_apply, abs_turn, Equiv.symm_apply_apply, abs_of_pos (pos _)]
      exact neg_lt_neg (ha hij)
    exact ⟨hm.monotone, fun i j hij he => ((hm hij).ne he).elim⟩

/-- For an invariant set with compact convex ordered part, the full relative volume is
forty-eight times that of the ordered part. -/
theorem chamber_volume {K D : Set Point} (hs : symmetric K) (he : K ∩ cone = D)
    (hc : IsCompact D) (hv : Convex ℝ D) :
    relativeVolume K = 48 * relativeVolume D := by
  have hD : D ⊆ cone := he ▸ inter_subset_right
  -- Interior uniqueness supplies the separation required by the dissection certificate.
  have H : Dissection K (fun g => turn g '' D) := by
    refine ⟨by rw [← he, cover hs], ?_⟩
    intro g g' h
    rw [Set.disjoint_iff]
    intro p hp
    exact (h ((canonical_interior hD g hp.1).symm.trans (canonical_interior hD g' hp.2))).elim
  -- Add the image volumes and count the transformation labels.
  rw [dissection_sum H (fun g => hc.image (turn g).continuous_of_finiteDimensional)
    (fun g => hv.linear_image (turn g))]
  simp [invariant, G, Fintype.card_fun, Fintype.card_perm]
  norm_num [Nat.factorial]

end CrossMath.Symmetry
