import GrossmanKatz.Base
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Tests of specific implications

The scope is deliberately local. The theorems below compare two algebraic
models, construct a metric example, bound a standard Hausdorff dimension,
and exhibit a projective automorphism. They make no assertion settling
the abc conjecture or adjudicating a physical theory.
-/

noncomputable section
namespace CrossMath.Watch

namespace LeadingTerms

open Finset

/-!
Scholze and Stix, *Why abc is still a conjecture*, pp. 3–4, (1.4)–(1.6).
https://www.math.uni-bonn.de/people/scholze/WhyABCisStillaConjecture.pdf

Here D represents deg(q_E), P represents d(P), and ℓ = 2n+1.
The approximation error and the arithmetic-geometric comparison giving
rise to the disputed factor are outside these exact leading-term models.
-/

def weighted (ℓ D P : ℝ) : ℝ := (ℓ+1)/4 * (P-D/6)

def unweighted (ℓ D P : ℝ) : ℝ := (ℓ+1)/4 * P - D/(2*ℓ)

/-- Sum with the j² factor retained, including the index shift to j = 1,…,n. -/
theorem weighted_sum (n : ℕ) (D P ℓ : ℝ) :
    ∑ k ∈ range n, (((k:ℝ)+1)*P - ((k:ℝ)+1)^2 * (D/(2*ℓ))) =
      (n:ℝ)*(n+1)/2 * P - (n:ℝ)*(n+1)*(2*n+1)/6 * (D/(2*ℓ)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

theorem unweighted_sum (n : ℕ) (D P ℓ : ℝ) :
    ∑ k ∈ range n, (((k:ℝ)+1)*P - D/(2*ℓ)) =
      (n:ℝ)*(n+1)/2 * P - (n:ℝ) * (D/(2*ℓ)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

theorem weighted_average {n : ℕ} (hn : 0 < n) (D P : ℝ) :
    (∑ k ∈ range n, (((k:ℝ)+1)*P - ((k:ℝ)+1)^2 * (D/(2*(2*n+1))))) / n =
      weighted (2*n+1) D P := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : 0 < 2*(n:ℝ)+1 := by positivity
  rw [weighted_sum, weighted]
  field_simp
  ring

theorem unweighted_average {n : ℕ} (hn : 0 < n) (D P : ℝ) :
    (∑ k ∈ range n, (((k:ℝ)+1)*P - D/(2*(2*n+1)))) / n =
      unweighted (2*n+1) D P := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : 0 < 2*(n:ℝ)+1 := by positivity
  rw [unweighted_sum, unweighted]
  field_simp
  ring

/-- Rearrange without dividing by the possibly vanishing final coefficient. -/
theorem weighted_iff {ℓ : ℝ} (hℓ : 0 < ℓ) (D P : ℝ) :
    -D/(2*ℓ) ≤ weighted ℓ D P ↔ (1-12/(ℓ*(ℓ+1)))*D/6 ≤ P := by
  have hp : 0 < (ℓ+1)/4 := by positivity
  have eq : weighted ℓ D P - -D/(2*ℓ) =
      (ℓ+1)/4 * (P - (1-12/(ℓ*(ℓ+1)))*D/6) := by
    unfold weighted
    have hl : 0 < ℓ+1 := by positivity
    field_simp
    ring
  rw [← sub_nonneg, eq, mul_nonneg_iff_of_pos_left hp, sub_nonneg]

/-- For ℓ > 3 the coefficient is strictly positive, and the first
model gives a finite upper bound on D/6. -/
theorem weighted_bound {ℓ : ℝ} (hℓ : 3 < ℓ) (D P : ℝ) :
    -D/(2*ℓ) ≤ weighted ℓ D P ↔ D/6 ≤ P / (1-12/(ℓ*(ℓ+1))) := by
  have hpos : 0 < ℓ := by linarith
  have hc : 0 < 1-12/(ℓ*(ℓ+1)) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith
  rw [weighted_iff hpos, le_div_iff₀ hc, mul_comm (D/6), mul_div_assoc]

theorem unweighted_iff {ℓ : ℝ} (hℓ : 0 < ℓ) (D P : ℝ) :
    -D/(2*ℓ) ≤ unweighted ℓ D P ↔ 0 ≤ P := by
  have hp : 0 < (ℓ+1)/4 := by positivity
  rw [unweighted, neg_div, le_sub_iff_add_le, neg_add_cancel, mul_nonneg_iff_of_pos_left hp]

/-- The second comparison holds for every D when P is nonnegative. -/
theorem unweighted_unbounded {ℓ P : ℝ} (hℓ : 0 < ℓ) (hP : 0 ≤ P) (M : ℝ) :
    ∃ D : ℝ, M < D ∧ -D/(2*ℓ) ≤ unweighted ℓ D P :=
  ⟨M+1, by linarith, (unweighted_iff hℓ _ P).mpr hP⟩

/-- A positive numerical separation of the two leading-term implications. -/
theorem distinct :
    -(60:ℝ)/(2*5) ≤ unweighted 5 60 1 ∧ ¬ (-(60:ℝ)/(2*5) ≤ weighted 5 60 1) := by
  norm_num [weighted, unweighted]

end LeadingTerms

namespace Snowflake

open Filter Set
open scoped Topology NNReal ENNReal

/-- The real line with its metric raised to the power 1/3. -/
structure Line where
  coord : ℝ

instance : MetricSpace Line where
  dist x y := dist x.coord y.coord ^ ((3:ℝ)⁻¹)
  dist_self x := by rw [dist_self, Real.zero_rpow (by norm_num)]
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    refine (Real.rpow_le_rpow dist_nonneg (dist_triangle x.coord y.coord z.coord)
      (by norm_num : (0:ℝ) ≤ (3:ℝ)⁻¹)).trans ?_
    exact Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg (by norm_num) (by norm_num)
  eq_of_dist_eq_zero := by
    rintro ⟨x⟩ ⟨y⟩ h
    change dist x y ^ ((3:ℝ)⁻¹) = 0 at h
    exact congrArg Line.mk (dist_eq_zero.mp ((Real.rpow_eq_zero_iff_of_nonneg dist_nonneg).mp h).1)

theorem distance (x y : Line) : dist x y = dist x.coord y.coord ^ ((3:ℝ)⁻¹) := rfl

theorem edistance (x y : Line) :
    edist x y = edist x.coord y.coord ^ ((3:ℝ)⁻¹) := by
  rw [edist_dist, edist_dist, distance, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]

theorem forward : HolderWith 1 (3:ℝ≥0)⁻¹ Line.mk := by
  intro x y
  rw [edistance, ENNReal.coe_one, one_mul, NNReal.coe_inv, NNReal.coe_ofNat]

theorem backward : HolderWith 1 3 Line.coord := by
  intro x y
  rw [edistance x y, ENNReal.coe_one, one_mul, NNReal.coe_ofNat,
    ENNReal.rpow_inv_rpow (by norm_num)]

/-- The topology survives the change of metric. -/
def chart : ℝ ≃ₜ Line where
  toFun := Line.mk
  invFun := Line.coord
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := forward.continuous (by norm_num)
  continuous_invFun := backward.continuous (by norm_num)

/-- Both directions of the dimension calculation follow from the two
Hölder estimates. This holds even for nonmeasurable subsets. -/
theorem dimension_image (s : Set ℝ) : dimH (Line.mk '' s) = dimH s * 3 := by
  have hu := forward.dimH_image_le (by norm_num) s
  have hl := backward.dimH_image_le (by norm_num) (Line.mk '' s)
  rw [image_image, show (fun x => (Line.mk x).coord) = (id : ℝ → ℝ) from rfl, image_id] at hl
  rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat, div_eq_mul_inv, inv_inv] at hu
  rw [ENNReal.coe_ofNat, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))] at hl
  exact le_antisymm hu hl

theorem dimension : dimH (univ : Set Line) = 3 := by
  have surj : Function.Surjective Line.mk := fun x => ⟨x.coord, rfl⟩
  simpa only [image_univ, surj.range_eq, Real.dimH_univ, one_mul] using
    dimension_image (univ : Set ℝ)

/-- The dimension increase already occurs on a bounded arc. -/
theorem dimension_arc {a b : ℝ} (hab : a < b) :
    dimH (Line.mk '' Icc a b) = 3 := by
  have hi : (interior (Icc a b)).Nonempty := by
    rw [interior_Icc]
    exact Set.nonempty_Ioo.mpr hab
  rw [dimension_image, Real.dimH_of_nonempty_interior hi, Module.finrank_self,
      Nat.cast_one, one_mul]

/-- At every point the two-sided metric difference quotient diverges. -/
theorem speed (x : ℝ) :
    Tendsto (fun h : ℝ => dist (Line.mk (x+h)) (Line.mk x) / |h|)
      (𝓝[≠] 0) atTop := by
  have h₁ : Tendsto (fun h : ℝ => |h|⁻¹) (𝓝[≠] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_abs_nhdsNE_zero
  refine ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp h₁).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : |h| ≠ 0 := abs_ne_zero.mpr hh
  simp only [Function.comp_apply, distance, Real.dist_eq, add_sub_cancel_left]
  rw [Real.inv_rpow (abs_nonneg h), ← Real.rpow_neg (abs_nonneg h),
    show -(2/3:ℝ) = (3:ℝ)⁻¹ - 1 by norm_num, Real.rpow_sub_one hh']

/-- No Euclidean target or stochastic process is assumed. This tests
the implication from singular metric speed alone. -/
theorem singular_without_dimension_two :
    Continuous Line.mk ∧
    (∀ x : ℝ, Tendsto (fun h : ℝ => dist (Line.mk (x+h)) (Line.mk x) / |h|)
      (𝓝[≠] 0) atTop) ∧ dimH (range Line.mk) ≠ 2 := by
  have surj : Function.Surjective Line.mk := fun x => ⟨x.coord, rfl⟩
  refine ⟨forward.continuous (by norm_num), speed, ?_⟩
  rw [surj.range_eq, dimension]
  norm_num

end Snowflake

open scoped ENNReal
open Real (goldenRatio)

/-- Also covers the Euclidean norm and any other norm on a
four-dimensional real vector space. -/
theorem ambient_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h : Module.finrank ℝ E = 4) (s : Set E) :
    dimH s ≤ 4 := by
  have ht := (dimH_mono (Set.subset_univ s)).trans_eq (Real.dimH_univ_eq_finrank E)
  simpa only [h, Nat.cast_ofNat] using ht

/-- For the standard four-coordinate real normed space. This test
concerns the usual Hausdorff dimension, with its ordinary ambient metric. -/
theorem dimension_four_bound (s : Set (Fin 4 → ℝ)) : dimH s ≤ 4 := by
  simpa using (dimH_mono (Set.subset_univ s)).trans_eq (Real.dimH_univ_pi_fin 4)

theorem dimension_four_exclusion (s : Set (Fin 4 → ℝ)) :
    dimH s < ENNReal.ofReal (4 + (goldenRatio⁻¹)^3) := by
  have hp : 0 < (goldenRatio⁻¹)^3 := pow_pos (inv_pos.mpr gold_pos) _
  have h := ENNReal.ofReal_lt_ofReal_iff (p := 4) (by linarith : 0 < 4 + (goldenRatio⁻¹)^3)
  have ht := h.mpr (show (4:ℝ) < 4 + (goldenRatio⁻¹)^3 by linarith)
  rw [ENNReal.ofReal_ofNat] at ht
  exact (dimension_four_bound s).trans_lt ht

namespace Duality

/-- Coordinates for homogeneous point representatives or plane coefficients.
For points the last coordinate is one on the chosen affine chart. -/
structure Quad where
  x : ℝ
  y : ℝ
  z : ℝ
  w : ℝ

def pairing (p a : Quad) : ℝ := p.x*a.x + p.y*a.y + p.z*a.z + p.w*a.w
def incident (p a : Quad) : Prop := pairing p a = 0

def scale (c : ℝ) (p : Quad) : Quad := ⟨c*p.x, c*p.y, c*p.z, c*p.w⟩
def stretch (c : ℝ) (p : Quad) : Quad := ⟨c*p.x, p.y, p.z, p.w⟩

theorem incident_representatives {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (p a : Quad) :
    incident (scale c p) (scale d a) ↔ incident p a := by
  have eq : pairing (scale c p) (scale d a) = c*d*pairing p a := by
    simp only [pairing, scale]
    ring
  simp [incident, eq, hc, hd]

/-- Coordinate duality interchanges points and planes. -/
theorem dual_incidence (p a : Quad) : incident p a ↔ incident a p := by
  have h : pairing p a = pairing a p := by unfold pairing; ring
  rw [incident, incident, h]

theorem stretch_scale (c d : ℝ) (p : Quad) :
    stretch c (scale d p) = scale d (stretch c p) := by
  simp only [stretch, scale]
  congr 1
  ring

/-- The inverse stretch supplies bijectivity on representatives. -/
def stretchEquiv {c : ℝ} (hc : c ≠ 0) : Quad ≃ Quad where
  toFun := stretch c
  invFun := stretch c⁻¹
  left_inv p := by simp [stretch, inv_mul_cancel_left₀ hc]
  right_inv p := by simp [stretch, mul_inv_cancel_left₀ hc]

theorem reciprocal_incidence {c : ℝ} (hc : c ≠ 0) (p a : Quad) :
    incident (stretchEquiv hc p) ((stretchEquiv hc).symm a) ↔ incident p a := by
  change incident (stretch c p) (stretch c⁻¹ a) ↔ incident p a
  have eq : pairing (stretch c p) (stretch c⁻¹ a) = pairing p a := by
    simp only [pairing, stretch]
    rw [mul_mul_mul_comm c, mul_inv_cancel₀ hc, one_mul]
  rw [incident, incident, eq]

/-- Squared ordinary Euclidean distance on the w = 1 chart. -/
def sqDist (p q : Quad) : ℝ := (p.x-q.x)^2 + (p.y-q.y)^2 + (p.z-q.z)^2

/-- Distinct affine distances for a pair related by an incidence-preserving
bijection. All four point representatives involved have last coordinate 1. -/
theorem metric_not_invariant :
    ∃ (f g : Quad ≃ Quad) (p q : Quad),
      (∀ x a, incident (f x) (g a) ↔ incident x a) ∧
      (∀ x, (f x).w = x.w) ∧ p.w = 1 ∧ q.w = 1 ∧
      sqDist p q = 1 ∧ sqDist (f p) (f q) = 4 := by
  have hc : (2:ℝ) ≠ 0 := by norm_num
  refine ⟨stretchEquiv hc, (stretchEquiv hc).symm, ⟨0,0,0,1⟩, ⟨1,0,0,1⟩,
    reciprocal_incidence hc, fun _ => rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [sqDist, stretchEquiv, stretch]

/-- Any distance recovered from incidence and the affine chart alone would
be invariant under these automorphisms. This excludes that inference. -/
theorem no_incidence_metric :
    ¬ ∀ (f g : Quad ≃ Quad), (∀ x a, incident (f x) (g a) ↔ incident x a) →
      (∀ x, (f x).w = x.w) → ∀ p q, p.w = 1 → q.w = 1 →
      sqDist (f p) (f q) = sqDist p q := by
  obtain ⟨f,g,p,q,hfg,hw,hp,hq,h₁,h₄⟩ := metric_not_invariant
  intro h
  have eq := h f g hfg hw p q hp hq
  rw [h₁,h₄] at eq
  norm_num at eq

end Duality

end CrossMath.Watch
