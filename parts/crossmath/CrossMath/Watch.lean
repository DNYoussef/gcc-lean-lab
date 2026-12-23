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

The two averages isolate the squared index in [ScholzeStix2018], equations (1.5) and (1.6). With
that factor the algebra gives `weighted_bound` for a parameter above three. Without it the
variable being bounded cancels. The exact real inequalities omit the approximation terms in the
paper.

Taking cube roots of ordinary distances on the line preserves continuity in both directions.
It triples Hausdorff dimension. The usual coordinate parametrization has infinite metric
speed at every point. The proof of `dimension_image` applies the metric version of the
dimension estimate in [Falconer2003], Proposition 2.3, twice. The
ambient bound of four concerns a fixed norm on a four-dimensional real vector space.

The point and plane transformations in [HartleyZisserman2004], equations (3.2) and (3.6),
suggest an explicit test. Stretch the first point coordinate by two and halve the matching plane
coefficient. The product stays fixed but a squared distance changes from one to four. The
statement `metric_not_invariant` is about representatives with the indicated chart conditions.
It makes no quotient construction.

References
[ScholzeStix2018] P. Scholze and J. Stix, Why abc is still a conjecture, note dated July 16,
2018.
[Falconer2003] K. Falconer, Fractal Geometry, Mathematical Foundations and Applications, 2nd
ed., Wiley, 2003, isbn:9780470848616.
[HartleyZisserman2004] R. Hartley and A. Zisserman, Multiple View Geometry in Computer Vision,
2nd ed., Cambridge University Press, 2004, isbn:978-0-521-54051-3.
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

/-- Keep the squared index in the leading term before averaging and express the result in the
model parameters. -/
def weighted (ℓ D P : ℝ) : ℝ := (ℓ+1)/4 * (P-D/6)

/-- Omitting the squared index leaves the same subtraction in every term of the average. -/
def unweighted (ℓ D P : ℝ) : ℝ := (ℓ+1)/4 * P - D/(2*ℓ)

/-- Sum with the j² factor retained, including the index shift to j = 1,…,n. -/
theorem weighted_sum (n : ℕ) (D P ℓ : ℝ) :
    ∑ k ∈ range n, (((k:ℝ)+1)*P - ((k:ℝ)+1)^2 * (D/(2*ℓ))) =
      (n:ℝ)*(n+1)/2 * P - (n:ℝ)*(n+1)*(2*n+1)/6 * (D/(2*ℓ)) := by
  -- Adding the last index increases the two standard sums by that index and its square.
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

/-- The subtracted term repeats n times. For either sign of P the other terms
sum to the triangular number times P. -/
theorem unweighted_sum (n : ℕ) (D P ℓ : ℝ) :
    ∑ k ∈ range n, (((k:ℝ)+1)*P - D/(2*ℓ)) =
      (n:ℝ)*(n+1)/2 * P - (n:ℝ) * (D/(2*ℓ)) := by
  -- Each extra term adds the next multiple of P and one copy of the fixed subtraction.
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

/-- With a positive number of terms, the sum of squares yields the weighted expression at the
odd parameter. -/
theorem weighted_average {n : ℕ} (hn : 0 < n) (D P : ℝ) :
    (∑ k ∈ range n, (((k:ℝ)+1)*P - ((k:ℝ)+1)^2 * (D/(2*(2*n+1))))) / n =
      weighted (2*n+1) D P := by
  -- Both divisors are positive. Insert the sum formula and cancel the number of terms.
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : 0 < 2*(n:ℝ)+1 := by positivity
  rw [weighted_sum, weighted]
  field_simp
  ring

/-- For a positive number of terms, averaging cancels the repeated count in the constant
subtraction. -/
theorem unweighted_average {n : ℕ} (hn : 0 < n) (D P : ℝ) :
    (∑ k ∈ range n, (((k:ℝ)+1)*P - D/(2*(2*n+1)))) / n =
      unweighted (2*n+1) D P := by
  -- The nonempty average permits division by n. The odd parameter is positive as well.
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : 0 < 2*(n:ℝ)+1 := by positivity
  rw [unweighted_sum, unweighted]
  field_simp
  ring

/-- Rearrange without dividing by the possibly vanishing final coefficient. -/
theorem weighted_iff {ℓ : ℝ} (hℓ : 0 < ℓ) (D P : ℝ) :
    -D/(2*ℓ) ≤ weighted ℓ D P ↔ (1-12/(ℓ*(ℓ+1)))*D/6 ≤ P := by
  -- Factor the difference into a positive multiplier and the residual inequality.
  have hp : 0 < (ℓ+1)/4 := by positivity
  have eq : weighted ℓ D P - -D/(2*ℓ) =
      (ℓ+1)/4 * (P - (1-12/(ℓ*(ℓ+1)))*D/6) := by
    unfold weighted
    -- Positivity of the parameter and its successor permits clearing their denominators.
    have hl : 0 < ℓ+1 := by positivity
    field_simp
    ring
  -- Only the positive outer factor is canceled, so the coefficient of D may still vanish.
  rw [← sub_nonneg, eq, mul_nonneg_iff_of_pos_left hp, sub_nonneg]

/-- For ℓ > 3 the coefficient is strictly positive, and the first
model gives a finite upper bound on D/6. -/
theorem weighted_bound {ℓ : ℝ} (hℓ : 3 < ℓ) (D P : ℝ) :
    -D/(2*ℓ) ≤ weighted ℓ D P ↔ D/6 ≤ P / (1-12/(ℓ*(ℓ+1))) := by
  have hpos : 0 < ℓ := by linarith
  -- Above three the parameter times its successor exceeds twelve, making the divisor positive.
  have hc : 0 < 1-12/(ℓ*(ℓ+1)) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith
  -- Dividing by that coefficient now preserves the inequality.
  rw [weighted_iff hpos, le_div_iff₀ hc, mul_comm (D/6), mul_div_assoc]

/-- For a positive parameter, canceling the common term leaves only the sign condition on P. -/
theorem unweighted_iff {ℓ : ℝ} (hℓ : 0 < ℓ) (D P : ℝ) :
    -D/(2*ℓ) ≤ unweighted ℓ D P ↔ 0 ≤ P := by
  have hp : 0 < (ℓ+1)/4 := by positivity
  rw [unweighted, neg_div, le_sub_iff_add_le, neg_add_cancel, mul_nonneg_iff_of_pos_left hp]

/-- When ell is positive and P is nonnegative, arbitrarily large D satisfy the second
comparison. The preceding `unweighted_iff` gives it for every D. -/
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
    -- Take cube roots in the ordinary triangle inequality, then use subadditivity of this power.
    refine (Real.rpow_le_rpow dist_nonneg (dist_triangle x.coord y.coord z.coord)
      (by norm_num : (0:ℝ) ≤ (3:ℝ)⁻¹)).trans ?_
    exact Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg (by norm_num) (by norm_num)
  eq_of_dist_eq_zero := by
    -- A positive power of a nonnegative distance can vanish only at distance zero.
    rintro ⟨x⟩ ⟨y⟩ h
    change dist x y ^ ((3:ℝ)⁻¹) = 0 at h
    exact congrArg Line.mk (dist_eq_zero.mp ((Real.rpow_eq_zero_iff_of_nonneg dist_nonneg).mp h).1)

/-- The new distance is exactly the cube root of the distance between the underlying real
coordinates. -/
theorem distance (x y : Line) : dist x y = dist x.coord y.coord ^ ((3:ℝ)⁻¹) := rfl

/-- Convert the distance identity to the extended nonnegative reals used for the dimension
estimates. -/
theorem edistance (x y : Line) :
    edist x y = edist x.coord y.coord ^ ((3:ℝ)⁻¹) := by
  rw [edist_dist, edist_dist, distance, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]

/-- The map into the altered metric satisfies a Holder bound of exponent one third with constant
one. -/
theorem forward : HolderWith 1 (3:ℝ≥0)⁻¹ Line.mk := by
  intro x y
  rw [edistance, ENNReal.coe_one, one_mul, NNReal.coe_inv, NNReal.coe_ofNat]

/-- Cubing the altered distance gives back the ordinary one, so the inverse has a Holder bound
of exponent three. -/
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
  -- The forward Holder bound gives an upper estimate. Apply the inverse bound to the image for
  -- the other side.
  have hu := forward.dimH_image_le (by norm_num) s
  have hl := backward.dimH_image_le (by norm_num) (Line.mk '' s)
  -- The round trip fixes the original set, so both estimates compare the same two dimensions.
  rw [image_image, show (fun x => (Line.mk x).coord) = (id : ℝ → ℝ) from rfl, image_id] at hl
  rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat, div_eq_mul_inv, inv_inv] at hu
  rw [ENNReal.coe_ofNat, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))] at hl
  exact le_antisymm hu hl

/-- The entire altered line is the image of the real line of Hausdorff dimension one, giving
dimension three. -/
theorem dimension : dimH (univ : Set Line) = 3 := by
  have surj : Function.Surjective Line.mk := fun x => ⟨x.coord, rfl⟩
  simpa only [image_univ, surj.range_eq, Real.dimH_univ, one_mul] using
    dimension_image (univ : Set ℝ)

/-- The dimension increase already occurs on a bounded arc. -/
theorem dimension_arc {a b : ℝ} (hab : a < b) :
    dimH (Line.mk '' Icc a b) = 3 := by
  -- A nondegenerate closed interval has interior, hence dimension one before changing the
  -- metric.
  have hi : (interior (Icc a b)).Nonempty := by
    rw [interior_Icc]
    exact Set.nonempty_Ioo.mpr hab
  rw [dimension_image, Real.dimH_of_nonempty_interior hi, Module.finrank_self,
      Nat.cast_one, one_mul]

/-- At every point the two-sided metric difference quotient diverges. -/
theorem speed (x : ℝ) :
    Tendsto (fun h : ℝ => dist (Line.mk (x+h)) (Line.mk x) / |h|)
      (𝓝[≠] 0) atTop := by
  -- The reciprocal of the absolute step diverges from either side of zero.
  have h₁ : Tendsto (fun h : ℝ => |h|⁻¹) (𝓝[≠] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_abs_nhdsNE_zero
  refine ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp h₁).congr' ?_
  -- Away from zero the speed equals that reciprocal raised to the positive power two thirds.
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
  -- Every point of the altered line has a real coordinate, so the image has dimension three.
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

/-- The reciprocal of the golden ratio has positive cube, so adding it to four exceeds every
such dimension. -/
theorem dimension_four_exclusion (s : Set (Fin 4 → ℝ)) :
    dimH s < ENNReal.ofReal (4 + (goldenRatio⁻¹)^3) := by
  -- The proposed excess is strictly positive. Transfer the strict bound to extended
  -- nonnegative reals.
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

/-- Pair point coordinates with the coefficients of the homogeneous plane equation. -/
def pairing (p a : Quad) : ℝ := p.x*a.x + p.y*a.y + p.z*a.z + p.w*a.w
/-- A zero pairing expresses incidence of the point with the plane. -/
def incident (p a : Quad) : Prop := pairing p a = 0

/-- Multiply all four entries by one scalar, as for a change of homogeneous representative. -/
def scale (c : ℝ) (p : Quad) : Quad := ⟨c*p.x, c*p.y, c*p.z, c*p.w⟩
/-- Multiply just the first coordinate, keeping the last coordinate and hence the affine chart
fixed. -/
def stretch (c : ℝ) (p : Quad) : Quad := ⟨c*p.x, p.y, p.z, p.w⟩

/-- Independent nonzero rescalings multiply the pairing by a nonzero product, preserving its
zero set. -/
theorem incident_representatives {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (p a : Quad) :
    incident (scale c p) (scale d a) ↔ incident p a := by
  -- Bilinearity extracts both scalars. Their product cannot create any additional zeros.
  have eq : pairing (scale c p) (scale d a) = c*d*pairing p a := by
    simp only [pairing, scale]
    ring
  simp [incident, eq, hc, hd]

/-- Coordinate duality interchanges points and planes. -/
theorem dual_incidence (p a : Quad) : incident p a ↔ incident a p := by
  have h : pairing p a = pairing a p := by unfold pairing; ring
  rw [incident, incident, h]

/-- The one-coordinate stretch commutes with scaling all coordinates, by commutativity of real
multiplication. -/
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

/-- The stretch on points and reciprocal stretch on plane coefficients cancel in the pairing. -/
theorem reciprocal_incidence {c : ℝ} (hc : c ≠ 0) (p a : Quad) :
    incident (stretchEquiv hc p) ((stretchEquiv hc).symm a) ↔ incident p a := by
  -- Only the first product changes, and its two nonzero scale factors cancel.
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
  -- Use the origin and first unit point in the affine chart. The stretch doubles their
  -- separation.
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
  -- Apply the proposed invariance to this pair. It would force the two distinct squared
  -- distances to agree.
  obtain ⟨f,g,p,q,hfg,hw,hp,hq,h₁,h₄⟩ := metric_not_invariant
  intro h
  have eq := h f g hfg hw p q hp hq
  rw [h₁,h₄] at eq
  norm_num at eq

end Duality

end CrossMath.Watch
