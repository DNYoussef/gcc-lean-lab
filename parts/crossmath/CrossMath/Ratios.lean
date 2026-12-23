import CrossMath.Bridges
import CrossMath.Sharing

/-!
# Natural units, reciprocal consistency and concrete incidence weights

Homogeneity alone permits many means. A symmetric positive operation
commuting with common scaling and inversion is forced to be geometric.
The applications below use the icosahedron's face incidences and counts.
Vertex readings are arbitrary.

# Two positive readings and the weights of an icosahedron

For two positive inputs the hypotheses of `forced_midpoint` are positive output,
symmetry, covariance under common positive scaling and commutation with
simultaneous inversion. These are the positive range and the three axioms of
[MallahiKaraiSafari2018], Theorem 3.1, preprint pp. 4-5. Their proof uses logarithms.
Here multiplying both reciprocal inputs by the original product swaps the arguments.
Symmetry then makes the square of the answer equal to that product. Positivity
selects its root [CarneiroEtAl2020]. In the terminology of [Raissouli2011],
Section 2, p. 161, the inversion hypothesis `recip` says the operation equals its dual.

The twenty triangles of [Gray2007], pp. 5-6, use every vertex five times.
Giving each occurrence one fifth of its value recovers the total. Compare
organization-level fractional counting in [WaltmanVanEck2015], preprint pp. 5-6,
construction and Tables 4-5. In `geometric_incidence` this calculation takes
place on logarithms. For weight axioms and the conversion from repetitions
to integer weights see [PalesPasteczka2018], preprint p. 5 and Theorem 2.3,
formula (2.2) on p. 7.

Keller's corner formula [Keller2016], Example 1.1 and Theorem 2.1, gives one fifth minus one
half plus one third at each of sixty corners. In `fractional_euler` the halves are counted over
face edges and the three thirds are combined per face. Finally `profiles` uses linearity under
division by a constant [KudryashovEtAl2020]. The equality alone makes no claim about
integrability of the profiles.

References
[MallahiKaraiSafari2018] K. Mallahi-Karai and P. Safari, Future exchange rates and Siegel's
paradox, Global Finance Journal 37, 168-172, 2018, doi:10.1016/j.gfj.2018.04.007.
[Raissouli2011] M. Raissouli, Stability and Stabilizability for Means, Applied Mathematics
E-Notes 11, 159-174, 2011.
[CarneiroEtAl2020] M. Carneiro, F. van Doorn and Y. Kudryashov, Mathlib.Data.Real.Sqrt, Mathlib,
file copyright year, 2020.
[Gray2007] R. W. Gray, Icosahedron, Encyclopedia Polyhedra, 2007.
[Keller2016] M. Keller, Geometric and spectral consequences of curvature bounds on
tessellations, Preprint, 2016, arXiv:1612.08676.
[PalesPasteczka2018] Z. Pales and P. Pasteczka, On Kedlaya type inequalities for weighted means,
Journal of Inequalities and Applications 2018, article 99, 2018, doi:10.1186/s13660-018-1685-z.
[WaltmanVanEck2015] L. Waltman and N. J. van Eck, Field-normalized citation impact indicators
and the choice of an appropriate counting method, arXiv, 2015, arXiv:1501.04431.
[KudryashovEtAl2020] Y. Kudryashov, P. Massot and S. Gouezel,
Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic, Mathlib, file copyright year, 2020.
-/
noncomputable section
namespace CrossMath.Ratios
open GK Synergetics Icosa Finset

/-- Only the positive orthant is used. No continuity or differentiability is needed. -/
theorem forced_midpoint (M : ℝ → ℝ → ℝ)
    (pos : ∀ x y, 0 < x → 0 < y → 0 < M x y)
    (symm : ∀ x y, 0 < x → 0 < y → M x y = M y x)
    (scale : ∀ r x y, 0 < r → 0 < x → 0 < y → M (r*x) (r*y) = r * M x y)
    (recip : ∀ x y, 0 < x → 0 < y → M x⁻¹ y⁻¹ = (M x y)⁻¹)
    (a b : Pos) :
    M a.val b.val = (Units.midpoint a b).val := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  rw [Units.midpoint_value]
  change M x y = Real.sqrt (x*y)
  -- Scaling the reciprocal pair by the product of the inputs reverses their order.
  have h := scale (x*y) x⁻¹ y⁻¹ (mul_pos hx hy) (inv_pos.mpr hx) (inv_pos.mpr hy)
  rw [mul_right_comm, mul_inv_cancel₀ hx.ne', one_mul, mul_assoc,
    mul_inv_cancel₀ hy.ne', mul_one, recip x y hx hy, symm y x hy hx, ← div_eq_mul_inv] at h
  apply Eq.symm
  rw [Real.sqrt_eq_iff_eq_sq (mul_pos hx hy).le (pos x y hx hy).le, sq]
  exact ((eq_div_iff (pos x y hx hy).ne').mp h).symm

/-- The arithmetic mean scales correctly but gives two and a half for one and four, whose
geometric midpoint is two. -/
theorem scale_alone :
    (∀ r x y : ℝ, (r*x+r*y)/2 = r*((x+y)/2)) ∧
      ((1:ℝ)+4)/2 ≠ (Units.midpoint ⟨1, one_pos⟩ ⟨4, by norm_num⟩).val := by
  refine ⟨by intros; ring, ?_⟩
  rw [Units.midpoint_value]
  norm_num
  intro h
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 4)]

/-- Taking both reciprocals inverts the geometric midpoint. -/
theorem reciprocal_midpoint (x y : Pos) :
    (Units.midpoint ⟨x.val⁻¹, inv_pos.mpr x.property⟩
      ⟨y.val⁻¹, inv_pos.mpr y.property⟩).val = (Units.midpoint x y).val⁻¹ := by
  rw [Units.midpoint_value, Units.midpoint_value]
  change Real.sqrt (x.val⁻¹ * y.val⁻¹) = _
  rw [← mul_inv, Real.sqrt_inv]

/-- Collect the triangular faces containing a given vertex. -/
def owners (v : Vertex) : Finset (Finset Vertex) := faceFamily.filter fun f => v ∈ f

/-- Each vertex occurs in exactly five triangular faces. -/
theorem five (v : Vertex) : (owners v).card = 5 := five_triangles v

/-- Every vertex therefore has at least one face to receive its share. -/
theorem inhabited (v : Vertex) : (owners v).Nonempty :=
  Finset.card_pos.mp (by rw [five]; decide)

/-- Every vertex observation is recorded in five triangles, each contributing a fifth. -/
theorem fifths (x : Vertex → ℝ) :
    (∑ f ∈ faceFamily, ∑ v ∈ f, x v / 5) = ∑ v, x v := by
  have hf (f : Finset Vertex) : (∑ v ∈ f, x v / 5) =
      ∑ v : Vertex, if v ∈ f then x v / 5 else 0 := by rw [← sum_filter]; simp
  simp_rw [hf]
  -- Sum by vertex so the five equal contributions can be combined.
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter, sum_const, five_triangles, nsmul_eq_mul]
  norm_num
  ring

/-- Giving each of five copies weight one fifth preserves the geometric mean of the twelve
vertex readings. -/
theorem geometric_incidence (x : Vertex → Pos) :
    Means.weighted geometric (univ.sigma (α := fun _ => Finset Vertex) owners)
      (fun _ => 1/5) (fun p => x p.1) = Means.mean geometric univ x := by
  simpa only [five, Nat.cast_ofNat] using
    Sharing.incidence_mean geometric univ owners (fun i _ => inhabited i) x

/-- The weighted face counts recover twelve vertices and thirty edges, so the alternating sum is
two. -/
theorem fractional_euler :
    (∑ f ∈ faceFamily, ∑ _ ∈ f, (1:ℝ)/5) -
      (∑ f ∈ faceFamily, ∑ _ ∈ pairs f, (1:ℝ)/2) + faceFamily.card = 2 := by
  rw [fifths (fun _ => 1), Sharing.edge_halves faceFamily closed_triangles (fun _ => 1)]
  simp [faceFamily_count, edge_count, vertex_count]
  norm_num

/-- Any time profile at a vertex may be assigned to its five triangles. -/
theorem profiles (u : Vertex → GK.Weight) (g : Vertex → ℝ → ℝ) (a b : ℝ) :
    (∑ p ∈ univ.sigma (α := fun _ => Finset Vertex) owners,
      (Sharing.share (u p.1) 5 (by decide)).integral (g p.1) a b) =
      ∑ v, (u v).integral (g v) a b := by
  -- First extract the factor of one fifth from each integral. The remaining identity is finite
  -- counting.
  simp only [Sharing.share_integral]
  simpa only [five] using Sharing.conserve univ owners (fun i _ => inhabited i)
    (fun i => (u i).integral (g i) a b)

end CrossMath.Ratios
