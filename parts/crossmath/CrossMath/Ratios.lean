import CrossMath.Bridges
import CrossMath.Sharing

/-!
# Natural units, reciprocal consistency and concrete incidence weights

Homogeneity alone permits many means. A symmetric positive operation
commuting with common scaling and inversion is forced to be geometric.
Then we apply the fractional ownership theorem to the measured icosahedron.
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
  have h := scale (x*y) x⁻¹ y⁻¹ (mul_pos hx hy) (inv_pos.mpr hx) (inv_pos.mpr hy)
  rw [mul_right_comm, mul_inv_cancel₀ hx.ne', one_mul, mul_assoc,
    mul_inv_cancel₀ hy.ne', mul_one, recip x y hx hy, symm y x hy hx, ← div_eq_mul_inv] at h
  apply Eq.symm
  rw [Real.sqrt_eq_iff_eq_sq (mul_pos hx hy).le (pos x y hx hy).le, sq]
  exact ((eq_div_iff (pos x y hx hy).ne').mp h).symm

theorem scale_alone :
    (∀ r x y : ℝ, (r*x+r*y)/2 = r*((x+y)/2)) ∧
      ((1:ℝ)+4)/2 ≠ (Units.midpoint ⟨1, one_pos⟩ ⟨4, by norm_num⟩).val := by
  refine ⟨by intros; ring, ?_⟩
  rw [Units.midpoint_value]
  norm_num
  intro h
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 4)]

theorem reciprocal_midpoint (x y : Pos) :
    (Units.midpoint ⟨x.val⁻¹, inv_pos.mpr x.property⟩
      ⟨y.val⁻¹, inv_pos.mpr y.property⟩).val = (Units.midpoint x y).val⁻¹ := by
  rw [Units.midpoint_value, Units.midpoint_value]
  change Real.sqrt (x.val⁻¹ * y.val⁻¹) = _
  rw [← mul_inv, Real.sqrt_inv]

def owners (v : Vertex) : Finset (Finset Vertex) := faceFamily.filter fun f => v ∈ f

theorem five (v : Vertex) : (owners v).card = 5 := five_triangles v

theorem inhabited (v : Vertex) : (owners v).Nonempty :=
  Finset.card_pos.mp (by rw [five]; decide)

/-- Every vertex observation is recorded in five triangles, each contributing a fifth. -/
theorem fifths (x : Vertex → ℝ) :
    (∑ f ∈ faceFamily, ∑ v ∈ f, x v / 5) = ∑ v, x v := by
  have hf (f : Finset Vertex) : (∑ v ∈ f, x v / 5) =
      ∑ v : Vertex, if v ∈ f then x v / 5 else 0 := by rw [← sum_filter]; simp
  simp_rw [hf]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter, sum_const, five_triangles, nsmul_eq_mul]
  norm_num
  ring

theorem geometric_incidence (x : Vertex → Pos) :
    Means.weighted geometric (univ.sigma (α := fun _ => Finset Vertex) owners)
      (fun _ => 1/5) (fun p => x p.1) = Means.mean geometric univ x := by
  simpa only [five, Nat.cast_ofNat] using
    Sharing.incidence_mean geometric univ owners (fun i _ => inhabited i) x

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
  simp only [Sharing.share_integral]
  simpa only [five] using Sharing.conserve univ owners (fun i _ => inhabited i)
    (fun i => (u i).integral (g i) a b)

end CrossMath.Ratios
