import CrossMath.Euler
import CrossMath.Bridges

/-!
# Filling the cuboctahedron

Identify all integer points with even coordinate sum in the solid, without assuming
a count for the interior. The parity restriction matters in the step from n to n+1.

A face-centered cubic site has integer coordinates with even sum. Cut the coordinate cube by
eight triangular faces, as in Appendix A of [TorquatoJiao2009]. The result is the
three-dimensional case of the signed inequalities in Proposition 18 of [ArdilaEtAl2008]. Here
`actual` identifies the sites in each dilated solid with the corresponding integer solutions,
including the origin at scale zero.

Parity matters in `step`. Without it the sum of the absolute coordinates could fall one short of
the new outer bound and still lie beyond the old one. Once that case is excluded, finite
additivity [Nelson2023] counts each new shell once. The abstract of [Coxeter1974] states the
positive shell count. Section 222.10 of [FullerTotal1997] sums the layers with one center.
Compare Table VII of [TeoSloane1985] and the FCC example in [ConwaySloane1997] with
`lattice_polynomial`.

The polynomial counts sites. In `exact_correction` the leading term of six times that count is
the volume in tetrahedral units. In `density` the denominator is ordinary volume, so the limit
is half a site per unit volume. Sphere radii play no role in this density.

References
[TeoSloane1985] B. K. Teo and N. J. A. Sloane, Magic Numbers in Polygonal and Polyhedral
Clusters, Inorganic Chemistry 24, 4545-4558, 1985, doi:10.1021/ic00220a025.
[FullerTotal1997] R. Buckminster Fuller with E. J. Applewhite, Synergetics, Explorations in the
Geometry of Thinking, Estate electronic edition, 1997.
[ConwaySloane1997] J. H. Conway and N. J. A. Sloane, Low-dimensional lattices. VII. Coordination
sequences, Proc. R. Soc. Lond. A 453, 1997, doi:10.1098/rspa.1997.0126.
[ArdilaEtAl2008] F. Ardila, M. Beck, S. Hosten, J. Pfeifle and K. Seashore, Root polytopes and
growth series of root lattices, preprint v1, 2008, arXiv:0809.5123.
[TorquatoJiao2009] S. Torquato and Y. Jiao, Dense Packings of Polyhedra: Platonic and
Archimedean Solids, Physical Review E 80, 041104, 2009, doi:10.1103/PhysRevE.80.041104.
[Coxeter1974] H. S. M. Coxeter, Polyhedral Numbers, For Dirk Struik, pp. 25-35, 1974,
doi:10.1007/978-94-010-2115-9_4.
[Nelson2023] P. Nelson, Mathlib.Data.Set.Card, Mathlib4, file copyright year, 2023.
-/
noncomputable section
namespace CrossMath.Cluster
open Synergetics Synergetics.Lattice Filter Topology MeasureTheory GK
open scoped Pointwise

/-- Even-sum integer triples within both the cube and octahedron bounds at scale n. -/
def ball (n : ℕ) : Set Site := {p | fcc p ∧
  |p 0| ≤ (n:ℤ) ∧ |p 1| ≤ (n:ℤ) ∧ |p 2| ≤ (n:ℤ) ∧
  |p 0|+|p 1|+|p 2| ≤ 2*(n:ℤ)}

/-- At zero scale every coordinate must vanish. -/
theorem zero : ball 0 = {0} := by
  rw [← shell_zero]
  refine Set.Subset.antisymm (fun p hp => ?_) (fun p hp => ?_)
  · exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2,
      Or.inl (le_antisymm hp.2.1 (by simp))⟩
  · exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1⟩

/-- Increasing the scale by one adds exactly the new outer shell, disjoint from the previous
ball. -/
theorem step (n : ℕ) :
    ball (n+1) = ball n ∪ shell (n+1) ∧ Disjoint (ball n) (shell (n+1)) := by
  constructor
  · ext p
    -- Strict coordinate bounds round down by one. The even absolute sum rounds the strict total
    -- bound down by two.
    simp only [ball, shell, Set.mem_setOf_eq, Set.mem_union, fcc, Nat.cast_add,
      Nat.cast_one, abs_eq_max_neg]
    omega
  · rw [Set.disjoint_left]
    intro p hp hq
    simp only [ball, shell, Set.mem_setOf_eq, Nat.cast_add, Nat.cast_one] at hp hq
    omega

/-- The finite integer ball has the cumulative population obtained by summing the shells from
the center outward. -/
theorem counted (n : ℕ) : (ball n).Finite ∧ (ball n).ncard = Shells.cluster n := by
  induction n with
  | zero => simp [zero, Shells.cluster, Shells.center.1]
  | succ n ih =>
    -- A positive finite-valued cardinality excludes an infinite shell, whose natural cardinality
    -- would be zero.
    have h : (shell (n+1)).Finite := Set.finite_of_ncard_pos
      (by rw [shell_count (Nat.succ_pos _)]; positivity)
    rw [(step n).1]
    refine ⟨ih.1.union h, ?_⟩
    rw [Set.ncard_union_eq (step n).2 ih.1 h, ih.2, shell_eq_mesh,
      Shells.cluster, Shells.cluster, Finset.sum_range_succ _ (n.succ)]

/-- Positive scaling multiplies each of the three coordinate bounds and the absolute-sum bound
by the same factor. -/
theorem in_shape {r : ℝ} (hr : 0 < r) (x : Point) :
    x ∈ r • Solids.ve ↔
      |x 0| ≤ r ∧ |x 1| ≤ r ∧ |x 2| ≤ r ∧ |x 0|+|x 1|+|x 2| ≤ 2*r := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  change (∀ i, |r⁻¹*x i| ≤ 1) ∧ (∑ i, |r⁻¹*x i|) ≤ 2 ↔ _
  simp only [abs_mul, abs_inv, abs_of_pos hr, ← Finset.mul_sum, inv_mul_le_iff₀ hr, mul_one,
    Fin.sum_univ_three, mul_comm r 2]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨h 0,h 1,h 2,h'⟩
  · rintro ⟨h0,h1,h2,h⟩
    refine ⟨fun i => ?_, h⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- Lattice sites whose embedded real coordinates lie in the dilated cuboctahedron. -/
def sites (n : ℕ) : Set Site := {p | fcc p ∧ embed p ∈ (n:ℝ) • Solids.ve}

/-- The geometric membership test and the four integer bounds pick out the same FCC sites at
every natural scale. -/
theorem actual (n : ℕ) : sites n = ball n := by
  cases n with
  | zero =>
    rw [zero]
    -- The zero dilation of a nonempty solid is a singleton. The positive-scale inverse used
    -- below would fail here.
    have h : Solids.ve.Nonempty := ⟨0, by
      constructor
      · intro i; simp
      · simp [Solids.oct]⟩
    ext p
    simp only [sites, Nat.cast_zero, Set.zero_smul_set h, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_,e⟩
      ext i
      simpa using (show (p i : ℝ) = 0 from congrFun e i)
    · rintro rfl
      constructor
      · simp [fcc]
      · ext i; simp [embed]
  | succ n =>
    ext p
    simp only [sites, Set.mem_setOf_eq, in_shape (by positivity : 0 < (n.succ:ℝ)), ball, embed]
    norm_cast

/-- Three times the number of sites is an integer cubic with constant term three. -/
theorem lattice_polynomial (n : ℕ) :
    3 * (sites n).ncard = 10*n^3 + 15*n^2 + 11*n + 3 := by
  rw [actual, (counted n).2, Shells.cluster_formula]

/-- In tetrahedral units the discrepancy between six times the site count and the volume is a
quadratic. -/
theorem exact_correction (n : ℕ) :
    6 * ((sites n).ncard:ℝ) = relativeVolume ((n:ℝ) • Solids.ve) +
      30*(n:ℝ)^2 + 22*n + 6 := by
  have e : 3 * ((sites n).ncard:ℝ) = 10*(n:ℝ)^3 + 15*(n:ℝ)^2 + 11*n + 3 := by
    exact_mod_cast lattice_polynomial n
  rw [Bridges.relative_scale (by positivity : 0 ≤ (n:ℝ)), Solids.ve_volume]
  linarith

/-- Dividing the site count by ordinary volume gives a limit of one half as the integer scale
grows. -/
theorem density :
    Tendsto (fun n : ℕ => ((sites n).ncard:ℝ) / volume.real ((n:ℝ) • Solids.ve))
      atTop (𝓝 (1/2)) := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  -- The lower-degree terms become three inverse powers of the scale. Each tends to zero.
  have he := (tendsto_const_nhds (x := (1:ℝ)/2)).add
    (((t.const_mul (3/4)).add ((t.pow 2).const_mul (11/20))).add ((t.pow 3).const_mul (3/20)))
  simp only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero] at he
  refine he.congr' ?_
  -- It suffices to divide by volume at positive scales. The zero term has no effect on this
  -- limit.
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hv : volume.real ((n:ℝ) • Solids.ve) = (20/3)*(n:ℝ)^3 := by
    have v := Bridges.relative_scale (show 0 ≤ (n:ℝ) by positivity) Solids.ve
    rw [Solids.ve_volume, Solids.actual_conversion] at v
    linarith
  have h := exact_correction n
  rw [Bridges.relative_scale (by positivity : 0 ≤ (n:ℝ)), Solids.ve_volume] at h
  rw [hv, show ((sites n).ncard:ℝ) = ((n:ℝ)^3 * 20 + 30*(n:ℝ)^2 + 22*n + 6)/6 by linarith]
  field_simp
  ring

end CrossMath.Cluster
