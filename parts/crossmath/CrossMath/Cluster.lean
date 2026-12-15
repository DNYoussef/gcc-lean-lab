import CrossMath.Euler
import CrossMath.Bridges

/-!
# Filling the cuboctahedron

Identify the whole integer point set, without assuming the cardinality
of its interior. Parity is needed in the step from n to n+1.
-/
noncomputable section
namespace CrossMath.Cluster
open Synergetics Synergetics.Lattice Filter Topology MeasureTheory GK
open scoped Pointwise

def ball (n : ℕ) : Set Site := {p | fcc p ∧
  |p 0| ≤ (n:ℤ) ∧ |p 1| ≤ (n:ℤ) ∧ |p 2| ≤ (n:ℤ) ∧
  |p 0|+|p 1|+|p 2| ≤ 2*(n:ℤ)}

theorem zero : ball 0 = {0} := by
  rw [← shell_zero]
  refine Set.Subset.antisymm (fun p hp => ?_) (fun p hp => ?_)
  · exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2,
      Or.inl (le_antisymm hp.2.1 (by simp))⟩
  · exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1⟩

theorem step (n : ℕ) :
    ball (n+1) = ball n ∪ shell (n+1) ∧ Disjoint (ball n) (shell (n+1)) := by
  constructor
  · ext p
    simp only [ball, shell, Set.mem_setOf_eq, Set.mem_union, fcc, Nat.cast_add,
      Nat.cast_one, abs_eq_max_neg]
    omega
  · rw [Set.disjoint_left]
    intro p hp hq
    simp only [ball, shell, Set.mem_setOf_eq, Nat.cast_add, Nat.cast_one] at hp hq
    omega

theorem counted (n : ℕ) : (ball n).Finite ∧ (ball n).ncard = Shells.cluster n := by
  induction n with
  | zero => simp [zero, Shells.cluster, Shells.center.1]
  | succ n ih =>
    have h : (shell (n+1)).Finite := Set.finite_of_ncard_pos
      (by rw [shell_count (Nat.succ_pos _)]; positivity)
    rw [(step n).1]
    refine ⟨ih.1.union h, ?_⟩
    rw [Set.ncard_union_eq (step n).2 ih.1 h, ih.2, shell_eq_mesh,
      Shells.cluster, Shells.cluster, Finset.sum_range_succ _ (n.succ)]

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

def sites (n : ℕ) : Set Site := {p | fcc p ∧ embed p ∈ (n:ℝ) • Solids.ve}

theorem actual (n : ℕ) : sites n = ball n := by
  cases n with
  | zero =>
    rw [zero]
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

theorem lattice_polynomial (n : ℕ) :
    3 * (sites n).ncard = 10*n^3 + 15*n^2 + 11*n + 3 := by
  rw [actual, (counted n).2, Shells.cluster_formula]

theorem exact_correction (n : ℕ) :
    6 * ((sites n).ncard:ℝ) = relativeVolume ((n:ℝ) • Solids.ve) +
      30*(n:ℝ)^2 + 22*n + 6 := by
  have e : 3 * ((sites n).ncard:ℝ) = 10*(n:ℝ)^3 + 15*(n:ℝ)^2 + 11*n + 3 := by
    exact_mod_cast lattice_polynomial n
  rw [Bridges.relative_scale (by positivity : 0 ≤ (n:ℝ)), Solids.ve_volume]
  linarith

theorem density :
    Tendsto (fun n : ℕ => ((sites n).ncard:ℝ) / volume.real ((n:ℝ) • Solids.ve))
      atTop (𝓝 (1/2)) := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have he := (tendsto_const_nhds (x := (1:ℝ)/2)).add
    (((t.const_mul (3/4)).add ((t.pow 2).const_mul (11/20))).add ((t.pow 3).const_mul (3/20)))
  simp only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero] at he
  refine he.congr' ?_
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
