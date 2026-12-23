import GrossmanKatz.Averages
import GrossmanKatz.Weighted
import Synergetics.Boundary

/-!
# Fractional incidence accounting and continuous weights

Each feature carries an observation or a density and signal. Its owners share the
contribution equally. The same conservation identity covers both cases without
assuming integrability.

Four organizations each receiving a quarter give a concrete example of fractional counting.
Changing the unit counted can give unequal shares (Table 4 of [WaltmanVanEck2015]). Here each
feature splits equally among its own finite set of owners. The owners need only be present for
features in the sum, except that `integral_conserve` assumes a nonempty set for every feature.

For `incidence_mean`, decode the observations to real numbers and count both the total weight
and the weighted sum. For `share_average`, dividing a density by a positive integer scales its
integral and mass equally. These are algebraic identities with Lean's total division. They
include zero mass and do not establish integrability of an arbitrary signal.

References
[WaltmanVanEck2015] L. Waltman and N. J. van Eck, Field-normalized citation impact indicators
and the choice of an appropriate counting method, arXiv, 2015, arXiv:1501.04431.
-/
noncomputable section
namespace CrossMath.Sharing
open Finset Synergetics GK
variable {F C B : Type*}

/-- One feature has unit total ownership regardless of its positive multiplicity. -/
theorem total_one {o : Finset C} (ho : o.Nonempty) (x : ℝ) :
    (∑ _c ∈ o, x / o.card) = x := by
  have h : (o.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ho).ne'
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ h]

/-- A vertex of a cubic grid has one adjacent cell per sign triple. -/
abbrev Octant := Fin 3 → Bool

/-- Three independent sign choices give eight cells. Eight shares of one eighth fill the unit. -/
theorem eight_corners : Fintype.card Octant = 8 ∧
    (∑ _c : Octant, (1:ℝ)/8) = 1 := by
  have h : Fintype.card Octant = 8 := by simp [Octant, Fintype.card_fun]
  exact ⟨h, by simp [h]⟩

/-- Sum over feature and owner pairs by grouping each feature's shares back into its original
value. -/
theorem conserve (s : Finset F) (o : F → Finset C) (ho : ∀ i ∈ s, (o i).Nonempty)
    (x : F → ℝ) :
    ∑ p ∈ s.sigma (α := fun _ => C) o, x p.1 / (o p.1).card = ∑ i ∈ s, x i := by
  rw [sum_sigma]
  exact sum_congr rfl fun i hi => total_one (ho i hi) (x i)

/-- Forgetting duplicate labels after reweighting leaves the GK mean unchanged,
including geometric means on positive observations. -/
theorem incidence_mean (β : Scale B) (s : Finset F) (o : F → Finset C)
    (ho : ∀ i ∈ s, (o i).Nonempty) (x : F → B) :
    GK.Means.weighted β (s.sigma (α := fun _ => C) o)
      (fun p => 1 / (o p.1).card) (fun p => x p.1) = GK.Means.mean β s x := by
  -- Compare real coordinates. Counting one per feature determines the denominator.
  apply β.symm.injective
  rw [GK.Means.decode_weighted, GK.Means.decode_mean,
    conserve s o ho (fun _ => 1)]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  -- Counting the decoded observation per feature now gives the numerator.
  congr 1
  simpa only [div_mul_eq_mul_div, one_mul] using conserve s o ho (fun i => β.symm (x i))

/-- Specialization to actual edge-face incidences in the supplied surface model. -/
theorem edge_halves {V : Type*} [DecidableEq V] (fs : Finset (Finset V))
    (hc : Boundary.closedTriangles fs) (x : Finset V → ℝ) :
    (∑ f ∈ fs, ∑ e ∈ pairs f, x e / 2) = ∑ e ∈ Boundary.edges fs, x e := by
  -- Extend each face sum by zero to a common edge set so that the two sums can be exchanged.
  have eq (f : Finset V) (hf : f ∈ fs) :
      (∑ e ∈ pairs f, x e / 2) =
      ∑ e ∈ Boundary.edges fs, if e ∈ pairs f then x e / 2 else 0 := by
    have hsub : pairs f ⊆ Boundary.edges fs := fun e he => mem_biUnion.mpr ⟨f, hf, he⟩
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
  -- Count faces through each edge. Closedness gives two contributions, each worth half the
  -- edge value.
  rw [sum_congr rfl eq, sum_comm]
  apply sum_congr rfl
  intro e he
  rw [← sum_filter, sum_const, hc.2 e he]
  norm_num
  ring

/-- Split any supplied positive continuous density into equal shares. -/
def share (u : Weight) (n : ℕ) (hn : 0 < n) : Weight where
  w t := u t / n
  cont := u.cont.div_const _
  pos t := div_pos (u.pos t) (by exact_mod_cast hn)

/-- A constant divisor passes through the interval integral, so the weighted signal scales with
the density. -/
theorem share_integral (u : Weight) (n : ℕ) (hn : 0 < n) (f : ℝ → ℝ) (a b : ℝ) :
    (share u n hn).integral f a b = u.integral f a b / n := by
  simp only [Weight.integral, share, div_mul_eq_mul_div, intervalIntegral.integral_div]

/-- The same scaling law holds for the total weight of the interval. -/
theorem share_mass (u : Weight) (n : ℕ) (hn : 0 < n) (a b : ℝ) :
    (share u n hn).mass a b = u.mass a b / n := by
  simp only [Weight.mass, share, intervalIntegral.integral_div]

/-- A positive divisor cancels from the two parts of the average, even on a degenerate interval. -/
theorem share_average (u : Weight) (n : ℕ) (hn : 0 < n) (f : ℝ → ℝ) (a b : ℝ) :
    (share u n hn).average f a b = u.average f a b := by
  rw [Weight.average, share_integral, share_mass, div_div_div_cancel_right₀
    (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)]
  rfl

/-- Each feature may have its own multiplicity, density, and signal. -/
theorem integral_conserve (s : Finset F) (o : F → Finset C) (ho : ∀ i, (o i).Nonempty)
    (u : F → Weight) (f : F → ℝ → ℝ) (a b : ℝ) :
    (∑ p ∈ s.sigma (α := fun _ => C) o,
      (share (u p.1) (o p.1).card (card_pos.mpr (ho p.1))).integral (f p.1) a b)
      = ∑ i ∈ s, (u i).integral (f i) a b := by
  -- Pull the divisor out of each integral, then group the copies by feature.
  simp only [share_integral]
  exact conserve s o (fun i _ => ho i) (fun i => (u i).integral (f i) a b)

end CrossMath.Sharing
