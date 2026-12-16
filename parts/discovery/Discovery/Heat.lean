import Discovery.Diameter
import Discovery.Scalar

/-! Gasket dissipation and heat flow. The rescaling and integrating-factor
steps follow GKResearchLab/EntropyMixing.lean, now with exact geometry. -/
noncomputable section
namespace Discovery.Gasket
open Finset Real GK GK.Gasket GK.EntropyMixing

theorem dirichlet_diameter (R : ℝ) :
    (∀ u : Data, FiniteEnergy u → ∀ v z : Vertex,
      (u v-u z)^2 ≤ R*dirichlet u) ↔ 2/3 ≤ R := by
  constructor
  · intro h
    have e : IsHarmonic extremal := extension_harmonic _
    have g := h extremal e.finite (.outer .a) (.outer .b)
    have t : dirichlet extremal = 6 :=
      e.dirichlet_eq.trans ((e.energy_constant 0).symm.trans (extremal_energy 0))
    rw [t] at g
    change ((1:ℝ)- -1)^2 ≤ R*6 at g
    linarith
  · intro h u hu i j
    have pe : 0 ≤ dirichlet u := (cost_pos u 0 .root).trans (hu.le 0)
    exact (limit_osc hu i j).trans (mul_le_mul_of_nonneg_right h pe)

/-- Includes zero vertex weights, arbitrary finite supports in level n,
and all positive densities normalized on that support. -/
theorem entropy_twelve {s : Finset Vertex} {p : Data} {u : Vertex → Pos}
    (h : Normalized s p u) {n : ℕ} (hs : ∀ i ∈ s, birth i ≤ n) :
    12*entropy s p u ≤ dissipation u n ∧
      (12*entropy s p u = dissipation u n → entropy s p u = 0) := by
  obtain ⟨he,hz⟩ := Discovery.Entropy.entropy_control h fun i hi j hj =>
    sharp_osc (fun v => √(u v).val) n (hs i hi) (hs j hj)
  have d := gasket_dissipation u n
  constructor
  · linarith only [he,d]
  intro t
  have r := hz (by linarith only [he,d,t])
  linarith only [he,d,t,r]

theorem decay_support {s : Finset Vertex} {p : Data} {u : ℝ → Vertex → Pos}
    {n : ℕ} (hs : ∀ i ∈ s, birth i ≤ n) {a b : ℝ} (hab : a ≤ b)
    (hm : ∀ t ∈ Set.Icc a b, Normalized s p (u t))
    (heat : ∀ t ∈ Set.Icc a b, ∃ v, HeatAt s p u v n t) :
    entropy s p (u b) ≤ exp (-12 * (b-a)) * entropy s p (u a) := by
  let H := fun t => entropy s p (u t)
  let F := fun t => exp (12 * t) * H t
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt F (exp (12 * t) * (12 * H t - dissipation (u t) n)) t := by
    obtain ⟨v,hv⟩ := heat t ht
    apply ((((hasDerivAt_id' t).const_mul 12).exp).mul hv.entropy_deriv).congr_deriv
    dsimp [H]
    ring
  have hmono : AntitoneOn F (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (sub_nonpos.mpr (entropy_twelve (hm t (interior_subset ht)) hs).1)
  have he := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  apply le_of_mul_le_mul_left _ (exp_pos (12 * b))
  rw [← mul_assoc, ← exp_add, show 12*b + -12*(b-a) = 12*a by ring]
  exact he

theorem decay_twelve {p : Data} {u : ℝ → Vertex → Pos}
    {n : ℕ} {a b : ℝ} (hab : a ≤ b) (ha : Normalized (graphVertices n) p (u a))
    (heat : ∀ t ∈ Set.Icc a b, ∃ v, HeatAt (graphVertices n) p u v n t) :
    entropy (graphVertices n) p (u b) ≤
      exp (-12 * (b-a)) * entropy (graphVertices n) p (u a) :=
  decay_support (fun _ hi => mem_graphVertices.mp hi) hab (mass_conservation ha heat) heat

theorem variation_twelve {p : Data} {u : ℝ → Vertex → Pos}
    {n : ℕ} {a b : ℝ} (hab : a ≤ b) (ha : Normalized (graphVertices n) p (u a))
    (heat : ∀ t ∈ Set.Icc a b, ∃ v, HeatAt (graphVertices n) p u v n t) :
    (variation (graphVertices n) p (u b))^2 ≤
      exp (-12 * (b-a)) * entropy (graphVertices n) p (u a) :=
  (variation_sq_le (mass_conservation ha heat b (Set.right_mem_Icc.mpr hab))).trans
    (decay_twelve hab ha heat)

/-- In the physical clock the rate is 2/5^n. -/
theorem physical_decay {p : Data} {u : ℝ → Vertex → Pos}
    {n : ℕ} {a b : ℝ} (hab : a ≤ b) (ha : Normalized (graphVertices n) p (u a))
    (heat : ∀ t ∈ Set.Icc a b, ∃ v, PhysicalAt p u v n t) :
    let bound := exp (-(2*(b-a))/5^n) * entropy (graphVertices n) p (u a)
    entropy (graphVertices n) p (u b) ≤ bound ∧
    (variation (graphVertices n) p (u b))^2 ≤ bound := by
  let k : ℝ := 6*5^n
  have hk : 0 < k := by unfold k; positivity
  let U := fun r => u (k*r)
  have hid (x : ℝ) : U (x/k) = u x := by unfold U; rw [mul_div_cancel₀ _ hk.ne']
  have h' : ∀ t ∈ Set.Icc (a/k) (b/k), ∃ v, HeatAt (graphVertices n) p U v n t := by
    intro t ht
    obtain ⟨v,hv⟩ := heat (k*t) ⟨(div_le_iff₀' hk).mp ht.1, (le_div_iff₀' hk).mp ht.2⟩
    exact ⟨_, hv.rescale⟩
  have hab' := div_le_div_of_nonneg_right hab hk.le
  have ha' : Normalized (graphVertices n) p (U (a/k)) := by rw [hid]; exact ha
  have he := decay_twelve hab' ha' h'
  have ht := variation_twelve hab' ha' h'
  have hrate : -(12:ℝ) * (b/k-a/k) = -(2*(b-a))/5^n := by
    unfold k
    field_simp
    ring
  rw [hrate,hid,hid] at he ht
  exact ⟨he,ht⟩

end Discovery.Gasket
