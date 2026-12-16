import Discovery.Edges

/-! Sharpness of 12 over vertex laws at every level. This includes
full-support laws and arbitrarily small deviations from equilibrium. -/
noncomputable section
namespace Discovery.Gasket
open GK GK.Gasket GK.EntropyMixing
open Discovery.Entropy (Quotients StrictInf Near)

def rates (n : ℕ) (test : Data → (Vertex → Pos) → Prop) : Set ℝ :=
  Quotients (X := Data × (Vertex → Pos))
    (fun x => Normalized (graphVertices n) x.1 x.2 ∧ test x.1 x.2)
    (fun x => entropy (graphVertices n) x.1 x.2) (fun x => dissipation x.2 n)

/-- Even a local certificate for full-support laws cannot improve 2/3. -/
theorem necessary (n : ℕ) {ρ C : ℝ} (hr : 0 < ρ) (hc : 0 ≤ C)
    (H : ∀ (p : Data) (u : Vertex → Pos), (∀ k ∈ graphVertices n, 0 < p k) →
      Normalized (graphVertices n) p u → Near ρ u →
      8*entropy (graphVertices n) p u ≤ C*dissipation u n) : 2/3 ≤ C := by
  apply (diameter_exact n C).mp
  intro f i j hi hj
  have eg : 0 ≤ graphEnergy f n := cost_pos f n .root
  have y := mul_nonneg hc eg
  apply Discovery.Entropy.close_order (sq_nonneg _) y
  intro δ hd hd'
  obtain ⟨p,hp,hs,v⟩ := Discovery.Entropy.spread_on
    (mem_graphVertices.mpr hi) (mem_graphVertices.mpr hj) hd hd'
  have l := Discovery.Entropy.variance_local hr (src n) (dst n) (weight_nonneg n) hc
    (fun k _ => (hp k).le) hs
    (fun u norm small => by rw [prod_eq]; exact H p u (fun k _ => hp k) norm small) f
  rw [energy_eq] at l
  exact ((v f).trans l).trans (le_mul_of_one_le_left y (by linarith))

theorem sharp_rate (n : ℕ) {ρ : ℝ} {test : Data → (Vertex → Pos) → Prop}
    (hr : 0 < ρ) (incl : ∀ p u, (∀ i ∈ graphVertices n, 0 < p i) → Near ρ u → test p u) :
    StrictInf (rates n test) 12 := by
  unfold rates
  rw [show (12:ℝ) = 8/(2/3) by norm_num]
  refine Discovery.Entropy.rate_lemma (by norm_num) ?_ ?_ ?_
  · intro x
    rw [← prod_eq]
    exact Discovery.Entropy.prod_nonneg _ _ (weight_nonneg n) _
  · intro x hx pos
    obtain ⟨l,e⟩ := entropy_twelve hx.1 (fun _ h => mem_graphVertices.mp h)
    have t := l.lt_of_ne (fun h => pos.ne' (e h))
    linarith only [t]
  · intro c hc H
    exact necessary n hr hc (fun p u hp norm small =>
      H (p,u) ⟨norm,incl p u hp small⟩)

theorem infimum (n : ℕ) : sInf (rates n (fun _ _ => True)) = 12 :=
  (sharp_rate n one_pos (fun _ _ _ _ => trivial)).infimum

theorem local_infimum (n : ℕ) {ρ : ℝ} (hr : 0 < ρ) :
    sInf (rates n (fun p u => (∀ i ∈ graphVertices n, 0 < p i) ∧ Near ρ u)) = 12 :=
  (sharp_rate n hr (fun _ _ pos near => ⟨pos,near⟩)).infimum

/-- There is a counterexample to every larger rate at every level, in
every positive-radius neighborhood, using strictly positive vertex weights. -/
theorem counterexample (n : ℕ) {ρ k : ℝ} (hr : 0 < ρ) (hk : 12 < k) :
    ∃ (p : Data) (u : Vertex → Pos), Normalized (graphVertices n) p u ∧
      (∀ i ∈ graphVertices n, 0 < p i) ∧ Near ρ u ∧ 0 < entropy (graphVertices n) p u ∧
      dissipation u n < k*entropy (graphVertices n) p u := by
  have H := sharp_rate n (test := fun p u => (∀ i ∈ graphVertices n, 0 < p i) ∧ Near ρ u)
    hr (fun _ _ pos near => ⟨pos,near⟩)
  obtain ⟨_,⟨x,⟨norm,hp,near⟩,pos,rfl⟩,lt⟩ := H.approach k hk
  exact ⟨x.1,x.2,norm,hp,near,pos,(div_lt_iff₀ pos).mp lt⟩
end Discovery.Gasket
