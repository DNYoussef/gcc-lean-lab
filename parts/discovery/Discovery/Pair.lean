import Discovery.Probes

/-! Resistance of a single pair is exactly the optimal constant for its
half-half experiment. All other vertices remain in the energy. -/
noncomputable section
namespace Discovery.Entropy
open Finset Real GK GK.EntropyMixing
variable {V E : Type*} [Fintype E] {a b : E → V} {w : E → ℝ}
  {s : Finset V} {i j : V} {p : V → ℝ} {u : V → Pos} {C : ℝ}

/-- The uniform implication on any prescribed set. Equality forces zero entropy. -/
theorem network (hw : ∀ e, 0 ≤ w e) (hc : 0 ≤ C) (h : Normalized s p u)
    (hres : ∀ f : V → ℝ, ∀ k ∈ s, ∀ l ∈ s, (f k-f l)^2 ≤ C*energy a b w f) :
    8 * entropy s p u ≤ C * prod a b w u ∧
    (8 * entropy s p u = C * prod a b w u → entropy s p u = 0) := by
  let f := fun k => √(u k).val
  obtain ⟨L,Q⟩ := entropy_control h (hres f)
  have g := mul_le_mul_of_nonneg_left (sqrt_bound a b hw u) hc
  change C * (4 * energy a b w f) ≤ _ at g
  constructor
  · linarith only [L,g]
  intro e
  have t : 2*entropy s p u = C*energy a b w f := by linarith only [L,g,e]
  linarith only [t,Q t]

def pairEntropy (i j : V) (u : V → Pos) := (phi (u i).val+phi (u j).val)/2

def PairControl (a b : E → V) (w : E → ℝ) (i j : V) (C : ℝ) : Prop :=
  ∀ h : V → ℝ, (h i-h j)^2 ≤ C*energy a b w h

section WeightedPair
variable [DecidableEq V]
private theorem half_prob (ne : i ≠ j) :
    (∑ _k ∈ ({i,j} : Finset V), (1/2:ℝ)) = 1 := by
  rw [sum_insert (by simpa using ne),sum_singleton]
  norm_num

private theorem half_normal (ne : i ≠ j) (hm : (u i).val + (u j).val = 2) :
    Normalized {i,j} (fun _ => 1/2) u := by
  refine ⟨fun _ _ => by norm_num,half_prob ne,?_⟩
  rw [sum_insert (by simpa using ne),sum_singleton]
  linarith

private theorem half_eval (ne : i ≠ j) (v : V → Pos) :
    entropy {i,j} (fun _ => 1/2) v = pairEntropy i j v := by
  unfold entropy pairEntropy phi
  rw [sum_insert (by simpa using ne),sum_singleton]
  ring

private theorem half_variance (ne : i ≠ j) (h : V → ℝ) :
    4*variance {i,j} (fun _ => 1/2) h = (h i-h j)^2 := by
  simp only [variance,mean,sum_insert (show i ∉ ({j} : Finset V) by simpa using ne),sum_singleton]
  ring
end WeightedPair

theorem pair_upper (hw : ∀ e, 0 ≤ w e) (hc : 0 ≤ C) (ne : i ≠ j)
    (ctrl : PairControl a b w i j C) (hm : (u i).val + (u j).val = 2) :
    8 * pairEntropy i j u ≤ C * prod a b w u ∧
      (8 * pairEntropy i j u = C * prod a b w u → pairEntropy i j u = 0) := by
  classical
  rw [← half_eval ne]
  apply network hw hc (half_normal ne hm)
  intro f k hk l hl
  have r := ctrl f
  have z := mul_nonneg hc (energy_nonneg a b hw f)
  simp only [mem_insert,mem_singleton] at hk hl
  rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;> linarith

theorem pair_equiv (hw : ∀ e, 0 ≤ w e) (hc : 0 ≤ C) (ne : i ≠ j) :
    (∀ u : V → Pos, (u i).val+(u j).val=2 →
      8*pairEntropy i j u ≤ C*prod a b w u) ↔ PairControl a b w i j C := by
  classical
  constructor
  · intro H h
    rw [← half_variance ne]
    apply variance_necessary a b hw hc (fun _ _ => by norm_num) (half_prob ne)
    intro u m
    have he := m.mass
    rw [sum_insert (by simpa using ne),sum_singleton] at he
    rw [half_eval ne]
    exact H u (by linarith)
  · exact fun ctrl _ m => (pair_upper hw hc ne ctrl m).1

/-- A two-site experiment of contrast at most δ with an explicit error factor.
The potential h may be any test, even when the extremal resistance is unknown. -/
theorem pair_probe (a b : E → V) (hw : ∀ e, 0 ≤ w e) (ne : i ≠ j)
    (h : V → ℝ) (diff : h i ≠ h j) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    ∃ u : V → Pos, (u i).val+(u j).val=2 ∧ (∀ k, |(u k).val-1| ≤ δ) ∧
      0 < pairEntropy i j u ∧
      (1-δ)*(h i-h j)^2 * prod a b w u ≤
        8*(1+δ)*energy a b w h * pairEntropy i j u := by
  classical
  obtain ⟨t,u,tp,norm,_,small,lo,hi⟩ :=
    finite_probe a b hw (fun _ _ => by norm_num) (half_prob ne) h hd hd'
  have sum := norm.mass
  rw [sum_insert (by simpa using ne),sum_singleton] at sum
  rw [half_eval ne] at lo
  have v := half_variance ne h
  have l : t^2 * (h i-h j)^2 ≤ 8*(1+δ)*pairEntropy i j u := by
    rw [← v]
    linarith only [lo]
  have pp : 0 < pairEntropy i j u := pos_of_mul_pos_right
    (lt_of_lt_of_le (mul_pos (pow_pos tp _) (sq_pos_of_ne_zero (sub_ne_zero.mpr diff))) l)
    (by positivity)
  refine ⟨u,by linarith,small,pp,?_⟩
  apply le_of_mul_le_mul_left _ (pow_pos tp 2)
  linarith only [mul_le_mul_of_nonneg_right l
    (mul_nonneg (sub_nonneg.mpr hd'.le) (prod_nonneg a b hw u)),
    mul_le_mul_of_nonneg_left hi (show 0 ≤ 8*(1+δ)*pairEntropy i j u by positivity)]
end Discovery.Entropy
