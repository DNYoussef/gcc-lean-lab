import Discovery.Pair

/-! The positive-law restriction costs nothing in the sharp constant. -/
noncomputable section
namespace Discovery.Entropy
open Finset Real GK GK.EntropyMixing
variable {V E : Type*} [Fintype V] [Fintype E] {a b : E → V} {w : E → ℝ}
  {i j : V} {p : V → ℝ} {u : V → Pos} {C : ℝ}

def Controls (a b : E → V) (w : E → ℝ) (C : ℝ) : Prop :=
  ∀ (h : V → ℝ) (i j : V), (h i-h j)^2 ≤ C*energy a b w h

omit [Fintype V] in
/-- Add uniform background of total mass δ to a pair, retaining a lower
variance estimate valid even when the center shifts. -/
theorem spread_on {s : Finset V} {i j : V} (hi : i ∈ s) (hj : j ∈ s) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    ∃ p : V → ℝ, (∀ k, 0 < p k) ∧ (∑ k ∈ s, p k = 1) ∧
      ∀ h : V → ℝ, (1-δ)*(h i-h j)^2 ≤ 4*variance s p h := by
  classical
  let n := (s.card : ℝ)
  have np : 0 < n := by
    unfold n
    exact_mod_cast (card_pos.mpr (show s.Nonempty from ⟨i,hi⟩))
  let r := (1-δ)/2
  have rp : 0 < r := half_pos (sub_pos.mpr hd')
  let p := fun k : V => δ/n + (if i=k then r else 0) + (if j=k then r else 0)
  have pos (k : V) : 0 < p k := by
    unfold p
    split_ifs <;> positivity
  have eval (f : V → ℝ) : (∑ k ∈ s, p k * f k) = δ/n * (∑ k ∈ s, f k) + r*f i + r*f j := by
    simp only [p,add_mul,ite_mul,zero_mul,sum_add_distrib,← mul_sum,Finset.sum_ite_eq,if_pos hi,if_pos hj]
  have one := eval (fun _ => 1)
  have pr : ∑ k ∈ s, p k = 1 := by
    simp only [mul_one,sum_const,nsmul_eq_mul] at one
    change (∑ k ∈ s, p k) = δ/n * n + r+r at one
    rw [one,div_mul_cancel₀ _ np.ne']
    unfold r
    ring
  refine ⟨p,pos,pr,fun h => ?_⟩
  unfold variance
  rw [eval]
  have back := mul_nonneg (div_pos hd np).le (sum_nonneg (s := s)
    (f := fun k => (h k - mean s p h)^2) (fun _ _ => sq_nonneg _))
  have v := mul_nonneg (sub_nonneg.mpr hd'.le)
    (sq_nonneg (h i+h j-2*mean s p h))
  unfold r
  linarith only [back,v]

theorem spread (i j : V) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    ∃ p : V → ℝ, (∀ k, 0 < p k) ∧ (∑ k, p k = 1) ∧
      ∀ h : V → ℝ, (1-δ)*(h i-h j)^2 ≤ 4*variance univ p h :=
  spread_on (mem_univ i) (mem_univ j) hd hd'

theorem uniform_upper (hw : ∀ e, 0 ≤ w e) (hc : 0 ≤ C)
    (r : Controls a b w C) (h : Normalized univ p u) :
    8*entropy univ p u ≤ C*prod a b w u ∧
      (8*entropy univ p u = C*prod a b w u → entropy univ p u = 0) :=
  network hw hc h (fun f k _ l _ => r f k l)

/-- Quantifying over full-support vertex weights suffices for the converse. -/
theorem positive_iff (a b : E → V) (hw : ∀ e, 0 ≤ w e) (hc : 0 ≤ C) :
    (∀ (p : V → ℝ) (u : V → Pos), (∀ k, 0 < p k) → Normalized univ p u →
      8*entropy univ p u ≤ C*prod a b w u) ↔ Controls a b w C := by
  constructor
  · intro H h i j
    have y := mul_nonneg hc (energy_nonneg a b hw h)
    apply close_order (sq_nonneg _) y
    intro δ hd hd'
    obtain ⟨p,hp,hs,v⟩ := spread i j hd hd'
    have bound := variance_necessary a b hw hc (fun k _ => (hp k).le) hs
      (fun u norm => H p u hp norm) h
    exact ((v h).trans bound).trans (le_mul_of_one_le_left y (by linarith))
  · exact fun r _ _ _ h => (uniform_upper hw hc r h).1

theorem uniform_iff (a b : E → V) (hw : ∀ e, 0 ≤ w e) (hc : 0 ≤ C) :
    (∀ (p : V → ℝ) (u : V → Pos), Normalized univ p u →
      8*entropy univ p u ≤ C*prod a b w u) ↔ Controls a b w C := by
  constructor
  · intro H
    exact (positive_iff a b hw hc).mp (fun p u _ h => H p u h)
  · exact fun r _ _ h => (uniform_upper hw hc r h).1

/-- Resolved first sharp entropy target, stated in the original notation. -/
theorem sharp_entropy (a b : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (C : ℝ) (hc : 0 ≤ C) :
    (∀ (p : V → ℝ) (u : V → Pos), Normalized Finset.univ p u →
      8 * entropy Finset.univ p u ≤ C * ∑ e, w e *
        ((u (a e)).val - (u (b e)).val) *
        (Real.log (u (a e)).val - Real.log (u (b e)).val)) ↔
    ∀ (h : V → ℝ) (i j : V), (h i - h j)^2 ≤
      C * ∑ e, w e * (h (a e) - h (b e))^2 :=
  uniform_iff a b hw hc

end Discovery.Entropy

namespace Discovery.Entropy
open Real GK
/-- Resolved two-site target. The ambient vertex type may be infinite. -/
theorem sharp_pair {V E : Type*} [Fintype E] (i j : V) (hi : i ≠ j)
    (a b : E → V) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (C : ℝ) (hc : 0 ≤ C) :
    (∀ u : V → Pos, (u i).val + (u j).val = 2 →
      4 * ((u i).val * Real.log (u i).val +
           (u j).val * Real.log (u j).val) ≤
        C * ∑ e, w e * ((u (a e)).val - (u (b e)).val) *
          (Real.log (u (a e)).val - Real.log (u (b e)).val)) ↔
    ∀ h : V → ℝ, (h i-h j)^2 ≤
      C * ∑ e, w e * (h (a e)-h (b e))^2 := by
  refine Iff.trans ?_ (pair_equiv (a := a) (b := b) hw hc hi)
  have val (u : V → Pos) : 8*pairEntropy i j u =
      4 * ((u i).val*log (u i).val + (u j).val*log (u j).val) := by
    unfold pairEntropy phi
    ring
  simp only [val,prod]
end Discovery.Entropy
