import Discovery.Bounds

/-! Linearization with an explicit radius. The ambient vertex type need
not be finite. Only the law's support set and the edge list are finite. -/
noncomputable section
namespace Discovery.Entropy
open Finset Real GK GK.EntropyMixing

variable {V E : Type*} [Fintype E] {s : Finset V} {p : V → ℝ}
    {w : E → ℝ} {δ C : ℝ}

def mean (s : Finset V) (p h : V → ℝ) := ∑ i ∈ s, p i*h i

def variance (s : Finset V) (p h : V → ℝ) :=
  ∑ i ∈ s, p i * (h i-mean s p h)^2

theorem variance_nonneg (hp : ∀ i ∈ s, 0 ≤ p i) (h : V → ℝ) : 0 ≤ variance s p h :=
  sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)

/-- A density that is affine in the prescribed potential throughout the finite
experiment. It achieves simultaneous entropy and dissipation error bounds. -/
theorem finite_probe (a b : E → V) (hw : ∀ e, 0 ≤ w e)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    (h : V → ℝ) (hd : 0 < δ) (hd' : δ < 1) :
    ∃ (t : ℝ) (u : V → Pos), 0 < t ∧ Normalized s p u ∧
      (∀ i ∈ s, (u i).val = 1+t*(h i-mean s p h)) ∧
      (∀ i, |(u i).val-1| ≤ δ) ∧
      t^2 * variance s p h ≤ 2*(1+δ)*entropy s p u ∧
      (1-δ)*prod a b w u ≤ t^2*energy a b w h := by
  classical
  have ne : s.Nonempty := by
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad,sum_empty] at hs
    exact zero_ne_one hs
  let S := s ∪ (univ.image a ∪ univ.image b)
  have sub : s ⊆ S := subset_union_left
  let f := fun i => h i - mean s p h
  obtain ⟨k,_,km⟩ := S.exists_max_image (fun i => |f i|) (ne.mono sub)
  let t := δ/(|f k|+1)
  have den : 0 < |f k|+1 := by positivity
  have tp : 0 < t := div_pos hd den
  have sm (i : V) (hi : i ∈ S) : |t*f i| ≤ δ := by
    rw [abs_mul,abs_of_pos tp]
    calc
      _ ≤ t*(|f k|+1) := mul_le_mul_of_nonneg_left
        ((km i hi).trans (le_add_of_nonneg_right zero_le_one)) tp.le
      _ = δ := div_mul_cancel₀ _ den.ne'
  let u : V → Pos := fun i => ⟨if i ∈ S then 1+t*f i else 1,by
    split
    · rename_i hi
      linarith [(abs_le.mp (sm i hi)).1]
    · exact one_pos⟩
  have ui (i : V) (hi : i ∈ S) : (u i).val = 1+t*(h i-mean s p h) := by
    simp only [u,if_pos hi,f]
  have small (i : V) : |(u i).val-1| ≤ δ := by
    by_cases hi : i ∈ S
    · rw [ui i hi,add_sub_cancel_left]
      exact sm i hi
    · simpa [u,hi] using hd.le
  have mass : (∑ i ∈ s, p i * (u i).val) = 1 := by
    calc
      _ = ∑ i ∈ s, (p i + t*(p i*h i - p i*mean s p h)) := by
        refine sum_congr rfl fun i hi => ?_
        rw [ui i (sub hi)]
        ring
      _ = 1 := by
        rw [sum_add_distrib,← mul_sum,sum_sub_distrib,← sum_mul,hs,one_mul]
        unfold mean
        ring
  have norm : Normalized s p u := ⟨hp,hs,mass⟩
  refine ⟨t,u,tp,norm,fun i hi => ui i (sub hi),small,?_,?_⟩
  · have el := entropy_lower norm (show 1 ≤ 1+δ by linarith)
      (fun i _ => by linarith [(abs_le.mp (small i)).2])
    refine le_trans (le_of_eq ?_) el
    unfold variance
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [ui i (sub hi)]
    ring
  · refine (prod_upper a b hw (u := u) (sub_pos.mpr hd')
      (fun i => by linarith [(abs_le.mp (small i)).1])).trans_eq ?_
    unfold energy
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    have ai : a e ∈ S := mem_union_right _ (mem_union_left _ (mem_image_of_mem a (mem_univ e)))
    have bi : b e ∈ S := mem_union_right _ (mem_union_right _ (mem_image_of_mem b (mem_univ e)))
    simp only [ui _ ai,ui _ bi]
    ring

theorem close_order_small {ρ x y : ℝ} (hr : 0 < ρ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ d : ℝ, 0 < d → d < 1 → d ≤ ρ → (1-d)*x ≤ (1+d)*y) : x ≤ y := by
  apply close_order hx hy
  intro d hd lt
  have le := min_le_left d ρ
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left le 1) hx).trans
    ((h _ (lt_min hd hr) (le.trans_lt lt) (min_le_right d ρ)).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right le 1) hy))

/-- Local variance inequality for any fixed probability law. -/
theorem variance_local {ρ : ℝ} (hρ : 0 < ρ) (a b : E → V) (hw : ∀ e, 0 ≤ w e) (hc : 0 ≤ C)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    (H : ∀ u, Normalized s p u → (∀ i, |(u i).val-1| ≤ ρ) → 8 * entropy s p u ≤ C * prod a b w u)
    (h : V → ℝ) : 4 * variance s p h ≤ C * energy a b w h := by
  apply close_order_small hρ (mul_nonneg (by norm_num) (variance_nonneg hp h))
    (mul_nonneg hc (energy_nonneg a b hw h))
  intro δ hd hd' small
  obtain ⟨t,u,tp,norm,_,bound,el,pu⟩ := finite_probe a b hw hp hs h hd hd'
  have L := sub_pos.mpr hd'
  have U : 0 < 1+δ := by positivity
  apply le_of_mul_le_mul_left _ (pow_pos tp 2)
  linarith only [mul_le_mul_of_nonneg_left el (show 0 ≤ 4*(1-δ) by positivity),
    mul_le_mul_of_nonneg_left (H u norm (fun k => (bound k).trans small)) (mul_pos L U).le,
    mul_le_mul_of_nonneg_left pu (mul_nonneg hc U.le)]

/-- Necessary variance inequality for any fixed probability law. -/
theorem variance_necessary (a b : E → V) (hw : ∀ e, 0 ≤ w e) (hc : 0 ≤ C)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    (H : ∀ u, Normalized s p u → 8 * entropy s p u ≤ C * prod a b w u)
    (h : V → ℝ) : 4 * variance s p h ≤ C * energy a b w h := by
  exact variance_local one_pos a b hw hc hp hs (fun u m _ => H u m) h
end Discovery.Entropy
