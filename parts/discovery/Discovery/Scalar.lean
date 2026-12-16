import Discovery.Binary

/-! A sharp entropy estimate on finite probability spaces. The secant of
x log x reduces the whole problem to the binary inequality. -/
noncomputable section
namespace Discovery.Entropy
open Finset Real GK GK.EntropyMixing

variable {V : Type*} {s : Finset V} {p f : V → ℝ}

def gap (s : Finset V) (p f : V → ℝ) : ℝ :=
  (∑ i ∈ s, p i * phi (f i)) - phi (∑ i ∈ s, p i * f i)

/-- Squared oscillation of square roots, in strictly separated endpoint form. -/
theorem gap_lt (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hf : ∀ i ∈ s, a^2 ≤ f i ∧ f i ≤ b^2) :
    2 * gap s p f < (b-a)^2 := by
  have d : 0 < b^2-a^2 := by nlinarith
  let r (i : V) := (f i-a^2)/(b^2-a^2)
  let q (i : V) := (b^2-f i)/(b^2-a^2)
  have hr (i : V) (hi : i ∈ s) : 0 ≤ r i :=
    div_nonneg (sub_nonneg.mpr (hf i hi).1) d.le
  have hq (i : V) (hi : i ∈ s) : 0 ≤ q i :=
    div_nonneg (sub_nonneg.mpr (hf i hi).2) d.le
  have one (i : V) : r i + q i = 1 := by
    unfold r q
    rw [← add_div,div_eq_iff d.ne']
    ring
  have m (i : V) : r i*b^2+q i*a^2 = f i := by
    unfold r q
    field_simp
    ring
  have major (i : V) (hi : i ∈ s) : phi (f i) ≤ r i*phi (b^2)+q i*phi (a^2) := by
    have k := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (sq_nonneg b))
      (Set.mem_Ici.mpr (sq_nonneg a)) (hr i hi) (hq i hi) (one i)
    simp only [smul_eq_mul,m] at k
    exact k
  let P := ∑ i ∈ s, p i*r i
  let Q := ∑ i ∈ s, p i*q i
  have p0 : 0 ≤ P := sum_nonneg fun i hi => mul_nonneg (hp i hi) (hr i hi)
  have q0 : 0 ≤ Q := sum_nonneg fun i hi => mul_nonneg (hp i hi) (hq i hi)
  have prob : P+Q = 1 := by
    unfold P Q
    rw [← sum_add_distrib,← hs]
    exact sum_congr rfl fun i _ => by rw [← mul_add,one,mul_one]
  have avg : P*b^2+Q*a^2 = ∑ i ∈ s, p i*f i := by
    unfold P Q
    rw [sum_mul,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [mul_assoc,mul_assoc,← mul_add,m]
  have chord : (∑ i ∈ s, p i*phi (f i)) ≤ P*phi (b^2)+Q*phi (a^2) := by
    unfold P Q
    rw [sum_mul,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [mul_assoc,mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left (major i hi) (hp i hi)
  have bnd := binary_strict p0 q0 prob ha hab
  rw [avg] at bnd
  unfold gap
  linarith only [bnd,chord]

/-- Unnormalized scalar inequality with its equality case. -/
theorem gap_control (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    (hf : ∀ i ∈ s, 0 < f i) {A : ℝ}
    (osc : ∀ i ∈ s, ∀ j ∈ s, (√(f i) - √(f j))^2 ≤ A) :
    2 * gap s p f ≤ A ∧ (2 * gap s p f = A → A = 0) := by
  have ne : s.Nonempty := by
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad,sum_empty] at hs
    exact zero_ne_one hs
  obtain ⟨l,hl,mn⟩ := s.exists_min_image f ne
  obtain ⟨h,hh,mx⟩ := s.exists_max_image f ne
  rcases (mn h hh).eq_or_lt with eq|lt
  · have e (i : V) (hi : i ∈ s) : f i = f l := le_antisymm ((mx i hi).trans_eq eq.symm) (mn i hi)
    have const (g : ℝ → ℝ) : (∑ i ∈ s, p i*g (f i)) = g (f l) := by
      calc
        _ = ∑ i ∈ s, p i*g (f l) := sum_congr rfl fun i hi => by rw [e i hi]
        _ = _ := by rw [← sum_mul,hs,one_mul]
    have z : gap s p f = 0 := by
      unfold gap
      rw [const phi,const (fun t => t),sub_self]
    have a := osc l hl l hl
    rw [z]
    simp at a
    exact ⟨by simpa using a, by intro H; linarith⟩
  · have u := gap_lt (f := f) hp hs (sqrt_pos.mpr (hf l hl))
      (sqrt_lt_sqrt (hf l hl).le lt) (fun i hi => by
        rw [sq_sqrt (hf l hl).le,sq_sqrt (hf h hh).le]
        exact ⟨mn i hi,mx i hi⟩)
    have r := u.trans_le (osc h hh l hl)
    exact ⟨r.le,fun e => (r.ne e).elim⟩

theorem entropy_control {u : V → Pos} (h : Normalized s p u) {A : ℝ}
    (osc : ∀ i ∈ s, ∀ j ∈ s, (√(u i).val - √(u j).val)^2 ≤ A) :
    2 * entropy s p u ≤ A ∧ (2 * entropy s p u = A → A = 0) := by
  have t := gap_control (f := fun i => (u i).val) h.nonneg h.prob
    (fun i _ => (u i).property) osc
  simpa only [gap,phi,h.mass,log_one,mul_zero,sub_zero,entropy] using t

theorem entropy_le_half_osc {u : V → Pos} (h : Normalized s p u) {A : ℝ}
    (osc : ∀ i ∈ s, ∀ j ∈ s, (√(u i).val - √(u j).val)^2 ≤ A) :
    2 * entropy s p u ≤ A := (entropy_control h osc).1
end Discovery.Entropy
