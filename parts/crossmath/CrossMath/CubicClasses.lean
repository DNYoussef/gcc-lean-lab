import CrossMath.Forms

/-!
# Uniqueness in the real binary cubic classification

We distinguish the five possibilities by the zero function, translation
periods, singular vectors detected by odd differences, and finally the
zero-line obstruction to interchanging the two signs.
-/
namespace CrossMath.Thom

theorem Equivalent.symm {F G : Plane → ℝ} (h : Equivalent F G) : Equivalent G F := by
  obtain ⟨e, k, hk, he⟩ := h
  refine ⟨e.symm, k⁻¹, inv_ne_zero hk, fun p => ?_⟩
  rw [← e.apply_symm_apply p, e.symm_apply_apply, he, inv_mul_cancel_left₀ hk]

private def Period (F : Plane → ℝ) : Prop :=
  ∃ p : Plane, p ≠ 0 ∧ ∀ q, F (q+p) = F q

private def Singular (F : Plane → ℝ) : Prop :=
  ∃ p : Plane, p ≠ 0 ∧ ∀ q, F (p+q) - F (p-q) = 2*F q

private theorem zero_transport {F G : Plane → ℝ} (h : Equivalent F G)
    (hg : ∀ p, G p = 0) (p : Plane) : F p = 0 := by
  obtain ⟨e,k,_,he⟩ := h
  obtain ⟨q, rfl⟩ := e.surjective p
  rw [he, hg, mul_zero]

private theorem period_transport {F G : Plane → ℝ} (h : Equivalent F G)
    (hg : Period G) : Period F := by
  obtain ⟨e,k,_,he⟩ := h
  obtain ⟨p,hp,ht⟩ := hg
  refine ⟨e p, (map_ne_zero_iff e e.injective).mpr hp, fun w => ?_⟩
  obtain ⟨q, rfl⟩ := e.surjective w
  rw [← map_add, he, ht, he]

private theorem singular_transport {F G : Plane → ℝ} (h : Equivalent F G)
    (hg : Singular G) : Singular F := by
  obtain ⟨e,k,_,he⟩ := h
  obtain ⟨p,hp,ht⟩ := hg
  refine ⟨e p, (map_ne_zero_iff e e.injective).mpr hp, fun w => ?_⟩
  obtain ⟨q, rfl⟩ := e.surjective w
  rw [← map_add, ← map_sub, he, he, he, ← mul_sub, ht]
  ring

private theorem singular_of_period {F : Plane → ℝ} (hp : Period F)
    (ho : ∀ p, F (-p) = -F p) : Singular F := by
  obtain ⟨p,hp,ht⟩ := hp
  refine ⟨p,hp,fun q => ?_⟩
  rw [sub_eq_add_neg p q, add_comm p q, add_comm p (-q), ht, ht, ho]
  ring

private theorem d4_regular (s : ℝ) (hs : s ≠ 0) :
    ¬ Singular (fun p => p.1^3 + s*p.1*p.2^2) := by
  rintro ⟨⟨x,y⟩, hp, ht⟩
  have ha := ht (1,0)
  have hb := ht (0,1)
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at ha hb
  have hxy : x*y = 0 := by
    apply (mul_eq_zero.mp (show s*(x*y)=0 by linarith)).resolve_left hs
  apply hp
  rcases mul_eq_zero.mp hxy with h | h
  · subst x
    have hy : y^2 = 0 := (mul_eq_zero.mp (show s*y^2=0 by linarith)).resolve_left hs
    have : y = 0 := by nlinarith
    rw [this]; rfl
  · subst y
    have : x = 0 := by nlinarith
    rw [this]; rfl

private theorem hyper_regular : ¬ Singular hyperbolic := by
  simpa only [one_mul, hyperbolic] using d4_regular 1 one_ne_zero

private theorem ell_regular : ¬ Singular elliptic := by
  simpa only [neg_one_mul, one_mul, neg_mul, ← sub_eq_add_neg, elliptic] using
    d4_regular (-1) (by norm_num)

private theorem repeated_no_period : ¬ Period CubicType.repeated.value := by
  rintro ⟨⟨x,y⟩, hp, ht⟩
  have h₀ := ht (0,0)
  have h₁ := ht (1,0)
  have h₂ := ht (0,1)
  simp only [CubicType.value, Prod.fst_add, Prod.snd_add] at h₀ h₁ h₂
  have hy : y = 0 := by nlinarith
  subst y
  have hx : x = 0 := by linarith
  exact hp (by rw [hx]; rfl)

private theorem zero_type (i : CubicType) : (∀ p, i.value p = 0) ↔ i = .zero := by
  cases i
  · simp [CubicType.value]
  all_goals
    constructor
    · intro h
      have h₁ := h (1,0)
      have h₂ := h (1,1)
      first
        | (norm_num [CubicType.value, hyperbolic, elliptic] at h₁ <;>
            norm_num [CubicType.value, hyperbolic, elliptic] at h₂)
        | norm_num [CubicType.value, hyperbolic, elliptic] at h₂
    · intro h; cases h

private theorem period_type (i : CubicType) :
    Period i.value ↔ i = .zero ∨ i = .triple := by
  cases i
  · exact iff_of_true ⟨(0,1), by simp, fun q => rfl⟩ (Or.inl rfl)
  · exact iff_of_true ⟨(0,1), by simp, fun q => by simp [CubicType.value]⟩ (Or.inr rfl)
  · simp [repeated_no_period]
  · have h : ¬ Period CubicType.hyperbolic.value := fun hp =>
      hyper_regular (singular_of_period hp (fun p => by simp [CubicType.value, hyperbolic]; ring))
    simp [h]
  · have h : ¬ Period CubicType.elliptic.value := fun hp =>
      ell_regular (singular_of_period hp (fun p => by simp [CubicType.value, elliptic]; ring))
    simp [h]

private theorem singular_type (i : CubicType) :
    Singular i.value ↔ i ≠ .hyperbolic ∧ i ≠ .elliptic := by
  cases i
  · exact iff_of_true ⟨(0,1), by simp, fun q => by simp [CubicType.value]⟩ (by simp)
  · exact iff_of_true ⟨(0,1), by simp, fun q => by simp [CubicType.value]; ring⟩ (by simp)
  · exact iff_of_true ⟨(1,0), by simp, fun q => by simp [CubicType.value]; ring⟩ (by simp)
  · change Singular hyperbolic ↔ _
    simp [hyper_regular]
  · change Singular elliptic ↔ _
    simp [ell_regular]

theorem cubic_type_eq {i j : CubicType} (h : Equivalent i.value j.value) : i = j := by
  have h₀ := (zero_type i).symm.trans
    (Iff.trans ⟨zero_transport h.symm, zero_transport h⟩ (zero_type j))
  have hp := (period_type i).symm.trans
    (Iff.trans ⟨period_transport h.symm, period_transport h⟩ (period_type j))
  have hs := (singular_type i).symm.trans
    (Iff.trans ⟨singular_transport h.symm, singular_transport h⟩ (singular_type j))
  cases i <;> cases j <;> simp_all
  · exact distinct_umbilics h
  · exact distinct_umbilics h.symm

/-- Complete classification of real binary cubics up to invertible linear
substitution and nonzero rescaling of the value. -/
theorem binary_cubic_unique (a b c d : ℝ) :
    ∃! j : CubicType, Equivalent
      (fun p => a*p.1^3 + b*p.1^2*p.2 + c*p.1*p.2^2 + d*p.2^3) j.value := by
  obtain ⟨j, hj⟩ := binary_cubic a b c d
  exact ⟨j, hj, fun _ hk => cubic_type_eq (hk.symm.trans hj)⟩

end CrossMath.Thom
