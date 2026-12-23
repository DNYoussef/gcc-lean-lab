import CrossMath.Forms

/-!
# Uniqueness in the real binary cubic classification

We distinguish the five possibilities by the zero function, translation
periods, singular vectors detected by odd differences, and finally the
zero-line obstruction to interchanging the two signs.

The zero form vanishes identically. For nonzero forms, projective root multiplicities and
the number of real roots distinguish the four cases in [Olver1999], p. 28. Restoring the
second variable turns the nonzero constant representative into a cube of a linear form.

Here `cubic_type_eq` tests what survives an invertible change of variables and a nonzero scale
factor. Among nonzero representatives only a pure cube has a translation period. Among the
others only the repeated factor case has a nonzero center where all odd differences agree with
those at zero. The two remaining forms have one and three real lines of zeros. Together with
existence this proves `binary_cubic_unique`. The label is determined even when many coordinate
changes realize it.

References
[Olver1999] P. J. Olver, Classical Invariant Theory, Cambridge University Press, 1999,
isbn:0-521-55821-2.
-/
namespace CrossMath.Thom

/-- Reverse the change of variables and divide by the nonzero scale factor. -/
theorem Equivalent.symm {F G : Plane → ℝ} (h : Equivalent F G) : Equivalent G F := by
  obtain ⟨e, k, hk, he⟩ := h
  refine ⟨e.symm, k⁻¹, inv_ne_zero hk, fun p => ?_⟩
  rw [← e.apply_symm_apply p, e.symm_apply_apply, he, inv_mul_cancel_left₀ hk]

/-- Invariance under one nonzero translation. The predicate only asks for that one period. -/
private def Period (F : Plane → ℝ) : Prop :=
  ∃ p : Plane, p ≠ 0 ∧ ∀ q, F (q+p) = F q

/-- At some nonzero center, differences between opposite points match twice the value of the
offset. -/
private def Singular (F : Plane → ℝ) : Prop :=
  ∃ p : Plane, p ≠ 0 ∧ ∀ q, F (p+q) - F (p-q) = 2*F q

/-- Every input is an image of the change of variables, so a zero function stays zero. -/
private theorem zero_transport {F G : Plane → ℝ} (h : Equivalent F G)
    (hg : ∀ p, G p = 0) (p : Plane) : F p = 0 := by
  obtain ⟨e,k,_,he⟩ := h
  obtain ⟨q, rfl⟩ := e.surjective p
  rw [he, hg, mul_zero]

/-- The image of a period is still nonzero and preserves values after changing coordinates. -/
private theorem period_transport {F G : Plane → ℝ} (h : Equivalent F G)
    (hg : Period G) : Period F := by
  obtain ⟨e,k,_,he⟩ := h
  -- Push the period forward. Injectivity keeps it nonzero.
  obtain ⟨p,hp,ht⟩ := hg
  -- Pull an arbitrary base point back so the original translation identity applies.
  refine ⟨e p, (map_ne_zero_iff e e.injective).mpr hp, fun w => ?_⟩
  obtain ⟨q, rfl⟩ := e.surjective w
  rw [← map_add, he, ht, he]

/-- The image of a singular center satisfies the same difference identity for all offsets. -/
private theorem singular_transport {F G : Plane → ℝ} (h : Equivalent F G)
    (hg : Singular G) : Singular F := by
  obtain ⟨e,k,_,he⟩ := h
  -- Use the same linear change for the center and for each offset.
  obtain ⟨p,hp,ht⟩ := hg
  refine ⟨e p, (map_ne_zero_iff e e.injective).mpr hp, fun w => ?_⟩
  -- The output scale multiplies both sides of the difference equation.
  obtain ⟨q, rfl⟩ := e.surjective w
  rw [← map_add, ← map_sub, he, he, he, ← mul_sub, ht]
  ring

/-- For an odd function, translating both opposite offsets by a period supplies a singular
center. -/
private theorem singular_of_period {F : Plane → ℝ} (hp : Period F)
    (ho : ∀ p, F (-p) = -F p) : Singular F := by
  obtain ⟨p,hp,ht⟩ := hp
  -- Use the period at the two opposite offsets, then use oddness to reverse the second sign.
  refine ⟨p,hp,fun q => ?_⟩
  rw [sub_eq_add_neg p q, add_comm p q, add_comm p (-q), ht, ht, ho]
  ring

/-- For either sign of a nonzero mixed coefficient, the difference test forces the center to be
zero. -/
private theorem d4_regular (s : ℝ) (hs : s ≠ 0) :
    ¬ Singular (fun p => p.1^3 + s*p.1*p.2^2) := by
  rintro ⟨⟨x,y⟩, hp, ht⟩
  -- The coordinate offsets give two necessary equations for the center.
  have ha := ht (1,0)
  have hb := ht (0,1)
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at ha hb
  -- The second equation makes the mixed coefficient times the coordinate product zero.
  have hxy : x*y = 0 := by
    apply (mul_eq_zero.mp (show s*(x*y)=0 by linarith)).resolve_left hs
  apply hp
  -- Once either coordinate vanishes, the first equation forces the other square to vanish.
  rcases mul_eq_zero.mp hxy with h | h
  · subst x
    have hy : y^2 = 0 := (mul_eq_zero.mp (show s*y^2=0 by linarith)).resolve_left hs
    have : y = 0 := by nlinarith
    rw [this]; rfl
  · subst y
    have : x = 0 := by nlinarith
    rw [this]; rfl

/-- The positive mixed coefficient rules out a singular center by the general calculation. -/
private theorem hyper_regular : ¬ Singular hyperbolic := by
  simpa only [one_mul, hyperbolic] using d4_regular 1 one_ne_zero

/-- The same calculation applies when the mixed coefficient is minus one. -/
private theorem ell_regular : ¬ Singular elliptic := by
  simpa only [neg_one_mul, one_mul, neg_mul, ← sub_eq_add_neg, elliptic] using
    d4_regular (-1) (by norm_num)

/-- A simple factor times a squared factor has no nonzero period in this representative. -/
private theorem repeated_no_period : ¬ Period CubicType.repeated.value := by
  rintro ⟨⟨x,y⟩, hp, ht⟩
  -- Compare the origin with the two unit offsets. All three values before translating are
  -- zero.
  have h₀ := ht (0,0)
  have h₁ := ht (1,0)
  have h₂ := ht (0,1)
  simp only [CubicType.value, Prod.fst_add, Prod.snd_add] at h₀ h₁ h₂
  -- Subtracting the first two translated values leaves the second coordinate squared.
  have hy : y = 0 := by nlinarith
  subst y
  -- The third translated value now equals the first coordinate.
  have hx : x = 0 := by linarith
  exact hp (by rw [hx]; rfl)

/-- Two sample values suffice to distinguish the zero polynomial from all four other models. -/
private theorem zero_type (i : CubicType) : (∀ p, i.value p = 0) ↔ i = .zero := by
  cases i
  · simp [CubicType.value]
  all_goals
    constructor
    · intro h
      -- The point on the first axis detects all nonzero models except the repeated one.
      have h₁ := h (1,0)
      -- At the diagonal point the repeated factor also gives a nonzero value.
      have h₂ := h (1,1)
      first
        | (norm_num [CubicType.value, hyperbolic, elliptic] at h₁ <;>
            norm_num [CubicType.value, hyperbolic, elliptic] at h₂)
        | norm_num [CubicType.value, hyperbolic, elliptic] at h₂
    · intro h; cases h

/-- Only the zero and pure cube models have a period. Both ignore the second coordinate. -/
private theorem period_type (i : CubicType) :
    Period i.value ↔ i = .zero ∨ i = .triple := by
  cases i
  -- The vertical unit shift works whenever the second coordinate is absent.
  · exact iff_of_true ⟨(0,1), by simp, fun q => rfl⟩ (Or.inl rfl)
  · exact iff_of_true ⟨(0,1), by simp, fun q => by simp [CubicType.value]⟩ (Or.inr rfl)
  · simp [repeated_no_period]
  -- Both remaining cubics are odd, so any period would contradict their difference tests.
  · have h : ¬ Period CubicType.hyperbolic.value := fun hp =>
      hyper_regular (singular_of_period hp (fun p => by simp [CubicType.value, hyperbolic]; ring))
    simp [h]
  · have h : ¬ Period CubicType.elliptic.value := fun hp =>
      ell_regular (singular_of_period hp (fun p => by simp [CubicType.value, elliptic]; ring))
    simp [h]

/-- Exactly three models pass the difference test. In the repeated case use the first coordinate
axis. -/
private theorem singular_type (i : CubicType) :
    Singular i.value ↔ i ≠ .hyperbolic ∧ i ≠ .elliptic := by
  cases i
  -- For zero and the pure cube take a vertical center. For the repeated model take a
  -- horizontal one.
  · exact iff_of_true ⟨(0,1), by simp, fun q => by simp [CubicType.value]⟩ (by simp)
  · exact iff_of_true ⟨(0,1), by simp, fun q => by simp [CubicType.value]; ring⟩ (by simp)
  · exact iff_of_true ⟨(1,0), by simp, fun q => by simp [CubicType.value]; ring⟩ (by simp)
  -- The two regularity calculations exclude the remaining cases.
  · change Singular hyperbolic ↔ _
    simp [hyper_regular]
  · change Singular elliptic ↔ _
    simp [ell_regular]

/-- The three tests and the real lines of zeros separate all five labels. -/
theorem cubic_type_eq {i j : CubicType} (h : Equivalent i.value j.value) : i = j := by
  -- Transport each property in both directions and express it in terms of the label.
  have h₀ := (zero_type i).symm.trans
    (Iff.trans ⟨zero_transport h.symm, zero_transport h⟩ (zero_type j))
  have hp := (period_type i).symm.trans
    (Iff.trans ⟨period_transport h.symm, period_transport h⟩ (period_type j))
  have hs := (singular_type i).symm.trans
    (Iff.trans ⟨singular_transport h.symm, singular_transport h⟩ (singular_type j))
  -- Only the two opposite orders of the umbilic pair survive these tests.
  cases i <;> cases j <;> simp_all
  · exact distinct_umbilics h
  · exact distinct_umbilics h.symm

/-- Complete classification of real binary cubics up to invertible linear
substitution and nonzero rescaling of the value. -/
theorem binary_cubic_unique (a b c d : ℝ) :
    ∃! j : CubicType, Equivalent
      (fun p => a*p.1^3 + b*p.1^2*p.2 + c*p.1*p.2^2 + d*p.2^3) j.value := by
  -- Choose a representative using existence. Two choices would be equivalent to each other.
  obtain ⟨j, hj⟩ := binary_cubic a b c d
  exact ⟨j, hj, fun _ hk => cubic_type_eq (hk.symm.trans hj)⟩

end CrossMath.Thom
