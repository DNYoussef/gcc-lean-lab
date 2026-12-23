import Synergetics.KissingEquality

/-!
# Projection moments of optimal eight-dimensional kissing configurations

Equality in the linear program controls projections along any external
direction. This gives the spherical 7-design moment identities, stated
directly for powers of linear forms and with the sums unnormalized.
No choice of a particular set of 240 lattice vectors enters the proof.

Theorem 5(b) in [BannaiSloane1981] gives a spherical 7-design under the same hypotheses. For a
unit axis the even projection sums in `optimal_even_moments` are 30, 9 and fifteen fourths.
These are the degree two, four and six instances of [CoulangeonLazzarini2014], equation (21).
The odd sums cancel in antipodal pairs at every odd degree.

Let d be the new diagonal entry and r the sum of the new row over the old points.
In `Pos.external` the old points have weight d/2+1 and the new point has weight -r.
The quadratic form is then -2 times the square of r. Nonnegativity forces r to vanish.
Alternatively, taking weights one on the old points and zero on the new point gives a
zero quadratic form. Apply Matrix.PosSemidef.dotProduct_mulVec_zero_iff in [Omar2025].
The external vector can have any length. Sums and differences give the mixed moments.

There are 126 directions perpendicular to a code point. Their second moment in the perpendicular
space has factor 126 divided by seven. Compare the stronger derived-design theorem in
[DelsarteEtAl1977], Theorem 8.2. In `optimal_common_distinct` the counts are 60 and 72 for
orthogonal and other nonparallel pairs. Each common line in [Schmidt2022], Section 3.1,
contributes two directions here. For the E8 roots of squared length two, Lemmas 8 and 16 in
[WinterVanLuijk2021] give 72 at inner product one and 60 at zero. Negating one root covers
inner product minus one. The proof here works from the moments for any optimal code.

References
[BannaiSloane1981] E. Bannai and N. J. A. Sloane, Uniqueness of Certain Spherical Codes,
Canadian Journal of Mathematics 33, 437-449, 1981, doi:10.4153/CJM-1981-038-7.
[DelsarteEtAl1977] P. Delsarte, J. M. Goethals and J. J. Seidel, Spherical codes and designs,
Geometriae Dedicata 6, 363-388, 1977, doi:10.1007/BF03187604.
[Omar2025] M. Omar, Mathlib.Analysis.Matrix.Order, Mathlib, file copyright year, 2025.
[CoulangeonLazzarini2014] R. Coulangeon and G. Lazzarini, Spherical designs and heights of
Euclidean lattices, Preprint version 1, 2014, arXiv:1401.2891.
[Schmidt2022] S. Schmidt, Quantum isomorphic strongly regular graphs from the E8 root system,
Preprint version 1, 2022, arXiv:2209.14906.
[WinterVanLuijk2021] R. Winter and R. van Luijk, The Action of the Weyl Group on the E8 Root System,
Graphs and Combinatorics 37, 1965-2064, 2021, doi:10.1007/s00373-021-02315-8.
-/
set_option autoImplicit false
namespace Synergetics.RationalTrig.Kissing
noncomputable section
variable {I : Type*} [Fintype I]

/-- If the old rows sum to zero, a PSD extension has zero sum against the
old points in its new row as well. The weight on the new point is minus
the new row sum. -/
theorem Pos.external {f : Option I → Option I → ℝ} (hp : Pos f)
    (sy : ∀ i j, f i j = f j i)
    (h : ∀ i, ∑ j, f (some i) (some j) = 0) :
    ∑ j, f none (some j) = 0 := by
  let r := ∑ j, f none (some j)
  let d := f none none
  -- This choice cancels the new diagonal term, leaving minus twice the square of the new row
  -- sum.
  let w : Option I → ℝ := fun i => i.elim (-r) (fun _ => d/2+1)
  have e := hp w
  have col : (∑ i, f (some i) none) = r :=
    Finset.sum_congr rfl fun i _ => sy _ _
  simp only [Fintype.sum_option, w, Option.elim_none, Option.elim_some,
    ← Finset.mul_sum, h, mul_zero, add_zero, col] at e
  change 0 ≤ -r * -r * d + -r * (d/2+1)*r + (d/2+1) * -r * r at e
  change r = 0
  nlinarith [sq_nonneg r]

/-- For 240 unit vectors with pairwise dot products at most one half at distinct indices,
the normalized second, fourth and sixth moments along a unit axis are 1/8, 3/80 and 1/64. -/
theorem optimal_even_moments (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
    (x : Fin 8 → ℝ) :
    (∑ j, (x ⬝ᵥ p j)^2) = 30 * q x ∧
    (∑ j, (x ⬝ᵥ p j)^4) = 9 * q x^2 ∧
    (∑ j, (x ⬝ᵥ p j)^6) = 15/4 * q x^3 := by
  -- The extra index holds the test vector. Kernel positivity does not require it to be a code
  -- point.
  let aug : Option I → Fin 8 → ℝ := fun i => i.elim x p
  have cert := positive (n := 7) aug
  norm_num at cert
  have rows := optimal_rows p h sep size
  have h₂ := cert.k2.external
    (by intro i j; rw [dotProduct_comm]; unfold K2; ring)
    (fun i => by simpa only [aug, Option.elim_some, h] using (rows i).2.1)
  have h₄ := cert.k4.external
    (by intro i j; rw [dotProduct_comm]; unfold K4; ring)
    (fun i => by simpa only [aug, Option.elim_some, h] using (rows i).2.2.2.1)
  have h₆ := cert.k6.external
    (by intro i j; rw [dotProduct_comm]; unfold K6; ring)
    (fun i => by simpa only [aug, Option.elim_some, h] using (rows i).2.2.2.2.2)
  simp only [aug, Option.elim_none, Option.elim_some, h, K2, K4, K6, mul_one, one_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, size, nsmul_eq_mul] at h₂ h₄ h₆
  norm_num at h₂ h₄ h₆
  -- Solve from degree two upward so each higher equation has only one unknown sum.
  have e₂ : (∑ j, (x ⬝ᵥ p j)^2) = 30 * q x := by linarith only [h₂]
  rw [e₂] at h₄ h₆
  have e₄ : (∑ j, (x ⬝ᵥ p j)^4) = 9 * q x^2 := by linarith only [h₄]
  rw [e₄] at h₆
  exact ⟨e₂, e₄, by linarith only [h₆]⟩

/-- All odd projection moments vanish, even beyond the design degree. -/
theorem optimal_odd_moments (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
    (x : Fin 8 → ℝ) (n : ℕ) : (∑ j, (x ⬝ᵥ p j)^(2*n+1)) = 0 := by
  have inj : Function.Injective p := by
    intro i j e
    by_contra ne
    have hle := sep i j ne
    have hj : p j ⬝ᵥ p j = 1 := h j
    rw [e, hj] at hle
    norm_num at hle
  -- Separation makes the antipode index unique. Applying the resulting permutation twice
  -- returns the original point.
  choose f hf using optimal_antipodal p h sep size
  have invol : Function.Involutive f := by
    intro i
    apply inj
    rw [← hf, ← hf, neg_neg]
  have e := (Equiv.ofBijective f invol.bijective).sum_comp
    (fun i => (x ⬝ᵥ p i)^(2*n+1))
  have neg (i : I) : (x ⬝ᵥ p (f i))^(2*n+1) = -(x ⬝ᵥ p i)^(2*n+1) := by
    rw [← hf, dotProduct_neg, pow_succ _ (2*n), pow_mul, neg_sq, pow_succ _ (2*n), pow_mul, mul_neg]
  change (∑ i, (x ⬝ᵥ p (f i))^(2*n+1)) = ∑ i, (x ⬝ᵥ p i)^(2*n+1) at e
  simp only [neg, Finset.sum_neg_distrib] at e
  linarith

/-- Expand the squared length of a sum into two squared lengths and a cross term. -/
private theorem q_add (x y : Fin 8 → ℝ) : q (x+y) = q x + q y + 2 * (x ⬝ᵥ y) := by
  rw [q, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x, q, q]
  ring

/-- The sum of products of two projections is thirty times the dot product of the test vectors. -/
theorem optimal_mixed (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
    (x y : Fin 8 → ℝ) :
    (∑ j, (x ⬝ᵥ p j) * (y ⬝ᵥ p j)) = 30 * (x ⬝ᵥ y) := by
  have f (j : I) : ((x+y) ⬝ᵥ p j)^2 =
      (x ⬝ᵥ p j)^2 + (y ⬝ᵥ p j)^2 + 2*((x ⬝ᵥ p j)*(y ⬝ᵥ p j)) := by
    rw [add_dotProduct]
    ring
  have m := optimal_even_moments p h sep size
  have e := (m (x+y)).1
  simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, (m x).1, (m y).1, q_add] at e
  linarith

/-- The 240 vectors form a tight frame and span the ambient space. -/
theorem optimal_frame (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
    (x : Fin 8 → ℝ) :
    (∑ i, (x ⬝ᵥ p i) • p i) = (30 : ℝ) • x := by
  funext j
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    single_dotProduct, dotProduct_single, one_mul, mul_one]
    using optimal_mixed p h sep size x (Pi.single j 1)

/-- The sum of squared projection products depends only on the two squared lengths and the
square of the dot product. -/
theorem optimal_mixed_fourth (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
    (x y : Fin 8 → ℝ) :
    (∑ j, (x ⬝ᵥ p j)^2 * (y ⬝ᵥ p j)^2) = 3 * (q x * q y + 2*(x ⬝ᵥ y)^2) := by
  -- Adding the two fourth powers cancels the terms that are odd in the second vector.
  have f (j : I) : ((x+y) ⬝ᵥ p j)^4 + ((x-y) ⬝ᵥ p j)^4 =
      2*(x ⬝ᵥ p j)^4 + 2*(y ⬝ᵥ p j)^4 + 12*((x ⬝ᵥ p j)^2*(y ⬝ᵥ p j)^2) := by
    rw [add_dotProduct, sub_dotProduct]
    ring
  have m := optimal_even_moments p h sep size
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => f j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, (m x).2.1, (m y).2.1,
    (m (x+y)).2.1, (m (x-y)).2.1, q_add, q_sub] at e
  linarith

/-- The orthogonality indicator equals one minus four times the squared pairing,
plus three at the chosen point and its antipode. -/
theorem orthogonal_sum (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
    (i : I) (g : (Fin 8 → ℝ) → ℝ) :
    (∑ j, if p i ⬝ᵥ p j = 0 then g (p j) else 0) =
      (∑ j, g (p j)) - 4 * (∑ j, (p i ⬝ᵥ p j)^2 * g (p j)) +
        3 * g (p i) + 3 * g (-p i) := by
  classical
  -- One minus four times the squared pairing detects orthogonality except at the two poles,
  -- where it equals minus three.
  have term (j : I) : (if p i ⬝ᵥ p j = 0 then g (p j) else 0) =
      g (p j) - 4 * ((p i ⬝ᵥ p j)^2 * g (p j)) +
        (if i = j then 3 * g (p i) else 0) +
        (if p i ⬝ᵥ p j = -1 then 3 * g (-p i) else 0) := by
    by_cases e : i = j
    · subst j
      have hself : p i ⬝ᵥ p i = 1 := h i
      norm_num [hself]
      ring
    rw [if_neg e]
    rcases optimal_angles p h sep size i j e with r | r | r | r
    · have neg : p j = -p i := by
        apply eq_neg_of_add_eq_zero_left
        apply (q_zero _).mp
        rw [q_add, h i, h j, dotProduct_comm, r]
        norm_num
      rw [r, neg]
      norm_num
      ring
    · norm_num [r]
      ring
    · norm_num [r]
    · norm_num [r]
      ring
  have neg (t : ℝ) : (∑ j, if p i ⬝ᵥ p j = -1 then t else 0) = t := by
    have e := (optimal_distribution p h sep size i).1
    unfold multiplicity at e
    rw [← Finset.sum_filter, Finset.sum_const, e, one_smul]
  simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Fintype.sum_ite_eq, neg]

/-- The 126 directions in a perpendicular section form a tight frame
in their hyperplane. -/
theorem orthogonal_moment (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
    (i : I) (x : Fin 8 → ℝ) :
    (∑ j, if p i ⬝ᵥ p j = 0 then (x ⬝ᵥ p j)^2 else 0) =
      18 * (q x - (p i ⬝ᵥ x)^2) := by
  rw [orthogonal_sum p h sep size i (fun u => (x ⬝ᵥ u)^2),
    (optimal_even_moments p h sep size x).1,
    optimal_mixed_fourth p h sep size (p i) x, h i, dotProduct_neg, neg_sq,
    dotProduct_comm x (p i)]
  ring

/-- Count code indices perpendicular to both specified directions, with antipodes counted
separately. -/
def commonOrthogonal (p : I → Fin 8 → ℝ) (i j : I) : ℕ :=
  (Finset.univ.filter fun k => p i ⬝ᵥ p k = 0 ∧ p j ⬝ᵥ p k = 0).card

/-- Common-neighbor counts in the orthogonality graph before identifying
antipodes. For nonparallel vertices this is 60 or 72. -/
theorem optimal_common (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
    (i j : I) :
    (commonOrthogonal p i j : ℝ) =
      126 - 72 * (1 - (p i ⬝ᵥ p j)^2) + (if p i ⬝ᵥ p j = 0 then 6 else 0) := by
  have count : (∑ k, if p j ⬝ᵥ p k = 0 then (1:ℝ) else 0) = 126 := by
    have e := (optimal_distribution p h sep size j).2.2.1
    unfold multiplicity at e
    rw [← Finset.sum_filter, Finset.sum_const, e]
    norm_num
  -- Use the second point's perpendicular section as the indicator function for the first
  -- point's sum.
  have id := orthogonal_sum p h sep size i (fun x => if p j ⬝ᵥ x = 0 then (1:ℝ) else 0)
  simp only [count, mul_ite, mul_one, mul_zero, dotProduct_neg, neg_eq_zero,
    orthogonal_moment p h sep size j (p i), h i, dotProduct_comm (p j) (p i)] at id
  have both : (commonOrthogonal p i j : ℝ) =
      ∑ k, if p i ⬝ᵥ p k = 0 then (if p j ⬝ᵥ p k = 0 then (1:ℝ) else 0) else 0 := by
    simp only [commonOrthogonal, ← ite_and, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one]
  rw [both, id]
  split_ifs <;> ring

/-- Two distinct nonopposite code points have 60 common perpendicular directions if orthogonal
and 72 otherwise. -/
theorem optimal_common_distinct (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
    (i j : I) (ne : i ≠ j) (na : p i ≠ -p j) :
    commonOrthogonal p i j = if p i ⬝ᵥ p j = 0 then 60 else 72 := by
  have c := optimal_common p h sep size i j
  rcases optimal_angles p h sep size i j ne with e | e | e | e
  · exfalso
    apply na
    apply eq_neg_of_add_eq_zero_left
    apply (q_zero _).mp
    rw [q_add, h i, h j, e]
    norm_num
  · norm_num [e] at c ⊢
    exact_mod_cast c
  · norm_num [e] at c ⊢
    exact_mod_cast c
  · norm_num [e] at c ⊢
    exact_mod_cast c

end
end Synergetics.RationalTrig.Kissing
