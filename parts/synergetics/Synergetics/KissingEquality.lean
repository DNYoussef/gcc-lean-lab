import Synergetics.KissingLP

/-!
# Equality in the eight-dimensional kissing bound

A code attaining 240 has four off-diagonal dot products. The multiplicities
are forced separately at every vertex. No lattice, transitivity or
classification hypothesis is used. After using both inequalities of the
linear program, the proof changes the weight at one index. Symmetry
identifies the corresponding row and column sums.

For a 240-point unit code in dimension eight with distinct points having dot product at most one
half, `optimal_distribution` gives the counts in [BannaiSloane1981], Theorem 5(e), equation (6).
They first solve for the averages and then use a spherical design and its association scheme to
reach each point.

Here equality in the polynomial bound forces `optimal_angles` and six zero totals, as in
[DelsarteEtAl1977], Theorem 4.3. Each total is a quadratic form at the all-ones vector. By the
principle in [Omar2025], that vector lies in the kernel. Here `Pos.row_zero` proves that a
row with positive diagonal entry has sum zero. All diagonal entries are positive for these
six kernels on unit vectors. The row size and the first three vanishing sums determine
all four counts.

A second consequence is `optimal_reflection`. Every unit direction has dot product greater than
one half with some code point. If every doubled pairing is integral, the doubled pairing with
that point must equal two. Thus `optimal_complete` recognizes reflected code points without
classifying lattices.

References
[BannaiSloane1981] E. Bannai and N. J. A. Sloane, Uniqueness of Certain Spherical Codes,
Canadian Journal of Mathematics 33, 437-449, 1981, doi:10.4153/CJM-1981-038-7.
[DelsarteEtAl1977] P. Delsarte, J. M. Goethals and J. J. Seidel, Spherical codes and designs,
Geometriae Dedicata 6, 363-388, 1977, doi:10.1007/BF03187604.
[Omar2025] M. Omar, Mathlib.Analysis.Matrix.Order, Mathlib, file copyright year, 2025.
-/
set_option autoImplicit false
namespace Synergetics.RationalTrig.Kissing
noncomputable section
variable {I : Type*} [Fintype I]

/-- Each off-diagonal entry must be a root of the test polynomial. -/
theorem optimal_angles (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
    (i j : I) (ne : i ≠ j) :
    p i ⬝ᵥ p j = -1 ∨ p i ⬝ᵥ p j = -1/2 ∨ p i ⬝ᵥ p j = 0 ∨ p i ⬝ᵥ p j = 1/2 := by
  classical
  let gap (a b : I) := (if a = b then (30240:ℝ) else 0) - test (p a ⬝ᵥ p b)
  have good (a b : I) : 0 ≤ gap a b := by
    unfold gap
    apply sub_nonneg.mpr
    split
    · next he =>
      subst b
      change test (q (p a)) ≤ _
      rw [h]
      norm_num [test]
    · next he =>
      apply nonpos _ (sep a b he)
      have e := q_nonneg (p a + p b)
      rw [q, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (p b) (p a)] at e
      unfold q at h
      linarith [h a, h b]
  -- With 240 points the total allowed on the diagonal matches the lower bound exactly.
  have le : (∑ a, ∑ b, gap a b) ≤ 0 := by
    have l := lower p h
    simp [gap, Finset.sum_sub_distrib, size] at l ⊢
    linarith
  have row (a : I) : 0 ≤ ∑ b, gap a b := Finset.sum_nonneg fun b _ => good a b
  have e := le.antisymm (Finset.sum_nonneg fun a _ => row a)
  -- Both the row sums and the individual gaps are nonnegative, so even a single positive gap
  -- is impossible.
  have ei := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => row a)).mp e i (Finset.mem_univ i)
  have ej := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => good i b)).mp ei j (Finset.mem_univ j)
  simp only [gap, if_neg ne, zero_sub, neg_eq_zero, test, mul_eq_zero,
    sq_eq_zero_iff] at ej
  rcases ej with ((((_ | h₁) | h₂) | h₃) | h₄)
  · norm_num at *
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl h₃))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))

/-- Evaluate the nonnegative quadratic form at constant weight one. -/
theorem Pos.total {f : I → I → ℝ} (hp : Pos f) : 0 ≤ ∑ i, ∑ j, f i j := by
  simpa only [one_mul] using hp (fun _ => 1)

/-- If the unweighted total vanishes, then each row with a positive diagonal entry
has sum zero. Set every weight to that diagonal entry and subtract the row sum at
the chosen index. -/
theorem Pos.row_zero {f : I → I → ℝ} (hp : Pos f) (sy : ∀ i j, f i j = f j i)
    (ht : ∑ i, ∑ j, f i j = 0) (a : I) (hd : 0 < f a a) : ∑ j, f a j = 0 := by
  classical
  let d := f a a
  let r := ∑ j, f a j
  let w (i : I) := d - if a = i then r else 0
  have prod (i j : I) :
      w i * w j * f i j =
        d*d * f i j - (if a = j then d*r * f i j else 0) -
        (if a = i then d*r * f i j else 0) +
        (if a = i then (if a = j then r*r * f i j else 0) else 0) := by
    unfold w
    split_ifs <;> ring
  have e := hp w
  simp only [prod, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq, ← Finset.mul_sum,
    ht, mul_zero] at e
  -- Symmetry makes the two linear terms equal. What remains is minus the diagonal entry times
  -- the squared row sum.
  have col : (∑ i, f i a) = r := Finset.sum_congr rfl fun i _ => sy i a
  rw [col] at e
  change r = 0
  by_contra hn
  change 0 < d at hd
  change 0 ≤ 0 - d*r*r - d*r*r + r*r*d at e
  nlinarith [mul_pos hd (sq_pos_of_ne_zero hn)]

/-- All six nonconstant positive terms of the certificate vanish at
equality. The vanishing holds in every row as well as in total. -/
theorem optimal_rows (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240) (a : I) :
    (∑ j, K1 8 1 1 (p a ⬝ᵥ p j)) = 0 ∧
    (∑ j, K2 8 1 1 (p a ⬝ᵥ p j)) = 0 ∧
    (∑ j, K3 8 1 1 (p a ⬝ᵥ p j)) = 0 ∧
    (∑ j, K4 8 1 1 (p a ⬝ᵥ p j)) = 0 ∧
    (∑ j, K5 8 1 1 (p a ⬝ᵥ p j)) = 0 ∧
    (∑ j, K6 8 1 1 (p a ⬝ᵥ p j)) = 0 := by
  have cert := positive (n := 7) p
  norm_num [h] at cert
  have e : (∑ i, ∑ j, (test (p i ⬝ᵥ p j) - 126)) ≤ 0 := by
    have u := upper p h sep
    simp [Finset.sum_sub_distrib, size] at u ⊢
    linarith
  -- Each kernel total is nonnegative and has a strictly positive coefficient in the expansion.
  simp only [expansion, Finset.sum_add_distrib, ← Finset.mul_sum] at e
  have diag : p a ⬝ᵥ p a = 1 := h a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine cert.k1.row_zero (fun i j => by rw [dotProduct_comm]) ?_ a (by rw [diag]; norm_num [K1])
    linarith only [e, cert.k1.total, cert.k2.total, cert.k3.total, cert.k4.total, cert.k5.total, cert.k6.total]
  · refine cert.k2.row_zero (fun i j => by rw [dotProduct_comm]) ?_ a (by rw [diag]; norm_num [K2])
    linarith only [e, cert.k1.total, cert.k2.total, cert.k3.total, cert.k4.total, cert.k5.total, cert.k6.total]
  · refine cert.k3.row_zero (fun i j => by rw [dotProduct_comm]) ?_ a (by rw [diag]; norm_num [K3])
    linarith only [e, cert.k1.total, cert.k2.total, cert.k3.total, cert.k4.total, cert.k5.total, cert.k6.total]
  · refine cert.k4.row_zero (fun i j => by rw [dotProduct_comm]) ?_ a (by rw [diag]; norm_num [K4])
    linarith only [e, cert.k1.total, cert.k2.total, cert.k3.total, cert.k4.total, cert.k5.total, cert.k6.total]
  · refine cert.k5.row_zero (fun i j => by rw [dotProduct_comm]) ?_ a (by rw [diag]; norm_num [K5])
    linarith only [e, cert.k1.total, cert.k2.total, cert.k3.total, cert.k4.total, cert.k5.total, cert.k6.total]
  · refine cert.k6.row_zero (fun i j => by rw [dotProduct_comm]) ?_ a (by rw [diag]; norm_num [K6])
    linarith only [e, cert.k1.total, cert.k2.total, cert.k3.total, cert.k4.total, cert.k5.total, cert.k6.total]

/-- Count the entries with the indicated dot product in one row. -/
def multiplicity (p : I → Fin 8 → ℝ) (i : I) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun j => p i ⬝ᵥ p j = t).card

/-- Group a row sum by the five possible arguments of g. The diagonal contributes once. -/
private theorem split_sum (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
    (i : I) (g : ℝ → ℝ) :
    (∑ j, g (p i ⬝ᵥ p j)) = g 1 +
      (multiplicity p i (-1) : ℝ) * g (-1) + (multiplicity p i (-1/2) : ℝ) * g (-1/2) +
      (multiplicity p i 0 : ℝ) * g 0 + (multiplicity p i (1/2) : ℝ) * g (1/2) := by
  classical
  have one (j : I) : g (p i ⬝ᵥ p j) =
      (if i = j then g 1 else 0) + (if p i ⬝ᵥ p j = -1 then g (-1) else 0) +
      (if p i ⬝ᵥ p j = -1/2 then g (-1/2) else 0) +
      (if p i ⬝ᵥ p j = 0 then g 0 else 0) + (if p i ⬝ᵥ p j = 1/2 then g (1/2) else 0) := by
    by_cases eq : i = j
    · subst j
      have e : p i ⬝ᵥ p i = 1 := h i
      norm_num [e]
    rcases optimal_angles p h sep size i j eq with e | e | e | e <;> norm_num [eq, e]
  rw [Finset.sum_congr rfl fun j _ => one j]
  simp only [Finset.sum_add_distrib, Fintype.sum_ite_eq]
  simp only [multiplicity, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Every optimal configuration has the same angle distribution at
each point. The entries correspond to dot products -1, -1/2, 0, 1/2. -/
theorem optimal_distribution (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240) (i : I) :
    multiplicity p i (-1) = 1 ∧ multiplicity p i (-1/2) = 56 ∧
    multiplicity p i 0 = 126 ∧ multiplicity p i (1/2) = 56 := by
  -- Four unknown counts require just the size and the first three row equations.
  obtain ⟨h₁, h₂, h₃, _⟩ := optimal_rows p h sep size i
  have h₀ := split_sum p h sep size i (fun _ => 1)
  simp [size] at h₀
  rw [split_sum p h sep size i (K1 8 1 1)] at h₁
  rw [split_sum p h sep size i (K2 8 1 1)] at h₂
  rw [split_sum p h sep size i (K3 8 1 1)] at h₃
  norm_num [K1, K2, K3] at h₁ h₂ h₃
  have e : (multiplicity p i (-1) : ℝ) = 1 ∧ (multiplicity p i (-1/2) : ℝ) = 56 ∧
      (multiplicity p i 0 : ℝ) = 126 ∧ (multiplicity p i (1/2) : ℝ) = 56 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h₀, h₁, h₂, h₃]
  exact_mod_cast e

/-- The Cartan integers are forced by the four allowed off-diagonal
values. With unit representatives the scale factor is two. -/
theorem optimal_integral (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
    (i j : I) : ∃ m : ℤ, 2 * (p i ⬝ᵥ p j) = m := by
  by_cases e : i = j
  · subst j
    have e : p i ⬝ᵥ p i = 1 := h i
    exact ⟨2, by norm_num [e]⟩
  rcases optimal_angles p h sep size i j e with d | d | d | d
  · exact ⟨-2, by norm_num [d]⟩
  · exact ⟨-1, by norm_num [d]⟩
  · exact ⟨0, by norm_num [d]⟩
  · exact ⟨1, by norm_num [d]⟩

/-- A new direction has dot product greater than 1/2 with an existing
one. Otherwise the old and new directions would form a 241-point code. -/
theorem optimal_saturated (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
    (x : Fin 8 → ℝ) (hx : q x = 1) : ∃ i, 1/2 < x ⬝ᵥ p i := by
  classical
  by_contra! no
  -- A direction separated from the entire code would supply a new index.
  let aug : Option I → Fin 8 → ℝ := fun i => i.elim x p
  have hu : ∀ i, q (aug i) = 1 := by
    rintro (_ | i)
    · exact hx
    · exact h i
  have hs : ∀ i j, i ≠ j → aug i ⬝ᵥ aug j ≤ 1/2 := by
    rintro (_ | i) (_ | j) e
    · exact False.elim (e rfl)
    · exact no j
    · rw [dotProduct_comm]
      exact no i
    · exact sep i j (fun eq => e (congrArg some eq))
  have hle := kissing_eight aug hu hs
  simp [size] at hle

/-- Any unit vector with integral doubled pairings against the code
already belongs to the code. -/
theorem optimal_complete (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
    (x : Fin 8 → ℝ) (hx : q x = 1)
    (hint : ∀ i, ∃ m : ℤ, 2 * (x ⬝ᵥ p i) = m) : ∃ i, x = p i := by
  obtain ⟨i, hi⟩ := optimal_saturated p h sep size x hx
  obtain ⟨m, hm⟩ := hint i
  -- Nonnegativity of squared distance bounds the doubled pairing above by two.
  have e := q_nonneg (x - p i)
  rw [q_sub, hx, h i, hm] at e
  have lo : (1 : ℝ) < m := by linarith
  have up : (m : ℝ) ≤ 2 := by linarith
  have hl : 1 < m := by exact_mod_cast lo
  have hu : m ≤ 2 := by exact_mod_cast up
  refine ⟨i, sub_eq_zero.mp ((q_zero _).mp ?_)⟩
  rw [q_sub, hx, h i, hm, show m = 2 by omega]
  norm_num

/-- Reflection in the hyperplane perpendicular to the unit vector `u`. -/
def rootReflection (u v : Fin 8 → ℝ) : Fin 8 → ℝ := v - (2 * (u ⬝ᵥ v)) • u

/-- Reflection closure is a consequence of optimality. No hypothesis
about root systems or a specific construction of the code is needed. -/
theorem optimal_reflection (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
    (i j : I) : ∃ k, rootReflection (p i) (p j) = p k := by
  apply optimal_complete p h sep size
  · rw [rootReflection, q_sub, q_smul, dotProduct_smul, smul_eq_mul, h i, h j,
      dotProduct_comm (p j) (p i)]
    ring
  · intro k
    -- After reflection every doubled pairing is an integer minus the product of two integers.
    obtain ⟨m, hm⟩ := optimal_integral p h sep size i j
    obtain ⟨n, hn⟩ := optimal_integral p h sep size i k
    obtain ⟨r, hr⟩ := optimal_integral p h sep size j k
    refine ⟨r - m*n, ?_⟩
    rw [rootReflection, sub_dotProduct, smul_dotProduct, smul_eq_mul, Int.cast_sub,
      Int.cast_mul, ← hm, ← hn, ← hr]
    ring

/-- Each code point has its negative in the code. Reflect the point in its own perpendicular
hyperplane. -/
theorem optimal_antipodal (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
    (i : I) : ∃ j, -p i = p j := by
  obtain ⟨j, hj⟩ := optimal_reflection p h sep size i i
  have e : p i ⬝ᵥ p i = 1 := h i
  rw [rootReflection, e, mul_one, two_smul, sub_add_eq_sub_sub, sub_self, zero_sub] at hj
  exact ⟨j, hj⟩

end
end Synergetics.RationalTrig.Kissing
