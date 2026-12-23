import Synergetics.Tetravolume

/-!
# What "whole number" volume requires

Claim ids (ledger/status.tsv): syn1_03-C42, syn2_03-C2, explainer_02-C48/C60. Work in
the even-coordinate-sum lattice. After adjoining cell centers we also
allow odd-sum sites and triples with all fractional parts equal to 1/2.

A basis simplex of a lattice has normalized volume one
[Bruns2023], section 2.2. For the even-sum lattice the basis
determinant has magnitude two. This is just the factor removed
by the tetrahedral volume unit. So `fcc_whole` follows from an
integer determinant, including zero for a flat tetrahedron.

[Edmondson1987], pp. 139-140 and 144, also discusses the network
of cell centers. With these extra sites, `mixed_quarters` allows
multiples of one quarter. The three coordinate unit points have
odd sum. Together with the half-coordinate point they give the
quarter in `sharp_quarter`. Thus whole numbers would fail for
arbitrary vertex choices in this enlarged set. Compare the
quarter pieces of [FullerModules1975], Fig. 415.22 B.

References
[Bruns2023] Winfried Bruns.
Polytope volume in Normaliz.
Sao Paulo Journal of Mathematical Sciences 17, 36-54, 2023. doi:10.1007/s40863-022-00317-9

[Edmondson1987] Amy C. Edmondson.
A Fuller Explanation: The Synergetic Geometry of R. Buckminster Fuller.
Birkhauser Boston, 1987. doi:10.1007/978-1-4684-7485-5

[FullerModules1975] R. Buckminster Fuller with E. J. Applewhite.
Synergetics: Explorations in the Geometry of Thinking.
Macmillan, 1975. isbn:0-02-541870-X
-/
namespace Synergetics.Lattice
noncomputable section

/-- Integer triples before embedding in real space. -/
abbrev Site := Fin 3 → ℤ

/-- Read each integer coordinate as a real number. -/
def embed (p : Site) : Point := fun i => (p i : ℝ)
/-- An integer site belongs to this face-centered cubic lattice when its coordinate sum is even. -/
def fcc (p : Site) : Prop := 2 ∣ p 0 + p 1 + p 2

/-- Subtraction preserves the even coordinate sum. -/
theorem fcc_sub {p q : Site} (hp : fcc p) (hq : fcc q) : fcc (p-q) := by
  simp only [fcc, Pi.sub_apply] at *
  omega

/-- Replace the last coordinate by half the coordinate sum. In the resulting
integer coordinates the determinant loses a factor of two. -/
theorem even_triple {a b c : Site} (ha : fcc a) (hb : fcc b) (hc : fcc c) :
    2 ∣ triple a b c := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨k, hk⟩ := hc
  -- Use the three half sums as the new final coordinates.
  refine ⟨triple ![a 0,a 1,i] ![b 0,b 1,j] ![c 0,c 1,k], ?_⟩
  have ea : a 2 = 2*i - a 0 - a 1 := by omega
  have eb : b 2 = 2*j - b 0 - b 1 := by omega
  have ec : c 2 = 2*k - c 0 - c 1 := by omega
  -- Substitution makes the common factor of two explicit.
  simp [triple, ea, eb, ec, Matrix.cons_val_two]
  ring

/-- Taking one lattice vertex as origin gives an even determinant of the three edge vectors. -/
theorem even_orient {a b c d : Site} (ha : fcc a) (hb : fcc b)
    (hc : fcc c) (hd : fcc d) : 2 ∣ orient a b c d :=
  even_triple (fcc_sub hb ha) (fcc_sub hc ha) (fcc_sub hd ha)

/-- Computing the oriented determinant commutes with embedding integer sites. -/
theorem embed_orient (a b c d : Site) :
    orient (embed a) (embed b) (embed c) (embed d) = ((orient a b c d : ℤ) : ℝ) := by
  simp [orient, triple, embed]

/-- The determinant argument gives integral volume for arbitrary vertices with even
coordinate sum, including flat tetrahedra. -/
theorem fcc_whole {a b c d : Site} (ha : fcc a) (hb : fcc b)
    (hc : fcc c) (hd : fcc d) :
    ∃ n : ℕ, tv (embed a) (embed b) (embed c) (embed d) = n := by
  obtain ⟨n, hn⟩ := even_orient ha hb hc hd
  -- The absolute value of the integer quotient supplies a natural number.
  refine ⟨n.natAbs, ?_⟩
  rw [tv, embed_orient, hn, Int.cast_mul, Int.cast_ofNat, abs_mul,
    Int.cast_natAbs, Int.cast_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

/-- An additive extension for a supplied finite decomposition.
No claim about existence of a triangulation is required here. -/
theorem whole_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, ∃ n : ℕ, f i = n) : ∃ n : ℕ, ∑ i ∈ s, f i = (n : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    -- Obtain natural number witnesses separately for the inserted term and the old sum.
    obtain ⟨m, hm⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨n, hn⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact ⟨m+n, by rw [Finset.sum_insert ha, hm, hn, Nat.cast_add]⟩

/-- Basis for the enlarged lattice. The third input shifts all three components. -/
def mixed (p : Site) : Point :=
  ![(p 0 : ℝ) + p 2 / 2, (p 1 : ℝ) + p 2 / 2, (p 2 : ℝ) / 2]

/-- The point whose three coordinates are all one half. -/
def half : Point := fun _ => 1/2

/-- The parametrization covers exactly integer and all-half-integer sites. -/
theorem mixed_range (x : Point) :
    (∃ p, mixed p = x) ↔ (∃ p, embed p = x) ∨ (∃ p, embed p + half = x) := by
  constructor
  · rintro ⟨p, rfl⟩
    -- Split on parity of the third input. Only the odd case needs the common half shift.
    obtain ⟨k, hk⟩ : ∃ k : ℤ, p 2 = 2*k ∨ p 2 = 2*k+1 := by
      exact ⟨p 2 / 2, by omega⟩
    rcases hk with hk | hk
    · left
      refine ⟨![p 0 + k, p 1 + k, k], ?_⟩
      ext i
      fin_cases i <;> norm_num [embed, mixed, hk, Matrix.cons_val_two]
    · right
      refine ⟨![p 0 + k, p 1 + k, k], ?_⟩
      ext i
      fin_cases i <;> norm_num [embed, mixed, half, hk, Matrix.cons_val_two] <;> ring!
  -- Recover the first two inputs by subtracting the last integer coordinate.
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · refine ⟨![p 0 - p 2, p 1 - p 2, 2 * p 2], ?_⟩
      ext i
      fin_cases i <;> norm_num [embed, mixed, Matrix.cons_val_two]
      ring!
    · refine ⟨![p 0 - p 2, p 1 - p 2, 2 * p 2 + 1], ?_⟩
      ext i
      fin_cases i <;> norm_num [embed, mixed, half, Matrix.cons_val_two] <;> ring!

/-- The enlarged basis multiplies the integer determinant by one half. -/
theorem mixed_det (a b c d : Site) :
    orient (mixed a) (mixed b) (mixed c) (mixed d) = ((orient a b c d : ℤ) : ℝ) / 2 := by
  simp [orient, triple, mixed, Matrix.cons_val_two]
  ring

/-- In reference tetrahedron units every volume from this enlarged lattice is a multiple of one quarter.
-/
theorem mixed_quarters (a b c d : Site) :
    ∃ n : ℕ, tv (mixed a) (mixed b) (mixed c) (mixed d) = (n : ℝ)/4 := by
  refine ⟨(orient a b c d).natAbs, ?_⟩
  -- The basis change contributes one half and the volume convention another.
  rw [tv, mixed_det, abs_div, Int.cast_natAbs, Int.cast_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

/-- The enlarged lattice contains the three face vertices and the centroid.
Their volume shows that the denominator 4 cannot be improved. -/
theorem sharp_quarter :
    (∀ x ∈ ({v, w, z, half} : Set Point), ∃ p, mixed p = x) ∧
    tv v w z half = 1/4 ∧ ¬ ∃ n : ℕ, tv v w z half = n := by
  have hq : tv v w z half = 1/4 := by
    norm_num [tv, orient, triple, v, w, z, half, Matrix.cons_val_two, abs_div]
  refine ⟨?_, hq, ?_⟩
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    -- Use integer sites for the three unit points and the half-shifted origin for the fourth.
    rw [mixed_range]
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨![1,0,0], by ext i; fin_cases i <;> norm_num [embed, v, Matrix.cons_val_two]⟩
    · exact Or.inl ⟨![0,1,0], by ext i; fin_cases i <;> norm_num [embed, w, Matrix.cons_val_two]⟩
    · exact Or.inl ⟨![0,0,1], by ext i; fin_cases i <;> norm_num [embed, z, Matrix.cons_val_two]⟩
    · exact Or.inr ⟨0, by ext; simp [embed]⟩
  -- If the result were integral, four would divide one.
  · rintro ⟨n, hn⟩
    rw [hq] at hn
    have e : (1 : ℝ) = (4 : ℝ) * n := by linarith
    have : 1 = 4 * n := by exact_mod_cast e
    omega

end
end Synergetics.Lattice
