import Synergetics.Tetravolume

/-!
# What "whole number" volume requires

Claim ids (ledger/status.tsv): syn1_03-C42, syn2_03-C2, explainer_02-C48/C60. Work in
the even-coordinate-sum lattice. After adjoining cell centers we also
allow odd-sum sites and triples with all fractional parts equal to 1/2.
-/
namespace Synergetics.Lattice
noncomputable section

abbrev Site := Fin 3 → ℤ

def embed (p : Site) : Point := fun i => (p i : ℝ)
def fcc (p : Site) : Prop := 2 ∣ p 0 + p 1 + p 2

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
  refine ⟨triple ![a 0,a 1,i] ![b 0,b 1,j] ![c 0,c 1,k], ?_⟩
  have ea : a 2 = 2*i - a 0 - a 1 := by omega
  have eb : b 2 = 2*j - b 0 - b 1 := by omega
  have ec : c 2 = 2*k - c 0 - c 1 := by omega
  simp [triple, ea, eb, ec, Matrix.cons_val_two]
  ring

theorem even_orient {a b c d : Site} (ha : fcc a) (hb : fcc b)
    (hc : fcc c) (hd : fcc d) : 2 ∣ orient a b c d :=
  even_triple (fcc_sub hb ha) (fcc_sub hc ha) (fcc_sub hd ha)

theorem embed_orient (a b c d : Site) :
    orient (embed a) (embed b) (embed c) (embed d) = ((orient a b c d : ℤ) : ℝ) := by
  simp [orient, triple, embed]

/-- Fuller's integer theorem for every lattice tetrahedron, including flat ones. -/
theorem fcc_whole {a b c d : Site} (ha : fcc a) (hb : fcc b)
    (hc : fcc c) (hd : fcc d) :
    ∃ n : ℕ, tv (embed a) (embed b) (embed c) (embed d) = n := by
  obtain ⟨n, hn⟩ := even_orient ha hb hc hd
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
    obtain ⟨m, hm⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨n, hn⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact ⟨m+n, by rw [Finset.sum_insert ha, hm, hn, Nat.cast_add]⟩

/-- Basis for the enlarged lattice. The third input shifts all three components. -/
def mixed (p : Site) : Point :=
  ![(p 0 : ℝ) + p 2 / 2, (p 1 : ℝ) + p 2 / 2, (p 2 : ℝ) / 2]

def half : Point := fun _ => 1/2

/-- The parametrization covers exactly integer and all-half-integer sites. -/
theorem mixed_range (x : Point) :
    (∃ p, mixed p = x) ↔ (∃ p, embed p = x) ∨ (∃ p, embed p + half = x) := by
  constructor
  · rintro ⟨p, rfl⟩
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
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · refine ⟨![p 0 - p 2, p 1 - p 2, 2 * p 2], ?_⟩
      ext i
      fin_cases i <;> norm_num [embed, mixed, Matrix.cons_val_two]
      ring!
    · refine ⟨![p 0 - p 2, p 1 - p 2, 2 * p 2 + 1], ?_⟩
      ext i
      fin_cases i <;> norm_num [embed, mixed, half, Matrix.cons_val_two] <;> ring!

theorem mixed_det (a b c d : Site) :
    orient (mixed a) (mixed b) (mixed c) (mixed d) = ((orient a b c d : ℤ) : ℝ) / 2 := by
  simp [orient, triple, mixed, Matrix.cons_val_two]
  ring

theorem mixed_quarters (a b c d : Site) :
    ∃ n : ℕ, tv (mixed a) (mixed b) (mixed c) (mixed d) = (n : ℝ)/4 := by
  refine ⟨(orient a b c d).natAbs, ?_⟩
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
    rw [mixed_range]
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨![1,0,0], by ext i; fin_cases i <;> norm_num [embed, v, Matrix.cons_val_two]⟩
    · exact Or.inl ⟨![0,1,0], by ext i; fin_cases i <;> norm_num [embed, w, Matrix.cons_val_two]⟩
    · exact Or.inl ⟨![0,0,1], by ext i; fin_cases i <;> norm_num [embed, z, Matrix.cons_val_two]⟩
    · exact Or.inr ⟨0, by ext; simp [embed]⟩
  · rintro ⟨n, hn⟩
    rw [hq] at hn
    have e : (1 : ℝ) = (4 : ℝ) * n := by linarith
    have : 1 = 4 * n := by exact_mod_cast e
    omega

end
end Synergetics.Lattice
