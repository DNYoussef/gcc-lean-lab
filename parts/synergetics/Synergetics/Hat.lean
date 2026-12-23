import Synergetics.Goldberg
import Synergetics.Inflation

/-!
# The geometric obstruction in the Hat argument

Smith, Myers, Kaplan and Goodman-Strauss, An aperiodic monotile, Section 3.
We formalize the period-vector calculation from balanced strips. Extracting
those strips from all possible geometric Hat tilings is a separate problem.

An even triangular lattice norm has two even coordinates. Dividing
them by two removes a factor of four. In particular, doubling a
positive norm cannot give another norm. The same descent works
in `obstruction` with any odd multipliers.

In [SmithEtAl2024], Section 3, pp. 21-25, the map from chevron
periods to comet periods must scale area by two thirds. The strip
conditions force a similarity. In `no_hat_period` three linear
constraints, the area ratio and both lattice lengths are inputs.
The contradiction rules out that collection of data. The proof
that tilings would supply the data remains in the paper.

References
[SmithEtAl2024] D. Smith, Joseph Samuel Myers, Craig S. Kaplan and Chaim Goodman-Strauss.
An aperiodic monotile.
Combinatorial Theory 4 (1), article 6, 2024. doi:10.5070/C64163843
-/
set_option autoImplicit false
namespace Synergetics.Hat

/-- The same integral quadratic form as the Goldberg triangulation number. -/
def tri (a b : ℤ) : ℤ := a^2+a*b+b^2

/-- On natural coordinates the integer norm equals the Goldberg index. -/
theorem goldberg (h k : ℕ) : tri h k = (Goldberg.index h k : ℤ) := by
  simp [tri,Goldberg.index]

/-- An even norm is four times the norm at the halved coordinates. -/
private theorem halve {a b : ℤ} (h : 2 ∣ tri a b) :
    ∃ u v : ℤ, tri a b = 4*tri u v := by
  have e : tri a b % 2 = 0 := Int.emod_eq_zero_of_dvd h
  have h₀ : a%2 = 0 ∨ a%2 = 1 := by omega
  have h₁ : b%2 = 0 ∨ b%2 = 1 := by omega
  -- Check the four parity pairs. Only two even coordinates survive.
  have p : a%2 = 0 ∧ b%2 = 0 := by
    simp only [tri,sq,Int.add_emod,Int.mul_emod,Int.emod_emod] at e
    rcases h₀ with h₀|h₀ <;> rcases h₁ with h₁|h₁ <;>
      rw [h₀,h₁] at e <;> norm_num at e
    omega
  -- Divide each coordinate by two and factor out four.
  obtain ⟨u,rfl⟩ := Int.dvd_of_emod_eq_zero p.1
  obtain ⟨v,rfl⟩ := Int.dvd_of_emod_eq_zero p.2
  exact ⟨u,v,by unfold tri; ring⟩

/-- Completing the square bounds the integer norm below by zero. -/
private theorem norm_nonneg (a b : ℤ) : 0 ≤ tri a b := by
  unfold tri
  nlinarith [sq_nonneg (a+b),sq_nonneg a,sq_nonneg b]

/-- Descent by powers of four. An odd multiplier on each side is harmless. -/
theorem obstruction (s t : ℤ) (hs : s%2 = 1) (ht : t%2 = 1)
    (a b x y : ℤ) (pos : 0 < tri a b) : s*tri x y ≠ 2*t*tri a b := by
  suffices ∀ n : ℕ, ∀ a b x y : ℤ, tri a b < n → 0 < tri a b →
      s*tri x y ≠ 2*t*tri a b from
    this ((tri a b).toNat+1) a b x y (by omega) pos
  intro n
  -- Induct on a strict upper bound for the positive norm.
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro a b x y h p e
    -- The first odd multiplier forces the left norm to be even.
    have even₁ : 2 ∣ tri x y := by
      have m := congrArg (fun z : ℤ => z%2) e
      simp only [Int.mul_emod,hs,Int.emod_emod] at m
      norm_num at m
      omega
    obtain ⟨u,v,k⟩ := halve even₁
    have e' : t*tri a b = 2*(s*tri u v) := by rw [k] at e; linarith
    -- After dividing out one factor of two, apply the same argument on the right.
    have even₂ : 2 ∣ tri a b := by
      have m := congrArg (fun z : ℤ => z%2) e'
      simp only [Int.mul_emod,ht,Int.emod_emod] at m
      norm_num at m
      omega
    -- Both norms lose a factor of four, so the new positive norm lies below the smaller bound.
    obtain ⟨i,j,l⟩ := halve even₂
    apply ih i j u v (by omega) (by omega)
    rw [k,l] at e
    linarith

/-- Twice a positive Goldberg index cannot be a Goldberg index. -/
theorem no_double (x y h k : ℕ) (hp : 0 < Goldberg.index h k) :
    Goldberg.index x y ≠ 2*Goldberg.index h k := by
  intro e
  have eq := obstruction 1 1 (by decide) (by decide) h k x y
    (by rw [goldberg]; exact_mod_cast hp)
  rw [goldberg,goldberg] at eq
  apply eq
  rw [e]
  push_cast
  ring

/-- Counting the repeated orientations in a periodic fundamental region. -/
theorem kite_balance {a b c : ℕ} (e₁ : 2*a+b+c = a+2*b+c)
    (e₂ : a+2*b+c = a+b+2*c) : a = b ∧ b = c := by omega

/-- In a family of parallel strips, the two cases advance 2,1 layers
before contraction and 0,1 after it. The common displacement and the
global 1:2 mixture force contraction by a half along the strip normal. -/
theorem strip_balance {I : Type*} [Fintype I] [Nonempty I] (a b : I → ℕ)
    {m n : ℕ} (before : ∀ i, 2*a i+b i=m) (after : ∀ i, b i=n)
    (mix : 2*∑ i, a i = ∑ i, b i) : 2*n = m := by
  -- Add the strip counts over the whole finite family.
  have k : Fintype.card I * (2*n) = Fintype.card I * m := by
    calc
      _ = ∑ _i : I, (n+n) := by simp [two_mul]
      _ = (∑ i, b i) + ∑ i, b i := by simp [after,Finset.sum_add_distrib,mul_add]
      _ = ∑ i, (2*a i+b i) := by rw [Finset.sum_add_distrib,← Finset.mul_sum,mix]
      _ = _ := by simp [before]
  -- A nonempty family lets us cancel its size.
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos k

noncomputable section

/-- Coordinates in a basis of two unit strip normals meeting at 120 degrees. -/
def lengthSq (x y : ℝ) := x^2-x*y+y^2

/-- The three equal normal components of the linear map force a similarity.
Its squared scale is the determinant. -/
theorem strip_similarity {A B C D : ℝ}
    (u : 2*A-C=1) (v : 2*D-B=1) (w : A+B+C+D=1) (x y : ℝ) :
    lengthSq (A*x+B*y) (C*x+D*y) = (A*D-B*C)*lengthSq x y := by
  -- Eliminate three matrix entries with the three normal constraints.
  have hB : B = 1-2*A := by linarith
  have hC : C = 2*A-1 := by linarith
  have hD : D = 1-A := by linarith
  rw [hB,hC,hD]
  unfold lengthSq
  ring

/-- No positive period can realize the chevron/comet contraction data.
The triangular grids have squared spacings 3 and 1. The area ratio is 2/3. -/
theorem no_hat_period {A B C D x y : ℝ} {a b c d : ℤ}
    (u : 2*A-C=1) (v : 2*D-B=1) (w : A+B+C+D=1) (area : 3*(A*D-B*C)=2)
    (nz : 0 < lengthSq x y)
    (chevron : lengthSq x y = 3*tri a b)
    (comet : lengthSq (A*x+B*y) (C*x+D*y) = tri c d) : False := by
  -- Substitute the two lattice lengths into the similarity equation.
  have eq := strip_similarity u v w x y
  rw [comet,chevron] at eq
  have p : 0 < (tri a b : ℝ) := by linarith
  -- The area ratio cancels the factor of three from the chevron lattice.
  have k : (tri c d:ℝ) = 2*tri a b := by
    linarith [congrArg (fun z : ℝ => z * (tri a b:ℝ)) area]
  -- Transfer the forbidden doubling back to the integers.
  apply obstruction 1 1 (by decide) (by decide) a b c d (by exact_mod_cast p)
  simp only [one_mul,mul_one]
  exact_mod_cast k

end
end Synergetics.Hat
