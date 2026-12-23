import Synergetics.Penrose

/-!
# A geometric progression of accepted Penrose points

Multiplication by 2+3φ = φ⁴ preserves the height-one residue modulo five
and contracts the internal projection by 2+3ψ = ψ⁴. A concrete family
of height-one lifts makes the nonperiodic set unbounded.

A lift can be shifted by a constant integer vector without changing
either projection. Its height then changes by a multiple of five.
Compare [Cotfas2008], p. 3, (9)-(13), and the inflation factor on
p. 4 after Theorem 3. Taking the fourth power of the negative golden
ratio gives the multiplier here and preserves the height class.

Cotfas uses open windows. In `window_chord` the coordinate bounds include their
endpoints. A cube corner therefore supplies a window witness for the first accepted
point in `inflation_points`. The argument constructs one sequence of accepted points.
Its growing first coordinates prove `unbounded` without requiring
an inflation symmetry of the full set.

References
[Cotfas2008] Nicolae Cotfas.
Symmetry properties of Penrose type tilings.
Preprint, version 2, 2008. arxiv:0710.3845
-/
set_option autoImplicit false
namespace Synergetics.Penrose
noncomputable section

/-- A five-coordinate address on the first projection axis, adjusted by a constant integer shift. -/
private def ray (a b c : ℤ) : Lift := ![a+b-c,b-c,-c,-c,b-c]

/-- The constant shift changes height by five times its value and leaves both projections unchanged. -/
private theorem ray_properties (a b c : ℤ) (t : ℝ) :
    height (ray a b c) = a+3*b-5*c ∧ loc t (ray a b c) = (a+t*b,0) := by
  simp [ray,height,loc,project,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]
  constructor <;> ring

/-- Update the two integer coefficients for multiplication by the fourth power of either quadratic root.
-/
private theorem step (a b : ℤ) {t : ℝ} (ht : t^2=t+1) :
    ((↑(2*a+3*b) : ℝ)+t*↑(3*a+5*b)) = (a+t*b)*(2+3*t) := by
  push_cast
  nlinarith [congrArg (fun v => v*(b:ℝ)) ht]

/-- Choose a single integer address of height one for both the expanding power and its contracting
conjugate. -/
private theorem lift_powers (n : ℕ) :
    ∃ a b c : ℤ, a+3*b-5*c=1 ∧
      (a:ℝ)+phi*b = (2+3*phi)^n ∧ (a:ℝ)+psi*b = (2+3*psi)^n := by
  induction n with
  | zero => exact ⟨1,0,0,by norm_num⟩
  | succ n ih =>
    obtain ⟨a,b,c,h,k,g⟩ := ih
    -- Adjust the diagonal shift to keep height exactly one as the two coefficients change.
    refine ⟨2*a+3*b,3*a+5*b,c+2*a+3*b,by omega,?_,?_⟩
    · rw [step a b quadratic.1, k,pow_succ]
    · rw [step a b quadratic.2, g,pow_succ]

/-- Interpolate from the center of the height-one simplex to its first coordinate vertex. -/
private def chord (u : ℝ) : Fin 5 → ℝ :=
  ![(1+4*u)/5,(1-u)/5,(1-u)/5,(1-u)/5,(1-u)/5]

/-- The full unit parameter interval gives valid cube witnesses along the internal first axis. -/
private theorem window_chord {u : ℝ} (h : 0 ≤ u) (k : u ≤ 1) :
    (∀ i, 0 ≤ chord u i ∧ chord u i ≤ 1) ∧ height (chord u) = 1 ∧
    project psi (chord u) = (u,0) := by
  refine ⟨?_,?_,?_⟩
  -- Check the five coordinate bounds before computing height and projection.
  · intro i
    fin_cases i <;> simp [chord] <;> constructor <;> linarith
  · simp [height,chord,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]
    ring
  · ext <;> simp [project,chord,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four]; ring

/-- Every nonnegative power of the physical multiplier occurs on the first coordinate axis. -/
theorem inflation_points (n : ℕ) : ((2+3*phi)^n,0) ∈ vertices := by
  obtain ⟨a,b,c,h,e,g⟩ := lift_powers n
  have h₁ := (ray_properties a b c phi).1.trans h
  -- The conjugate multiplier is a fourth power between zero and one.
  have h₂ : 2+3*psi = psi^4 := by
    rw [show 4 = 2*2 by decide,pow_mul,quadratic.2]
    nlinarith [quadratic.2]
  have g₀ : 0 ≤ 2+3*psi := by rw [h₂]; positivity
  have g₁ : 2+3*psi ≤ 1 := by
    rw [h₂,show 4 = 2*2 by decide,pow_mul]
    exact pow_le_one₀ (sq_nonneg _) (by linarith [quadratic.2,conjugates.2.2])
  -- Use its power as the chord parameter and the same coefficients in the two projections.
  obtain ⟨w,l,s⟩ := window_chord (pow_nonneg g₀ n) (pow_le_one₀ g₀ g₁)
  refine ⟨ray a b c, ?_,by rw [(ray_properties _ _ _ _).2,e]⟩
  change accepted _
  refine ⟨h₁.ge,le_trans h₁.le (by decide),_,w,?_,?_⟩
  · rw [l,h₁]; norm_num
  · rw [s,(ray_properties _ _ _ _).2,g]

/-- The accepted points have arbitrarily large first coordinate. -/
theorem unbounded (R : ℝ) : ∃ x ∈ vertices, R < x.1 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt R (by linarith [conjugates.1] : 1 < 2+3*phi)
  exact ⟨_,inflation_points n,hn⟩

end
end Synergetics.Penrose
