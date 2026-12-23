import Synergetics.WalkTwoWalls
import Synergetics.WalkFaces
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact increment and tail comparison for a diagonal wall

Projecting onto the (1,1,1) axis, one letter changes half-height by
-1, 0, 1 with multiplicities 3, 6, 3. Moving the wall by one layer gives
3^n times a binomial coefficient from row 2n+1 of Pascal's triangle.

Raising the wall by one newly admits exactly the words whose largest
half-height equals the new slack. For another derivation, pair
the steps of a simple symmetric walk and give each pair three
colors. Its four sign patterns give the required three, six,
three multiplicities. A bound of twice the slack at even times
allows one extra unit at odd times. Subtracting two hitting
probabilities from [AvenaEtAl2016], Theorem 1.12, (1.43), then
gives the adjacent binomial entries behind `diagonal_increment`.

The proof here uses the wall recurrence and Pascal's identity.
The strict comparison `loss_ratio` also needs the stated
arithmetic bound on the factor, slack and length.

References
[AvenaEtAl2016] Luca Avena, Markus Heydenreich, Frank den Hollander, Evgeny Verbitskiy and
Willem van Zuijlen.
Random Walks.
Leiden University lecture notes, 2016.
-/
set_option autoImplicit false
namespace Synergetics.FCC.History.Scalar
open TwoWalls (topRec)

/-- Count the words gained when the diagonal threshold increases from the preceding integer. -/
private noncomputable def gap (n a : ℕ) : ℤ :=
  (stay n (top (a : ℤ)) : ℤ) - stay n (top ((a : ℤ)-1))

/-- Two applications of Pascal's identity combine three entries with weights one, two and one. -/
private theorem pascal (r j : ℕ) :
    Nat.choose (r+2) (j+2) =
      Nat.choose r j + 2 * Nat.choose r (j+1) + Nat.choose r (j+2) := by
  rw [Nat.choose_succ_succ',Nat.choose_succ_succ',Nat.choose_succ_succ']
  rw [show j + 1 + 1 = j + 2 by omega]; omega

/-- The negative wall excludes the starting point at every length. -/
private theorem zero_wall (n : ℕ) : stay n (top (-1)) = 0 :=
  stay_fail _ _ (by simp only [top,H]; omega)

/-- The exact gain in the number of surviving walks when the diagonal
wall is moved from layer a-1 to layer a. The upper half of Pascal's
triangle makes the formula work even when the layer is out of reach. -/
theorem diagonal_increment (n a : ℕ) :
    (stay n (top (a : ℤ)) : ℤ) - stay n (top ((a : ℤ)-1)) =
      3^n * (Nat.choose (2*n+1) (n+1+a) : ℤ) := by
  change gap n a = _
  induction n generalizing a with
  | zero =>
    cases a with
    | zero =>
      norm_num [gap, zero_wall, stay_zero (top 0) (by simp [top,H])]
    | succ a =>
      have t := Nat.choose_eq_zero_of_lt (n := 2*0+1) (k := 0+1+(a+1)) (by omega)
      rw [gap,t,stay_zero _ (by simp only [top,H]; omega),
        stay_zero _ (by simp only [top,H]; omega)]
      simp
  | succ n ih =>
    -- The lowest level needs its own recurrence because the preceding wall excludes the start.
    cases a with
    | zero =>
      have e : gap (n+1) 0 = 3 * (3 * gap n 0 + gap n 1) := by
        simp only [gap,Nat.cast_zero,Nat.cast_one,zero_sub,zero_add,sub_self,zero_wall]
        have r := topRec n 0 (by omega)
        norm_num [zero_wall] at r
        omega
      rw [e,ih,ih,show 2*(n+1)+1 = 2*n+1+2 by omega,
        show n+1+1+0 = n+2 by omega,pascal,Nat.choose_symm_half]
      push_cast
      ring
    | succ a =>
      -- At positive slack subtract successive wall recurrences and combine by two Pascal steps.
      have e : gap (n+1) (a+1) = 3 * (gap n a + 2 * gap n (a+1) + gap n (a+2)) := by
        simp only [gap,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,add_sub_cancel_right,
          show (a : ℤ)+2-1 = (a:ℤ)+1 by omega,
          show (a:ℤ)+2 = (a:ℤ)+1+1 by omega]
        have r := topRec n (a:ℤ) (by omega)
        have s := topRec n ((a:ℤ)+1) (by omega)
        rw [add_sub_cancel_right] at s
        omega
      rw [e,ih,ih,ih,show 2*(n+1)+1 = 2*n+1+2 by omega,
        show n+1+1+(a+1) = n+1+a+2 by omega,pascal,
        show n+1+(a+1)=n+1+a+1 by omega, show n+1+(a+2)=n+1+a+2 by omega]
      push_cast
      ring

/-- A wall at least as high as the step budget admits all twelve choices at every round. -/
private theorem wall_full {n : ℕ} {h : ℤ} (hh : (n:ℤ) ≤ h) :
    stay n (top h) = 12^n := by
  induction n generalizing h with
  | zero => exact stay_zero _ (by simp only [top,H]; omega)
  | succ n ih =>
    rw [topRec n h (by omega),ih (by omega),ih (by omega),ih (by omega),pow_succ]
    omega


/-- Under the arithmetic bound the earlier increment exceeds the specified multiple of the next one. -/
private theorem gap_lt {n a : ℕ} {k : ℤ} (ha : a+1 < n)
    (hr : (k+1)*((n:ℤ)-a-1) ≤ 2*(n:ℤ)+1) :
    k * gap n (a+2) < gap n (a+1) := by
  -- Relate the adjacent binomial entries before multiplying by the positive common factor.
  have e := Nat.choose_succ_right_eq (2*n+1) (n+1+(a+1))
  rw [show n+1+(a+1)+1 = n+1+(a+2) by omega] at e
  have ec := congrArg (Nat.cast : ℕ → ℤ) e
  have c : 0 < (Nat.choose (2*n+1) (n+1+(a+2)) : ℤ) := by
    exact_mod_cast Nat.choose_pos (by omega : n+1+(a+2) ≤ 2*n+1)
  simp only [Nat.cast_mul] at ec
  rw [show ((2*n+1-(n+1+(a+1)):ℕ) : ℤ) = (n:ℤ)-a-1 by omega,
      show ((n+1+(a+2):ℕ) : ℤ) = (n:ℤ)+a+3 by omega] at ec
  have bound : k * ((n:ℤ)-a-1) < (n:ℤ)+a+3 := by linarith
  have u := mul_lt_mul_of_pos_left bound c
  rw [ec] at u
  rw [← mul_assoc,mul_comm _ k] at u
  have z := lt_of_mul_lt_mul_right u (show 0 ≤ (n:ℤ)-a-1 by omega)
  unfold gap
  rw [diagonal_increment,diagonal_increment,mul_left_comm]
  exact mul_lt_mul_of_pos_left z (by positivity)

/-- Sum the adjacent increment comparison from the final wall inward to compare the excluded tails. -/
private theorem compare_loss {n a : ℕ} {k : ℤ}
    (ha : a < n) (hk : 0 ≤ k)
    (hr : (k+1)*((n:ℤ)-a-1) ≤ 2*(n:ℤ)+1) :
    k * (12^n - (stay n (top ((a:ℤ)+1)) : ℤ)) < 12^n - (stay n (top (a:ℤ)) : ℤ) := by
  -- End at the first wall that admits all words.
  by_cases endpt : a+1 = n
  · have last := diagonal_increment n (a+1)
    rw [endpt,show n+1+n = 2*n+1 by omega, Nat.choose_self,
      show (n:ℤ)-1 = (a:ℤ) by omega,wall_full le_rfl] at last
    rw [wall_full (by omega)]
    push_cast at last ⊢
    have z : 0 < (3:ℤ)^n := by positivity
    nlinarith
  -- Step inward by combining the next tail comparison with the adjacent increment bound.
  · have az : a+1 < n := by omega
    have hr' : (k+1)*((n:ℤ)-((a+1:ℕ):ℤ)-1) ≤ 2*(n:ℤ)+1 :=
      (mul_le_mul_of_nonneg_left (by omega : (n:ℤ)-((a+1:ℕ):ℤ)-1 ≤ (n:ℤ)-a-1)
        (by omega : 0 ≤ k+1)).trans hr
    have step := compare_loss az hk hr'
    have diff := gap_lt az hr
    simp only [gap,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      show (a:ℤ)+2-1 = (a:ℤ)+1 by omega,add_sub_cancel_right,
      show (a:ℤ)+1+1 = (a:ℤ)+2 by omega] at step diff
    linarith only [step,diff]
termination_by n-a

/-- k times the loss at h+1 is strictly below the loss at h.
For k > 0 the new loss is less than 1/k of the original. -/
theorem loss_ratio {n : ℕ} {h : ℤ} {k : ℤ} (hh : 0 ≤ h) (hn : h < n) (hk : 0 ≤ k)
    (hr : (k+1)*(n-h-1) ≤ 2*(n:ℤ)+1) :
    k * (12^(n) - (stay n (top (h+1)) : ℤ)) < 12^n - (stay n (top h) : ℤ) := by
  lift h to ℕ using hh
  exact compare_loss (by omega : h < n) hk hr

end Synergetics.FCC.History.Scalar
