import Bridge.Readout

/-! Exact threshold for noise on the calibrated scalar: the known baseline minus the
raw reading, divided by log t. -/
/-!
What this file proves. For `t > 1`, the calibrated score is the score divided by `log t`.
Equivalently, subtract the raw reading from the known baseline and divide by `log t`.
For 240 unit vectors in R^8 with inner product at most 1/2 between distinct indices, the
values on distinct pairs are exactly 0, 1, 12 and 27. Each occurs (`calibrated_range`).

The interval test itself is independent of the vector family. Suppose the reported value
may be off by an absolute error `a` plus a relative error `r`
times its true value, as in `Observations.Noise`. Then all four values are pairwise
distinguishable iff `2a + r < 1` and `2a + 39r < 15` (`threshold`), for `a, r >= 0`.

Idea of the argument. Apply the error budget to the calibrated value `x`: a report `z` is
admissible when `|z - x| <= a + r x`, with `a, r >= 0`. For two code values `x` and `y` the
closed intervals are disjoint exactly when `|x - y| > 2a + r (x + y)` (`separate`); at
equality they touch and a report at that point is ambiguous. The pair (0, 1) gives `2a + r <
1`; the pair (12, 27) gives `2a + 39r < 15`. These imply the other four pairs. From `a >= 0`
and the second inequality, `r < 5/13`. Then `2a + 12r < 1 + 11r < 12` for the pair (0, 12),
and `2a + 13r < 1 + 12r < 11` for (1, 12); for (0, 27) and (1, 27) the second inequality
gives `2a + 27r < 15 < 27` and `2a + 28r < 15 < 26`.

Route compared with the literature. No published proof was read for this interval
computation.
-/
noncomputable section
namespace Bridge.Resolution
open Observations.Noise Bridge.Geometry Bridge.Readout Real

/-- The four values `0, 1, 12, 27` of the calibrated readout, one for each class of inner
product `-1, -1/2, 0, 1/2` of distinct vectors. -/
def Code (x : ℝ) : Prop := x = 0 ∨ x = 1 ∨ x = 12 ∨ x = 27

/-- `resolvable a r` means that the tolerance intervals of any two distinct code values are disjoint.
Every report allowed for at least one code value then identifies that value uniquely. -/
def resolvable (a r : ℝ) :=
  ∀ x y, Code x → Code y → x ≠ y → ¬ overlap a r x y

/-- For `a, r >= 0`: all four code values are resolvable iff `2a + r < 1` and `2a + 39r < 15`.
Only the pairs (0, 1) and (12, 27) bind: every other pair is separated whenever these two are. -/
theorem threshold {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    resolvable a r ↔ 2*a+r < 1 ∧ 2*a+39*r < 15 := by
  constructor
  -- necessity: apply resolvability to the pairs (0, 1) and (12, 27)
  · intro h
    have u := h 0 1 (Or.inl rfl) (.inr (.inl rfl)) (by norm_num)
    have v := h 12 27 (.inr (.inr (.inl rfl))) (.inr (.inr (.inr rfl))) (by norm_num)
    -- turn each non-overlap into the inequality `2a + r (x + y) < |x - y|`
    rw [separate ha hr le_rfl zero_le_one] at u
    rw [separate ha hr (by norm_num) (by norm_num)] at v
    -- evaluate the absolute values; the two inequalities are the claim (`linarith`)
    norm_num at u v
    constructor <;> linarith
  · rintro ⟨u,v⟩ x y hx hy ne
    -- sufficiency: for each of the twelve ordered pairs of distinct codes, the separation
    -- inequality follows linearly from `2a + r < 1`, `2a + 39r < 15`, `a, r >= 0`; equal codes
    -- are excluded by `x != y`
    rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | (rw [separate ha hr (by norm_num) (by norm_num)]
                                     norm_num
                                     linarith)

variable {I : Type*} [DecidableEq I] [Fintype I] (p : I → Fin 8 → ℝ)

/-- The calibrated score of the pair `(i, j)` at level `t`: the probe score divided by `log t`. -/
def calibrated (i j : I) (t : ℝ) := score p i j t / log t

/-- For an admissible family of 240 vectors and `t > 1`, `y` is the calibrated score of a pair
of distinct vectors iff `y` is a code value `0, 1, 12, 27`. This is `score_range` with the
positive factor `log t` divided out. -/
theorem calibrated_range
    (unit : ∀ i, Synergetics.RationalTrig.q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
    {t : ℝ} (ht : 1 < t) (y : ℝ) :
    (∃ i j, i ≠ j ∧ calibrated p i j t = y) ↔ Code y := by
  -- `log t > 0`, so scaling by it is injective
  have k := (log_pos ht).ne'
  have c (z w : ℝ) : z * log t = w * log t ↔ z = w :=
    ⟨fun e => mul_right_cancel₀ k e, fun e => by rw [e]⟩
  -- clear the division: `score / log t = y` iff `score = y * log t`
  simp only [calibrated,div_eq_iff k]
  -- the possible scores are `0, log t, 12 log t, 27 log t`
  rw [score_range p unit sep size ht]
  -- compare each possible score with `y * log t`: cancelling `log t` turns the four equations
  -- into `y = 0`, `y = 1`, `y = 12`, `y = 27`, which is `Code y`
  have h0 : y * log t = 0 ↔ y = 0 := by simpa using c y 0
  have h1 : y * log t = log t ↔ y = 1 := by simpa using c y 1
  rw [h0,h1,c,c]
  rfl

end Bridge.Resolution
