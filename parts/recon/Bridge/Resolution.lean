import Bridge.Readout

/-! Exact threshold for noise on the calibrated scalar, after subtracting
the known baseline and dividing by log t. -/
noncomputable section
namespace Bridge.Resolution
open Observations.Noise Bridge.Geometry Bridge.Readout Real

def Code (x : ℝ) : Prop := x = 0 ∨ x = 1 ∨ x = 12 ∨ x = 27

def resolvable (a r : ℝ) :=
  ∀ x y, Code x → Code y → x ≠ y → ¬ overlap a r x y

theorem threshold {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    resolvable a r ↔ 2*a+r < 1 ∧ 2*a+39*r < 15 := by
  constructor
  · intro h
    have u := h 0 1 (Or.inl rfl) (.inr (.inl rfl)) (by norm_num)
    have v := h 12 27 (.inr (.inr (.inl rfl))) (.inr (.inr (.inr rfl))) (by norm_num)
    rw [separate ha hr le_rfl zero_le_one] at u
    rw [separate ha hr (by norm_num) (by norm_num)] at v
    norm_num at u v
    constructor <;> linarith
  · rintro ⟨u,v⟩ x y hx hy ne
    rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | (rw [separate ha hr (by norm_num) (by norm_num)]
                                     norm_num
                                     linarith)

variable {I : Type*} [DecidableEq I] [Fintype I] (p : I → Fin 8 → ℝ)

def calibrated (i j : I) (t : ℝ) := score p i j t / log t

theorem calibrated_range
    (unit : ∀ i, Synergetics.RationalTrig.q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)
    {t : ℝ} (ht : 1 < t) (y : ℝ) :
    (∃ i j, i ≠ j ∧ calibrated p i j t = y) ↔ Code y := by
  have k := (log_pos ht).ne'
  have c (z w : ℝ) : z * log t = w * log t ↔ z = w :=
    ⟨fun e => mul_right_cancel₀ k e, fun e => by rw [e]⟩
  simp only [calibrated,div_eq_iff k]
  rw [score_range p unit sep size ht]
  have h0 : y * log t = 0 ↔ y = 0 := by simpa using c y 0
  have h1 : y * log t = log t ↔ y = 1 := by simpa using c y 1
  rw [h0,h1,c,c]
  rfl

end Bridge.Resolution
