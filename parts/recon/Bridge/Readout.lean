import Bridge.Geometry

/-! Reducing a calibrated experiment to one readout, and noise tolerance
for the resulting interaction. Errors are charged to the interaction
after subtraction. -/
noncomputable section
namespace Bridge.Readout
open Probes Geometry Observations.Contacts Observations.Noise Synergetics.RationalTrig
  Synergetics.RationalTrig.Kissing Finset Real
variable {I : Type*} [DecidableEq I] [Fintype I] (p : I → Fin 8 → ℝ)
  (unit : ∀ i, q (p i) = 1) (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2)
  (size : Fintype.card I = 240)

include unit sep size

theorem single (i j : I) {a : ℝ} (ha : 0 ≤ a) :
    read (neighbors p) i j a 0 =
      240 * log 56 + 56 * (log (56+a) - log 56) := by
  have z (k : I) : readRow (neighbors p k) i j a 0 =
      log 56 + (if p i ⬝ᵥ p k = 1/2 then log (56+a) - log 56 else 0) := by
    have r : (neighbors p k).card = 56 := (optimal_distribution p unit sep size k).2.2.2
    rw [readRow_eq _ _ _ ha le_rfl,r]
    have hi : i ∈ neighbors p k ↔ p i ⬝ᵥ p k = 1/2 := by
      simp [neighbors, dotProduct_comm (p i) (p k)]
    simp only [hi,ite_self,add_zero]
    split_ifs <;> norm_num
  have u := (optimal_distribution p unit sep size i).2.2.2
  unfold Kissing.multiplicity at u
  simp only [Probes.read,z,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,u,card_univ,size]
  norm_num

theorem double (i j : I) {t : ℝ} (ht : 1 < t) :
    read (neighbors p) i j (56*t) (56*(t^2-1)) =
      240 * log 56 + 56 * (log (56+56*t) - log 56) +
      56 * (log (56+56*(t^2-1)) - log 56) - (common p i j : ℝ) * log t := by
  have z := contact_score p unit sep size i j ht
  have u : 0 ≤ 56*(t^2-1) := by nlinarith
  have r : read (neighbors p) i j 0 (56*(t^2-1)) =
      read (neighbors p) j i (56*(t^2-1)) 0 := by
    apply sum_congr rfl
    intro k _
    rw [readRow_eq _ _ _ le_rfl u,readRow_eq _ _ _ u le_rfl]
    simp only [ite_self, add_zero]
  rw [score,interaction,r,single p unit sep size i j (by linarith),
    single p unit sep size j i u,single p unit sep size i j le_rfl] at z
  rw [add_zero] at z
  linarith only [z]

theorem single_query_iff (i j k l : I) (ne : i ≠ j) (ne' : k ≠ l) {t : ℝ} (ht : 1 < t) :
    read (neighbors p) i j (56*t) (56*(t^2-1)) =
    read (neighbors p) k l (56*t) (56*(t^2-1)) ↔
    p i ⬝ᵥ p j = p k ⬝ᵥ p l := by
  rw [double p unit sep size i j ht, double p unit sep size k l ht,
    ← recover_gram p unit sep size i j k l ne ne' ht,
    contact_score p unit sep size i j ht, contact_score p unit sep size k l ht]
  constructor <;> intro h <;> linarith

/-- Each possible off-diagonal class actually occurs. -/
theorem score_range {t : ℝ} (ht : 1 < t) (y : ℝ) :
    (∃ i j, i ≠ j ∧ score p i j t = y) ↔
    y = 0 ∨ y = log t ∨ y = 12*log t ∨ y = 27*log t := by
  constructor
  · rintro ⟨i,j,h,rfl⟩
    rw [contact_score p unit sep size i j ht]
    rcases table p unit sep size i j h with a|a|a|a <;> norm_num [a.2]
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨ha,hb,hc,hd⟩ := optimal_distribution p unit sep size i
  have find (x : ℝ) (hx : x < 1) (hx' : 0 < Kissing.multiplicity p i x) :
      ∃ j, i ≠ j ∧ p i ⬝ᵥ p j = x := by
    obtain ⟨j,hj⟩ := card_pos.mp hx'
    have qj := (mem_filter.mp hj).2
    refine ⟨j,?_,qj⟩
    rintro rfl
    have z : p i ⬝ᵥ p i = 1 := unit i
    linarith
  have H (x : ℝ) (hx : x < 1) (hx' : 0 < Kissing.multiplicity p i x) :
      ∃ i j, i ≠ j ∧ score p i j t = Discovery.Code240.tally x * log t := by
    obtain ⟨j,ne,jx⟩ := find x hx hx'
    refine ⟨i,j,ne,?_⟩
    rw [contact_score p unit sep size i j ht, ← jx]
    rcases table p unit sep size i j ne with a|a|a|a <;>
      norm_num [a.1,a.2, Discovery.Code240.tally]
  rintro (rfl|rfl|rfl|rfl)
  · have zz := H (-1) (by norm_num) (by omega)
    norm_num [Discovery.Code240.tally] at zz
    exact zz
  · have zz := H (-1/2) (by norm_num) (by omega)
    norm_num [Discovery.Code240.tally] at zz
    exact zz
  · have zz := H 0 (by norm_num) (by omega)
    norm_num [Discovery.Code240.tally] at zz
    exact zz
  · have zz := H (1/2) (by norm_num) (by omega)
    norm_num [Discovery.Code240.tally] at zz
    exact zz

end Bridge.Readout
