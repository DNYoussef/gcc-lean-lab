import Bridge.Probes
import Observations.Contacts
import Observations.Noise
import Discovery.Kernels

noncomputable section
namespace Bridge.Geometry
open Probes Observations.Contacts Synergetics.RationalTrig
  Synergetics.RationalTrig.Kissing Finset Real

variable {I : Type*} [Fintype I] [DecidableEq I] (p : I → Fin 8 → ℝ)
  (unit : ∀ i, q (p i) = 1) (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2)
  (size : Fintype.card I = 240)

theorem shared_contact (i j : I) : shared (neighbors p) i j = common p i j := by
  unfold shared common
  congr 1
  ext k
  simp [neighbors, dotProduct_comm (p k) (p i), dotProduct_comm (p k) (p j)]

def score (i j : I) (t : ℝ) :=
  interaction (neighbors p) i j (56*t) (56*(t^2-1))

include unit sep size

theorem contact_score (i j : I) {t : ℝ} (ht : 1 < t) :
    score p i j t = (common p i j : ℝ)*log t := by
  have z := programmed (neighbors p) (d := 56) (by decide)
    (fun r => (optimal_distribution p unit sep size r).2.2.2) i j ht
  rw [shared_contact] at z
  norm_num at z
  exact z

theorem recover_gram (a b c d : I) (ab : a ≠ b) (cd : c ≠ d) {t : ℝ} (ht : 1 < t) :
    score p a b t = score p c d t ↔ p a ⬝ᵥ p b = p c ⬝ᵥ p d := by
  have cancel (x y : ℝ) : x * log t = y * log t ↔ x = y :=
    ⟨fun e => mul_right_cancel₀ (Real.log_pos ht).ne' e, fun e => by rw [e]⟩
  rw [contact_score p unit sep size a b ht, contact_score p unit sep size c d ht,
    cancel, Nat.cast_inj,
    ← remaining p unit sep size a b ab, ← remaining p unit sep size c d cd]
  exact recover p unit sep size a b c d ab cd

theorem recover_orbit (a b c d : I) (ab : a ≠ b) (cd : c ≠ d) {t : ℝ} (ht : 1 < t) :
    score p a b t = score p c d t ↔
    ∃ f : Equiv.Perm I, f a = c ∧ f b = d ∧ ∀ x y, p (f x) ⬝ᵥ p (f y) = p x ⬝ᵥ p y := by
  rw [recover_gram p unit sep size a b c d ab cd ht]
  exact optimal_pair_orbits p unit sep size a b c d

/-- An orthogonality probe loses the sign of the inner product. -/
def orth (i : I) := univ.filter fun j => p i ⬝ᵥ p j = 0

theorem orth_score (i j : I) {t : ℝ} (ht : 1 < t) :
    interaction (orth p) i j (126*t) (126*(t^2-1)) =
    Discovery.Code240.orthoTally (p i ⬝ᵥ p j)*log t := by
  have z := programmed (orth p) (d := 126) (by decide)
    (fun r => (optimal_distribution p unit sep size r).2.2.1) i j ht
  norm_num at z
  rw [z, ← Discovery.Code240.hits_ortho p unit sep size i j]
  have e : shared (orth p) i j =
      (univ.filter fun k => p i ⬝ᵥ p k = 0 ∧ p j ⬝ᵥ p k = 0).card := by
    unfold shared
    congr 1
    ext k
    simp [orth, dotProduct_comm (p k) (p i), dotProduct_comm (p k) (p j)]
  simp only [e, Discovery.Code240.hits, Discovery.Code240.adj, ite_mul, one_mul, zero_mul,
    ← ite_and, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem same_orth (i j k : I) (neg : p i ⬝ᵥ p j = -(1/2)) (pos : p i ⬝ᵥ p k = 1/2)
    {t : ℝ} (ht : 1 < t) :
    interaction (orth p) i j (126*t) (126*(t^2-1)) =
    interaction (orth p) i k (126*t) (126*(t^2-1)) ∧ score p i j t ≠ score p i k t := by
  constructor
  · rw [orth_score p unit sep size i j ht, orth_score p unit sep size i k ht]
    norm_num [Discovery.Code240.orthoTally,neg,pos]
  · have d : p i ⬝ᵥ p i = 1 := unit i
    rw [Ne, recover_gram p unit sep size i j i k
      (by rintro rfl; linarith) (by rintro rfl; linarith) ht]
    linarith

end Bridge.Geometry
