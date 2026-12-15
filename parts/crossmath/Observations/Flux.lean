import GKResearchBridges

/-!
# What is lost when parallel positive fluxes are pooled?

A and B are total forward and reverse flows. The positive profiles p and q
are normalized separately. Only static, finite observations are used.
-/
noncomputable section
namespace Observations.Flux
open Finset GK Research Real
variable {ι : Type*} (s : Finset ι) (p q : ι → GK.Pos)

def kl := ∑ i ∈ s, (p i).val * (log (p i).val - log (q i).val)

def loss (x y : ℝ) := (x-y)*(log x-log y)

def resolved (A B : ℝ) := ∑ i ∈ s, loss (A*(p i).val) (B*(q i).val)

variable (hp : (∑ i ∈ s, (p i).val) = 1) (hq : (∑ i ∈ s, (q i).val) = 1)
include hp hq

theorem kl_pos : 0 ≤ kl s p q := by
  have h : (∑ i ∈ s, ((p i).val - (q i).val)) ≤ kl s p q := by
    unfold kl
    apply sum_le_sum
    intro i _
    have h := Real.log_le_sub_one_of_pos (div_pos (q i).property (p i).property)
    rw [Real.log_div (q i).property.ne' (p i).property.ne'] at h
    have u := mul_le_mul_of_nonneg_left h (p i).property.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ (p i).property.ne'] at u
    linarith
  rwa [sum_sub_distrib,hp,hq,sub_self] at h

theorem identity {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    resolved s p q A B - loss A B = A * kl s p q + B * kl s q p := by
  have step (i : ι) : loss (A*(p i).val) (B*(q i).val) =
      (A*(p i).val - B*(q i).val)*(log A-log B) +
      A*((p i).val*(log (p i).val-log (q i).val)) +
      B*((q i).val*(log (q i).val-log (p i).val)) := by
    rw [loss,log_mul ha.ne' (p i).property.ne',log_mul hb.ne' (q i).property.ne']
    ring
  unfold resolved
  rw [sum_congr rfl (fun i _ => step i)]
  simp only [sum_add_distrib, ← sum_mul,sum_sub_distrib, ← mul_sum,hp,hq,kl]
  unfold loss
  ring

theorem lower {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    4 * min A B * (∑ i ∈ s, (√((p i).val)-√((q i).val))^2) ≤
      resolved s p q A B - loss A B := by
  have h : 4 * (∑ i ∈ s, (√((p i).val)-√((q i).val))^2) ≤ kl s p q + kl s q p := by
    rw [mul_sum, kl, kl,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    linarith only [sqrt_dissipation (q i) (p i)]
  rw [identity s p q hp hq ha hb, mul_comm 4, mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left h (le_min ha.le hb.le))
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (kl_pos s p q hp hq))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (kl_pos s q p hq hp))

theorem exact_iff {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    resolved s p q A B = loss A B ↔ ∀ i ∈ s, p i = q i := by
  constructor
  · intro e
    have b := lower s p q hp hq ha hb
    rw [e,sub_self] at b
    have pos : 0 < 4 * min A B := mul_pos (by norm_num) (lt_min ha hb)
    intro i hi
    have u : (√((p i).val)-√((q i).val))^2 ≤ 0 := by
      apply le_trans (single_le_sum (s := s)
        (f := fun j => (√((p j).val)-√((q j).val))^2) (fun j _ => sq_nonneg _) hi)
      exact nonpos_of_mul_nonpos_right b pos
    have he := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm u (sq_nonneg _)))
    apply Subtype.ext
    exact (Real.sqrt_inj (p i).property.le (q i).property.le).mp he
  · intro e
    apply sub_eq_zero.mp
    rw [identity s p q hp hq ha hb]
    have a : kl s p q = 0 := sum_eq_zero fun i hi => by simp [e i hi]
    have b : kl s q p = 0 := sum_eq_zero fun i hi => by simp [e i hi]
    rw [a,b,mul_zero,mul_zero,add_zero]

end Observations.Flux

namespace Observations.Messages
open GK Research Finset
variable {ι : Type*} [Fintype ι]

/-- Use unequal radii for the children of a counting-tree update.
Positive weights d let types have different units of tolerated log error. -/
theorem scaled (z : GK.Pos) (x y : ι → GK.Pos) (m d : ι → ℝ)
    (hx : ∀ i, (x i).val ≤ m i) (hy : ∀ i, (y i).val ≤ m i)
    {L e : ℝ} (he : 0 ≤ e)
    (budget : ∑ i, (m i / (1+m i))*d i ≤ L)
    (child : ∀ i, |Real.log (y i).val - Real.log (x i).val| ≤ d i * e) :
    |logMessage z x - logMessage z y| ≤ L * e := by
  apply le_trans (message_error z x y m hx hy)
  apply le_trans _ (mul_le_mul_of_nonneg_right budget he)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_assoc]
  have h : 0 < m i := lt_of_lt_of_le (x i).property (hx i)
  exact mul_le_mul_of_nonneg_left (child i) (by positivity)

/-- A node of type A has three B children with cap 1.
A node of type B has one A child with cap 1/4. -/
theorem two_types (a b c d : ℝ) (ha : a ≤ 3/2 * d) (hb : b ≤ 1/5 * c)
    (e : ℝ) (he : 0 ≤ e) (hc : c ≤ 3*e) (hd : d ≤ e) :
    a ≤ 3*(3/5*e) ∧ b ≤ 3/5*e := by
  constructor <;> linarith

end Observations.Messages
