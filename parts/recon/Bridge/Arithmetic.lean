import Bridge.Equivalence
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib

/-! A simultaneous arithmetic probe. Select one odd prime greater than the
row size per requested pair. One vector of strictly positive integer inputs
works for every row family, without knowing the incidence relation. -/
noncomputable section
namespace Bridge.Arithmetic
open Finset Real Bridge.Probes
variable {I J T : Type*} [DecidableEq I] [Fintype J] [Fintype T]

def output (S : J → Finset I) (z : I → ℕ) := ∏ j, ∑ k ∈ S j, z k

omit [DecidableEq I] in
theorem real_reading [Fintype I] (S : J → Finset I) (ne : ∀ j, (S j).Nonempty)
    (z : I → ℕ) (pos : ∀ i, 0 < z i) :
    log (output S z) = Equivalence.field S (fun i => log (z i)) := by
  have row (j : J) : 0 < ∑ k ∈ S j, (z k : ℝ) :=
    sum_pos (fun i _ => Nat.cast_pos.mpr (pos i)) (ne j)
  simp only [output,Nat.cast_prod,Nat.cast_sum,Equivalence.field,GK.Maslov.smoothMax,
    div_one,one_mul,exp_log (Nat.cast_pos.mpr (pos _))]
  exact log_prod (fun j _ => (row j).ne')

theorem sum_congruent {f g : I → ℕ} {m : ℕ} (h : ∀ i, f i ≡ g i [MOD m]) (s : Finset I) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD m] := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Nat.ModEq.refl 0
  | @insert i s n ih => rw [sum_insert n,sum_insert n]; exact (h i).add ih

omit [Fintype J] in
theorem valuation_product {p : ℕ} [Fact p.Prime] (f : J → ℕ) (h : ∀ i, 0 < f i)
    (s : Finset J) : padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s n ih =>
    rw [prod_insert n,sum_insert n,padicValNat.mul (h i).ne'
      (prod_pos (fun j _ => h j)).ne',ih]

theorem valuation_one {p z d : ℕ} (hp : p.Prime) (hz : 0 < z) (hd : ¬p ∣ d)
    (h : z ≡ p*d [MOD p^2]) : padicValNat p z = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have t : p ∣ z := (h.dvd_iff (by simp [pow_two])).mpr (dvd_mul_right _ _)
  have u : ¬ p^2 ∣ z := by
    intro e
    have f := (h.dvd_iff dvd_rfl).mp e
    rw [pow_two,Nat.mul_dvd_mul_iff_left hp.pos] at f
    exact hd f
  have a := (padicValNat_dvd_iff_le (p := p) (n := 1) hz.ne').mp (by simpa using t)
  rw [padicValNat_dvd_iff_le hz.ne'] at u
  omega

def bump (d p : ℕ) (a b k : I) : ℕ :=
  (if k = a then d*(p-1) else 0) + (if k = b then d*(p-1) else 0)

theorem row_count {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (odd : 2 < p) (large : d < p)
    (a b : I) (z : I → ℕ) (pos : ∀ i, 0 < z i)
    (enc : ∀ i, z i ≡ 2 + bump d p a b i [MOD p^2]) (s : Finset I) (sz : s.card = d) :
    padicValNat p (∑ i ∈ s, z i) = if a ∈ s ∧ b ∈ s then 1 else 0 := by
  have c := sum_congruent enc s
  simp only [bump,sum_add_distrib,sum_ite_eq',sum_const,smul_eq_mul,sz] at c
  have u : ¬ p ∣ d := fun y => (not_le.mpr large) (Nat.le_of_dvd hd y)
  have v : ¬ p ∣ 2 := fun y => (not_le.mpr odd) (Nat.le_of_dvd (by decide) y)
  have realpos : 0 < ∑ i ∈ s, z i := sum_pos (fun i _ => pos i) (card_pos.mp (sz.symm ▸ hd))
  have jp : ¬ p ∣ p+1 := by
    intro f
    have e := (Nat.dvd_add_right (dvd_refl p)).mp f
    exact hp.not_dvd_one e
  have eq : d*2+d*(p-1)=d*(p+1) := by
    rw [← mul_add]; congr 1; omega
  have eq' : d*2+(d*(p-1)+d*(p-1))=p*(2*d) := by
    have r : p = p-1+1 := by omega
    conv_rhs => lhs; rw [r]
    ring
  have ex := c.dvd_iff (show p ∣ p^2 by simp [pow_two])
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> simp only [ha,hb,and_self,ite_true,
      and_false,false_and,ite_false,zero_add,add_zero] at c ex ⊢
  · rw [eq'] at c
    exact valuation_one hp realpos (by rw [hp.dvd_mul]; tauto) c
  · apply padicValNat.eq_zero_of_not_dvd
    rw [ex,eq,hp.dvd_mul]; tauto
  · apply padicValNat.eq_zero_of_not_dvd
    rw [ex,eq,hp.dvd_mul]; tauto
  · apply padicValNat.eq_zero_of_not_dvd
    rw [ex,hp.dvd_mul]; tauto

theorem one_prime {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (odd : 2 < p) (large : d < p)
    (a b : I) (z : I → ℕ) (pos : ∀ i, 0 < z i)
    (enc : ∀ i, z i ≡ 2 + bump d p a b i [MOD p^2])
    (S : J → Finset I) (reg : ∀ j, (S j).card = d) :
    padicValNat p (output S z) = shared S a b := by
  letI : Fact p.Prime := ⟨hp⟩
  have h (j : J) : 0 < ∑ k ∈ S j, z k :=
    sum_pos (fun k _ => pos k) (card_pos.mp (by rw [reg]; exact hd))
  rw [output, valuation_product _ h]
  simp only [row_count hd hp odd large a b z pos enc _ (reg _),sum_boole,shared,Nat.cast_id]

/-- The quantifier order is essential. z is selected before any S is given. -/
theorem pack {d : ℕ} (hd : 0 < d) (a b : T → I) (P : T → ℕ)
    (prime : ∀ t, (P t).Prime) (odd : ∀ t, 2 < P t) (large : ∀ t, d < P t)
    (inj : Function.Injective P) :
    ∃ z : I → ℕ, (∀ k, 0 < z k ∧ z k < 2 + ∏ t, (P t)^2) ∧
      ∀ (S : J → Finset I), (∀ j, (S j).card = d) →
        ∀ t, padicValNat (P t) (output S z) = shared S (a t) (b t) := by
  let s (t : T) := (P t)^2
  have pos : ∀ t ∈ (univ : Finset T), s t ≠ 0 := fun t _ => pow_ne_zero _ (prime t).ne_zero
  have cop : Set.Pairwise (↑(univ : Finset T)) (Function.onFun Nat.Coprime s) := by
    intro i _ j _ ne
    exact Nat.Coprime.pow 2 2 ((Nat.coprime_primes (prime i) (prime j)).mpr (inj.ne ne))
  let z (k : I) := Nat.chineseRemainderOfFinset (fun t => bump d (P t) (a t) (b t) k) s univ pos cop
  refine ⟨fun k => 2 + (z k).val,fun k => ⟨by dsimp; omega,?_⟩,?_⟩
  · exact Nat.add_lt_add_left (Nat.chineseRemainderOfFinset_lt_prod _ s pos cop) 2
  · intro S reg t
    exact one_prime hd (prime t) (odd t) (large t) (a t) (b t) _ (fun k => by dsimp; omega)
      (fun k => (Nat.ModEq.refl 2).add ((z k).property t (mem_univ t))) S reg

end Bridge.Arithmetic
