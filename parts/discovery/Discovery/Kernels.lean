import Discovery.Green
import Observations.Contacts

/-! Resistance certificates using only row counts, antipodes, and common
neighbor counts on any 240-point optimal code in dimension eight. -/
noncomputable section
namespace Discovery.Code240
open Finset Synergetics.RationalTrig Synergetics.RationalTrig.Kissing Observations.Contacts
open Discovery.Green
variable {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → Fin 8 → ℝ) (h : ∀ i, q (p i) = 1)
    (sep : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) (size : Fintype.card I = 240)

def adj (t : ℝ) (i k : I) : ℝ := if p i ⬝ᵥ p k = t then 1 else 0

omit [Fintype I] [DecidableEq I] in
theorem adj_sym (t : ℝ) (i k : I) : adj p t i k = adj p t k i := by
  unfold adj
  rw [dotProduct_comm]

omit [Fintype I] [DecidableEq I] in
theorem adj_nn (t : ℝ) (i k : I) : 0 ≤ adj p t i k := by
  unfold adj
  split <;> norm_num

def hits (t : ℝ) (i k : I) : ℝ := ∑ l, adj p t i l * adj p t k l

omit [DecidableEq I] in
private theorem hits_count (t : ℝ) (i k : I) :
    hits p t i k = ((univ.filter fun l => p i ⬝ᵥ p l = t ∧ p k ⬝ᵥ p l = t).card : ℝ) := by
  simp only [hits,adj,ite_mul,one_mul,zero_mul,← ite_and,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

omit [DecidableEq I] in
theorem degree (t : ℝ) (i : I) :
    (∑ k, adj p t i k) = (Kissing.multiplicity p i t : ℝ) := by
  simp only [adj,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Kissing.multiplicity]

def tally (x : ℝ) : ℝ :=
  if x = 1 then 56 else if x = 1/2 then 27 else if x = 0 then 12 else
    if x = -1/2 then 1 else 0

def orthoTally (x : ℝ) : ℝ :=
  126-72*(1-x^2)+(if x = 0 then 6 else 0)

omit [Fintype I] in
theorem delta_eq (i k : I) (unit : ∀ i, q (p i) = 1)
    (dist : ∀ i j, i ≠ j → p i ⬝ᵥ p j ≤ 1/2) : delta i k = adj p 1 i k := by
  by_cases e : i = k
  · subst k
    have a : p i ⬝ᵥ p i = 1 := unit i
    simp [delta,adj,a]
  · have a : p i ⬝ᵥ p k ≠ 1 := by linarith [dist i k e]
    simp [delta,adj,a,e]

include h sep size in
omit [DecidableEq I] in
theorem hits_contact (i k : I) : hits p (1/2) i k = tally (p i ⬝ᵥ p k) := by
  rw [hits_count]
  by_cases ne : i = k
  · subst k
    have self : p i ⬝ᵥ p i = 1 := h i
    have e := (optimal_distribution p h sep size i).2.2.2
    simp only [and_self,self,tally,if_true]
    exact_mod_cast e
  change (common p i k : ℝ) = _
  rcases table p h sep size i k ne with a|a|a|a <;> norm_num [a.1,a.2,tally]

include h sep size in
omit [DecidableEq I] in
theorem hits_ortho (i k : I) : hits p 0 i k = orthoTally (p i ⬝ᵥ p k) := by
  rw [hits_count]
  exact optimal_common p h sep size i k

structure Coeff where
  x : ℝ
  y : ℝ
  z : ℝ
  r : ℝ

def kernel (t : ℝ) (c : Coeff) (opp : I → I) (i k : I) : ℝ :=
  c.x*delta i k + c.y*delta (opp i) k + c.z*adj p t i k + c.r*adj p t (opp i) k

def value (t : ℝ) (c : Coeff) (s : ℝ) : ℝ :=
  c.x*(if s=1 then 1 else 0) + c.y*(if -s=1 then 1 else 0) +
    c.z*(if s=t then 1 else 0) + c.r*(if -s=t then 1 else 0)

def action (t d : ℝ) (c : Coeff) (count : ℝ → ℝ) (s : ℝ) : ℝ :=
  d*value t c s -
    (c.x*(if s=t then 1 else 0) + c.y*(if -s=t then 1 else 0) + c.z*count s + c.r*count (-s))

variable (opp : I → I) (neg : ∀ i, p (opp i) = -p i)
include h sep neg

omit [Fintype I] in
theorem kernel_eval (t : ℝ) (c : Coeff) (i k : I) :
    kernel p t c opp i k = value t c (p i ⬝ᵥ p k) := by
  rw [kernel,delta_eq p i k h sep,delta_eq p (opp i) k h sep]
  simp only [adj,neg,neg_dotProduct,value]

omit [Fintype I] in
theorem drop_eval (t : ℝ) (c : Coeff) (i k : I) :
    drop (kernel p t c opp) i k = 2*(value t c 1-value t c (p i ⬝ᵥ p k)) := by
  have unit (a : I) : p a ⬝ᵥ p a = 1 := h a
  simp only [drop,kernel_eval p h sep opp neg,unit,dotProduct_comm (p k) (p i)]
  ring

theorem lap_eval (t d : ℝ) (c : Coeff) (count : ℝ → ℝ)
    (row : ∀ k, (∑ l, adj p t k l) = d)
    (hit : ∀ i k, hits p t i k = count (p i ⬝ᵥ p k)) (i k : I) :
    lap (adj p t) (kernel p t c opp i) k = action t d c count (p i ⬝ᵥ p k) := by
  have u (j : I) : (∑ l, adj p t k l * delta j l) = adj p t j k := by
    simp only [delta,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq]
    exact adj_sym p t k j
  have v (j : I) : (∑ l, adj p t k l * adj p t j l) = count (p j ⬝ᵥ p k) := by
    change hits p t k j = _
    rw [hit,dotProduct_comm]
  have m (r : ℝ) (f : I → ℝ) :
      (∑ l, adj p t k l * (r*f l)) = r*(∑ l, adj p t k l*f l) := by
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  have out : (∑ l, adj p t k l * kernel p t c opp i l) =
      c.x*adj p t i k + c.y*adj p t (opp i) k +
        c.z*count (p i ⬝ᵥ p k) + c.r*count (p (opp i) ⬝ᵥ p k) := by
    simp only [kernel,mul_add,sum_add_distrib]
    rw [m _ (delta i),m _ (delta (opp i)),m _ (adj p t i),m _ (adj p t (opp i)),u,u,v,v]
  simp only [lap,mul_sub,sum_sub_distrib,← sum_mul,row,out]
  simp only [kernel_eval p h sep opp neg,
    action,adj,neg,neg_dotProduct]

end Discovery.Code240
