import Bridge.Entropy
import Mathlib.Tactic.FunProp

/-! Scalar optimization of the tangent bound in Project13-Entropy-Lean,
src/Reprice.lean. The arithmetic tangent is an input here. The cost
improvement replaces the square-root correction, never adds to it.

The optimization in `reprice` is the finite logarithmic case of Liero,
Mielke and Savare, https://arxiv.org/pdf/1508.07941#page=19, Example
2.5 and Theorem 2.7, formula (2.46). Use masses u against reference
masses c. The uniform tangent hypothesis itself forces positive
reference mass wherever u is positive. Supremum and attainment
must be distinguished when u vanishes. -/
set_option autoImplicit false
noncomputable section
namespace Bridge.Repricing
open Real Filter
open scoped Topology

def cost (u c : Real) := c - u - u * log (c/u)

/-- Compared with the square-root penalty, the improvement is strict
at every positive mismatched coordinate. -/
theorem strict {u c : Real} (hu : 0 < u) (hc : 0 < c) (ne : Ne u c) :
    Entropy.residual u c < cost u c := by
  have diff : Ne (sqrt c / sqrt u) 1 := by
    intro e
    have h := (div_eq_one_iff_eq (sqrt_pos.mpr hu).ne').mp e
    exact ne (by rw [<- sq_sqrt hu.le, <- sq_sqrt hc.le,h])
  have h := log_lt_sub_one_of_pos (by positivity : 0 < sqrt c / sqrt u) diff
  rw [log_div (by positivity) (by positivity), log_sqrt hc.le, log_sqrt hu.le] at h
  have k : u * (sqrt c / sqrt u) = sqrt u * sqrt c := by
    rw [<- mul_div_assoc, div_eq_iff (sqrt_pos.mpr hu).ne']
    linear_combination -(sqrt c)*sq_sqrt hu.le
  have t := mul_lt_mul_of_pos_left h hu
  rw [mul_sub u (_ / sqrt u) 1,k] at t
  unfold Entropy.residual cost
  rw [log_div hc.ne' hu.ne']
  linarith only [t,sq_sqrt hu.le,sq_sqrt hc.le]

theorem dominates {u c : Real} (hu : 0 <= u) (hc : 0 <= c) (support : 0 < u -> 0 < c) :
    Entropy.residual u c <= cost u c := by
  rcases hu.eq_or_lt with z | pos
  . rw [<- z]
    simp [Entropy.residual,cost,sq_sqrt hc]
  by_cases eq : u = c
  . rw [<- eq]
    simp [Entropy.residual,cost,pos.ne']
  exact (strict pos (support pos) eq).le

/-- Free repricing at each coordinate. At zero rank the optimum may
only be approached, so take exp(-t) down to zero on those coordinates. -/
theorem reprice {I : Type} [Fintype I] {u c : I -> Real} {D B : Real}
    (hu : forall i, 0 <= u i) (hc : forall i, 0 <= c i)
    (tangent : forall t : I -> Real, D <= B + Finset.univ.sum
      (fun i => u i*t i + c i*(exp (-t i)-1))) :
    D + Finset.univ.sum (fun i => cost (u i) (c i)) <= B := by
  classical
  have support (i : I) (pos : 0 < u i) : 0 < c i := by
    by_contra! bad
    have zero := le_antisymm bad (hc i)
    let t := fun j => if j = i then (D-B-1)/u i else 0
    have h := tangent t
    rw [Finset.sum_eq_single i] at h
    . have v : u i * ((D-B-1)/u i) = D-B-1 := by field_simp
      simp only [t, if_true, zero, zero_mul, add_zero, v] at h
      linarith
    . intro j _ ne
      simp [t,ne]
    . simp
  let f := fun e : Real => B + Finset.univ.sum (fun i => c i * e)
  have cf : Continuous f := by unfold f; fun_prop
  rw [show B = f 0 by simp [f]]
  apply ge_of_tendsto (cf.continuousWithinAt (s := Set.Ioi 0) (x := 0))
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0 < e at he
  let t := fun i => if u i = 0 then -log e else log (c i/u i)
  have one (i : I) :
      u i*t i + c i*(exp (-t i)-1) + cost (u i) (c i) <= c i * e := by
    rcases (hu i).eq_or_lt with z | pos
    . simp [t, <- z, cost, exp_log he]
      linarith
    have cp := support i pos
    have k : c i * exp (-t i) = u i := by
      rw [exp_neg, show t i = log (c i/u i) by simp [t,pos.ne'], exp_log (by positivity)]
      field_simp
    unfold cost
    rw [mul_sub, k, show t i = log (c i/u i) by simp [t,pos.ne']]
    linarith only [mul_nonneg (hc i) he.le]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => one i)
  rw [Finset.sum_add_distrib] at h
  unfold f
  linarith only [tangent t,h]

end Bridge.Repricing
#print axioms Bridge.Repricing.strict
#print axioms Bridge.Repricing.dominates
#print axioms Bridge.Repricing.reprice
