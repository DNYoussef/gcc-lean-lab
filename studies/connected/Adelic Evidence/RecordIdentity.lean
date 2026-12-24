import InformationInRefinement
import BulkRecord

namespace InformationInRefinement
open Observer Observer.Translation Observer.ModularGap Observer.BulkRecord Finset

variable {X Y : Type} [Fintype X] [Fintype Y] (p : Law X) (K : X -> Law Y)

/-- The record's area is exactly the information missing from its first coordinate.
Unoccupied sectors and impossible edge labels contribute zero. -/
theorem record_area :
    residue univ (joint p K).mass Prod.fst Prod.snd = area p K := by
  classical
  unfold residue area entropy
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  have row :
      (univ.filter (fun i : Prod X Y => x = i.1)).sum (joint p K).mass = p.mass x := by
    rw [sum_filter, Fintype.sum_prod_type_right]
    simp [joint, <- mul_sum, Law.total]
  have cell :
      ((univ.filter (fun i : Prod X Y => x = i.1)).filter
        (fun i => y = i.2)).sum (joint p K).mass = p.mass x * (K x).mass y := by
    rw [sum_filter, sum_filter, Fintype.sum_prod_type_right]
    simp [joint]
  dsimp only
  rw [row, cell]
  simp only [joint, Bridge.Entropy.eta]
  by_cases h : p.mass x = 0
  . simp [h]
  rw [div_mul_eq_div_div, div_self h, one_div, Real.log_inv]
  ring

theorem record_chain :
    entropy (joint p K) = entropy p + residue univ (joint p K).mass Prod.fst Prod.snd := by
  rw [record_area, entropy_area]

end InformationInRefinement

#print axioms InformationInRefinement.record_area
#print axioms InformationInRefinement.record_chain
