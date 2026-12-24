import Endpoint
import NestedDistance

namespace Reading
open Finset InformationInRefinement Observer.BulkRecord
open scoped Classical

variable {X A B : Type} (D : DistanceLaws)

section
variable [Fintype X] [Nonempty X] (f : X -> A) (g : X -> B)

/-- The fine report is the second coordinate of the grouped record. -/
theorem distance_residue (refines : forall x y, f x = f y -> g x = g y) :
    (D.d f g)^2 = residue univ (fun _ => 1 / (Fintype.card X : Real)) g f := by
  have hn : 0 < (Fintype.card X : Real) := Nat.cast_pos.mpr Fintype.card_pos
  rw [nested_distance D f g refines]
  unfold H avg residue
  rw [<- sub_div, <- sum_sub_distrib, sum_div]
  apply sum_congr rfl
  intro x _
  have same : ((univ.filter fun y => g x = g y).filter fun y => f x = f y) = fiber f x := by
    ext y
    simp only [fiber, mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp (refines x y)
  have pos {C : Type} (u : X -> C) : 0 < ((fiber u x).card : Real) :=
    Nat.cast_pos.mpr (card_pos.mpr (Exists.intro x (by simp [fiber])))
  dsimp only
  rw [same, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_div_mul_right _ _ (div_pos one_pos hn).ne']
  change (surprise f x - surprise g x) / _ = _ * Real.log ((fiber g x).card / ((fiber f x).card : Real))
  rw [surprise, surprise, Real.log_div hn.ne' (pos f).ne', Real.log_div hn.ne' (pos g).ne',
    Real.log_div (pos g).ne' (pos f).ne']
  ring

theorem distance_area (refines : forall x y, f x = f y -> g x = g y) :
    let p := fun _ : X => 1 / (Fintype.card X : Real)
    let hn : 0 < (Fintype.card X : Real) := Nat.cast_pos.mpr Fintype.card_pos
    let hp : forall x, Membership.mem univ x -> 0 < p x := fun _ _ => div_pos one_pos hn
    let ht : univ.sum p = 1 := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self hn.ne']
    (D.d f g)^2 = area (marginal univ p g hp ht) (conditional univ p g f hp) := by
  dsimp only
  rw [grouped_area, distance_residue D f g refines]

end

theorem distance_on (s : Finset X) [Nonempty s] (f : X -> A) (g : X -> B)
    (refines : forall x y, Membership.mem s x -> Membership.mem s y -> f x = f y -> g x = g y) :
    (D.d (fun x : s => f x) (fun x : s => g x))^2 =
      residue s (fun _ => 1 / (s.card : Real)) g f := by
  rw [distance_residue D (fun x : s => f x) (fun x : s => g x)
    (fun x y => refines x y x.property y.property)]
  simp only [residue, Fintype.card_coe, sum_filter, <- sum_coe_sort s]

open Synergetics.FCC Synergetics.FCC.Refinement

private theorem occupied (m : Nat) : Nonempty (sites m) := by
  have h := card_pos.mp (Nat.cast_pos.mp (card_pos_real m))
  exact h.to_subtype

theorem crystal_distance {m : Nat} (hm : 0 < m) (t : Nat) :
    letI := occupied m
    (D.d (fun x : sites m => key x) (fun x : sites m => paint m t x))^2 =
      residue (sites m) (uniform m) (paint m t) key := by
  letI := occupied m
  apply distance_on D (sites m) key (paint m t)
  intro x y hx hy e
  have a := (covers m x).mp hx
  exact invariant a ((orbit_iff_key_all hm a ((covers m y).mp hy)).mpr e) t

theorem crystal_area {m : Nat} (hm : 0 < m) (t : Nat) :
    letI := occupied m
    let hp : forall x, Membership.mem (sites m) x -> 0 < uniform m x :=
      fun _ _ => div_pos one_pos (card_pos_real m)
    (D.d (fun x : sites m => key x) (fun x : sites m => paint m t x))^2 =
      area (marginal (sites m) (uniform m) (paint m t) hp (uniform_total m))
        (conditional (sites m) (uniform m) (paint m t) key hp) := by
  dsimp only
  rw [grouped_area]
  exact crystal_distance D hm t

theorem crystal_threshold {m : Nat} (hm : 0 < m) (t : Nat) :
    letI := occupied m
    let d := D.d (fun x : sites m => key x) (fun x : sites m => paint m t x)
    And (0 < d <-> t < depth m) (d = 0 <-> depth m <= t) := by
  letI := occupied m
  let d := D.d (fun x : sites m => key x) (fun x : sites m => paint m t x)
  have hz : d^2 = 0 <-> depth m <= t := by
    unfold d
    rw [crystal_distance D hm t]
    exact (uniform_threshold hm t).2
  have z : d = 0 <-> depth m <= t := (sq_eq_zero_iff.symm.trans hz)
  have h : 0 <= d := D.nonneg _ _
  exact And.intro ((lt_iff_le_and_ne.trans (and_iff_right h)).trans
    (ne_comm.trans ((not_congr z).trans not_le))) z

#print axioms distance_residue
#print axioms distance_area
#print axioms distance_on
#print axioms crystal_distance
#print axioms crystal_area
#print axioms crystal_threshold

end Reading

