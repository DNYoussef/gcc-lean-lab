import GroupedRecords

namespace InformationInRefinement
open Finset Observer.BulkRecord
open scoped Classical

variable {X A B : Type} (s : Finset X) (p : X -> Real) (S : X -> A) (T : X -> B)
    (hp : forall x, Membership.mem s x -> 0 < p x)
    (refines : forall x y, Membership.mem s x -> Membership.mem s y -> T x = T y -> S x = S y)

include hp refines in
/-- The finer observation removes exactly its residual uncertainty given the coarser one.
    Here id observes the entire site. The weights need not be normalized. -/
theorem endpoint_residue :
    residue s p S id - residue s p T id = residue s p S T := by
  unfold residue
  rw [<- sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  have nested {C D : Type} (U : X -> C) (V : X -> D)
      (h : forall y, Membership.mem s y -> V x = V y -> U x = U y) :
      ((s.filter fun y => U x = U y).filter fun y => V x = V y) =
        s.filter fun y => V x = V y := by
    ext y
    simp only [mem_filter]
    exact Iff.intro (fun a => And.intro a.1.1 a.2)
      (fun a => And.intro (And.intro a.1 (h y a.1 a.2)) a.2)
  have pos {C : Type} (U : X -> C) : 0 < (s.filter fun y => U x = U y).sum p := by
    apply sum_pos (fun y hy => hp y (mem_filter.mp hy).1)
    exact Exists.intro x (mem_filter.mpr (And.intro hx rfl))
  dsimp only
  rw [nested S id (fun _ _ e => congrArg S e), nested T id (fun _ _ e => congrArg T e),
      nested S T (fun y hy => refines x y hx hy),
      Real.log_div (pos S).ne' (pos id).ne', Real.log_div (pos T).ne' (pos id).ne',
      Real.log_div (pos S).ne' (pos T).ne']
  ring

include refines in
theorem endpoint_area (ht : s.sum p = 1) :
    residue s p S id - residue s p T id =
      area (marginal s p S hp ht) (conditional s p S T hp) := by
  rw [grouped_area]
  exact endpoint_residue s p S T hp refines

open Synergetics.FCC Synergetics.FCC.Refinement

theorem crystal_endpoint {m : Nat} (hm : 0 < m) (t : Nat) (law : Point -> Real)
    (positive : forall x, Membership.mem (sites m) x -> 0 < law x)
    (total : (sites m).sum law = 1) :
    let gap := residue (sites m) law (paint m t) id - residue (sites m) law key id
    And (gap = area (marginal (sites m) law (paint m t) positive total)
      (conditional (sites m) law (paint m t) key positive))
      (And (0 < gap <-> t < depth m) (gap = 0 <-> depth m <= t)) := by
  have finer : forall x y, Membership.mem (sites m) x -> Membership.mem (sites m) y ->
      key x = key y -> paint m t x = paint m t y := by
    intro x y hx hy e
    have a := (covers m x).mp hx
    exact invariant a ((orbit_iff_key_all hm a ((covers m y).mp hy)).mpr e) t
  dsimp only
  refine And.intro (endpoint_area _ _ _ _ positive finer total) ?_
  rw [endpoint_residue _ _ _ _ positive finer]
  have h := orbit_threshold hm t _ _ (covers m) positive
  have hn := (residue_spec _ _ (paint m t) key positive).1
  exact And.intro ((lt_iff_le_and_ne.trans (and_iff_right hn)).trans
    (ne_comm.trans ((not_congr h).trans not_le))) h

end InformationInRefinement

#print axioms InformationInRefinement.endpoint_residue
#print axioms InformationInRefinement.endpoint_area
#print axioms InformationInRefinement.crystal_endpoint
