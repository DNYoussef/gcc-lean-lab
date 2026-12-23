import Records

/-! Classical response selection with multiple calls, after Adlam and Kent
(arXiv:1509.04226, Theorem 2, condition 2). No quantum systems are modeled. -/
set_option autoImplicit false
noncomputable section
namespace Observer.RelativityInfo
open Finset Observer.Frames Synergetics.GyroHigher
open scoped Classical

variable {I E : Type} [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace Real E]
  (call reply : I -> Prod Real E)

/-- Every nonempty group has a reply that can see every call in the group. -/
def covers (s : Finset I) : Prop :=
  forall t : Finset I, HasSubset.Subset t s -> t.Nonempty ->
    Exists fun i => Membership.mem t i /\
      forall j, Membership.mem t j -> reaches (call j) (reply i)

/-- Response marginals. Inserting an invisible call leaves the response
probability at i unchanged. An uncalled site never responds. -/
structure Policy (s : Finset I) (p : I -> Finset I -> Real) : Prop where
  valid : forall i t, Membership.mem s i -> 0 <= p i t /\ p i t <= 1
  silent : forall i t, Membership.mem s i -> Not (Membership.mem t i) -> p i t = 0
  blind : forall i j t, Membership.mem s i -> Membership.mem s j ->
    Not (reaches (call j) (reply i)) -> p i (insert j t) = p i t
  total : forall t : Finset I, HasSubset.Subset t s -> t.Nonempty -> s.sum (fun i => p i t) = 1

/-- Pair configurations with and without one invisible call. -/
private theorem cancel (t : Finset I) (j : I) (hj : Membership.mem t j)
    (f : Finset I -> Real) (h : forall u, f (insert j u) = f u) :
    t.powerset.sum (fun u => (-1 : Real)^u.card * f u) = 0 := by
  conv_lhs => lhs; rw [<- insert_erase hj]
  rw [sum_powerset_insert (notMem_erase j t), <- sum_add_distrib]
  apply sum_eq_zero
  intro u hu
  have out : Not (Membership.mem u j) :=
    fun hju => notMem_erase j t (mem_powerset.mp hu hju)
  rw [card_insert_of_notMem out, pow_succ, h]
  ring

/-- Necessity uses only marginal locality, support and normalization.
Alternating signs replace the deterministic parity count. -/
theorem necessary {s : Finset I} {p : I -> Finset I -> Real}
    (hp : Policy call reply s p) : covers call reply s := by
  intro t sub ne
  by_contra fail
  have each (i : I) (hi : Membership.mem t i) :
      t.powerset.sum (fun u => (-1 : Real)^u.card * p i u) = 0 := by
    have miss : Not (forall j, Membership.mem t j -> reaches (call j) (reply i)) :=
      fun h => fail (Exists.intro i (And.intro hi h))
    push Not at miss
    cases miss
    rename_i j hj
    exact cancel t j hj.1 (p i) (fun u => hp.blind i j u (sub hi) (sub hj.1) hj.2)
  let gap (u : Finset I) := (1 : Real) - t.sum (fun i => p i u)
  have zero : t.powerset.sum (fun u => (-1 : Real)^u.card * gap u) = 0 := by
    simp only [gap, mul_sub, mul_sum, sum_sub_distrib]
    cases ne
    rename_i j hj
    rw [cancel t j hj (fun _ => 1) (fun _ => rfl),sum_comm,sum_eq_zero each,sub_zero]
  rw [sum_eq_single (Finset.empty : Finset I)] at zero
  . have all := sum_eq_zero (s := t) (f := fun i => p i (Finset.empty : Finset I))
      (fun i hi => hp.silent i _ (sub hi) (notMem_empty i))
    simp [gap, all] at zero
  . intro u hu non
    have ut := mem_powerset.mp hu
    have eq : t.sum (fun i => p i u) = 1 := by
      rw [sum_subset sub (fun i hi out => hp.silent i u hi (fun h => out (ut h)))]
      exact hp.total u (ut.trans sub) (nonempty_iff_ne_empty.mpr non)
    simp [gap,eq]
  . exact fun h => False.elim (h (mem_powerset.mpr (empty_subset t)))

/-- Remove a fully informed site and give it lowest priority. -/
theorem sufficient (s : Finset I) (h : covers call reply s) :
    Exists fun p => Policy call reply s p /\
      forall i t, p i t = 0 \/ p i t = 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    . refine Exists.intro (fun _ _ => 0) (And.intro ?_ (by simp))
      constructor <;> simp
    cases h s (Subset.refl s) hs
    rename_i k hsees
    have hk := hsees.1
    have sees := hsees.2
    cases ih (s.erase k) (erase_ssubset hk)
      (fun t sub ne => h t (sub.trans (erase_subset k s)) ne)
    rename_i p hpd
    have hp := hpd.1
    have det := hpd.2
    let q (i : I) (t : Finset I) : Real :=
      if i = k then (if t = {k} then 1 else 0) else p i (t.erase k)
    refine Exists.intro q (And.intro ?_ ?_)
    . constructor
      . intro i t hi
        by_cases eq : i = k
        . simp only [q, if_pos eq]
          split <;> simp
        . simpa only [q, if_neg eq] using hp.valid i (t.erase k) (mem_erase.mpr (And.intro eq hi))
      . intro i t hi out
        by_cases eq : i = k
        . subst i
          have ne : Ne t {k} := by intro he; apply out; simp [he]
          simp [q,ne]
        . simp only [q, if_neg eq]
          exact hp.silent i _ (mem_erase.mpr (And.intro eq hi)) (fun ht => out (mem_erase.mp ht).2)
      . intro i j t hi hj unseen
        have diff : Ne i k := by intro e; subst i; exact unseen (sees j hj)
        simp only [q, if_neg diff]
        by_cases eq : j = k
        . subst j
          simp
        . rw [erase_insert_of_ne eq]
          exact hp.blind i j _ (mem_erase.mpr (And.intro diff hi))
            (mem_erase.mpr (And.intro eq hj)) unseen
      . intro t sub ne
        rw [<- sum_erase_add _ _ hk]
        have rest : (s.erase k).sum (fun i => q i t) =
            (s.erase k).sum (fun i => p i (t.erase k)) := by
          apply sum_congr rfl
          intro i hi
          simp only [q, if_neg (mem_erase.mp hi).1]
        rw [rest]
        rcases (t.erase k).eq_empty_or_nonempty with empty | some
        . have one := ((erase_eq_empty_iff t k).mp empty).resolve_left ne.ne_empty
          have z := sum_eq_zero (s := s.erase k) (f := fun i => p i (t.erase k))
            (fun i hi => hp.silent i _ hi (by simp [empty]))
          rw [z]
          simp [q,one]
        . have diff : Ne t {k} := by intro e; simp [e] at some
          rw [hp.total _ (erase_subset_erase k sub) some]
          simp [q,diff]
    . intro i t
      by_cases eq : i = k
      . simp only [q, if_pos eq]
        split <;> simp
      . simpa only [q, if_neg eq] using det i (t.erase k)

theorem criterion (s : Finset I) :
    (Exists fun p => Policy call reply s p) <-> covers call reply s := by
  constructor
  . intro ex
    cases ex
    rename_i p hp
    exact necessary call reply hp
  . intro h
    cases sufficient call reply s h
    rename_i p hp
    exact Exists.intro p hp.1

theorem invariant (v : Ball E) (s : Finset I) :
    (Exists fun p => Policy (fun i => boost v (call i)) (fun i => boost v (reply i)) s p) <->
      Exists fun p => Policy call reply s p := by
  simp only [criterion,covers,frame_invariant]

end Observer.RelativityInfo

#print axioms Observer.RelativityInfo.necessary
#print axioms Observer.RelativityInfo.sufficient
#print axioms Observer.RelativityInfo.criterion
#print axioms Observer.RelativityInfo.invariant
