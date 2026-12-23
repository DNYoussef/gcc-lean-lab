import Frames
import Discovery.Faults

/-! Availability of a replicated binary record. A source inside the
closed past cone is counted as available under ideal causal delivery
and retention. The alternative records are silence and a unit pulse. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Records
open Synergetics.GyroHigher Observer.Frames Discovery
open scoped Classical

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [Fintype I]

def available (src : I -> Prod Real E) (r : Prod Real E) : Finset I :=
  Finset.univ.filter (fun i => reaches (src i) r)

theorem same_records (src : I -> Prod Real E) (r : Prod Real E) (v : Ball E) :
    available (fun i => boost v (src i)) (boost v r) = available src r := by
  ext i
  simp [available,frame_invariant]

theorem causal_trans {p q r : Prod Real E} (pq : reaches p q) (qr : reaches q r) :
    reaches p r := by
  rw [all_clocks] at *
  exact fun v => le_trans (pq v) (qr v)

theorem persistent (src : I -> Prod Real E) {r t : Prod Real E} (later : reaches r t) :
    (available src r).card <= (available src t).card := by
  apply Finset.card_le_card
  intro i h
  simp only [available, Finset.mem_filter] at h
  exact Finset.mem_filter.mpr (And.intro h.1 (causal_trans h.2 later))

variable [DecidableEq I]

omit [Fintype I] in
/-- e erasures, t adversarial corruptions per explanation, unknown
positive gain and relative error strictly below one. -/
theorem fault_threshold (s : Finset I) (e t : Nat) {eps : Real}
    (he : 0 <= eps) (hl : eps < 1) :
    Collision s (fun _ => 0) (fun _ => 1) eps e t <-> s.card <= e + 2*t := by
  rw [collision_iff_trim he (fun _ _ => le_rfl) (fun _ _ => zero_le_one)]
  constructor
  . intro h
    cases h
    rename_i d hd
    refine le_trans (Finset.card_le_card ?_) hd.1
    intro i hi
    by_contra out
    have c := same_support hl (fun _ _ => le_rfl) (fun _ _ => zero_le_one) hd.2
      (Finset.mem_sdiff.mpr (And.intro hi out))
    exact one_ne_zero (c.mp rfl)
  . intro h
    refine Exists.intro s (And.intro h ?_)
    rw [Finset.sdiff_self]
    exact proportional he (fun _ _ => le_rfl) zero_lt_one (by simp)

def knows (src : I -> Prod Real E) (r : Prod Real E) (eps : Real) (e t : Nat) :=
  Not (Collision (available src r) (fun _ => 0) (fun _ => 1) eps e t)

omit [DecidableEq I] in
theorem knowledge_invariant (src : I -> Prod Real E) (r : Prod Real E)
    (eps : Real) (e t : Nat) (v : Ball E) :
    knows (fun i => boost v (src i)) (boost v r) eps e t <-> knows src r eps e t := by
  rw [knows,knows,same_records]

theorem survives (src : I -> Prod Real E) {r q : Prod Real E} (later : reaches r q)
    {eps : Real} (he : 0 <= eps) (hl : eps < 1) (e t : Nat) :
    knows src r eps e t -> knows src q eps e t := by
  rw [knows,knows,fault_threshold _ _ _ he hl,fault_threshold _ _ _ he hl]
  exact fun k lost => k ((persistent src later).trans lost)

/-- Even observers using the very same coordinates can have different
access. A signal is emitted at the origin at time zero. -/
theorem different_access :
    let src : Fin 1 -> Prod Real Real := fun _ => (0,0)
    knows src (1,0) 0 0 0 /\ Not (knows src (1,2) 0 0 0) /\
    knows src (2,2) 0 0 0 := by
  simp only [knows,fault_threshold _ _ _ le_rfl zero_lt_one]
  norm_num [available,reaches,light_cone,Real.norm_eq_abs]

end Observer.Records

#print axioms Observer.Records.same_records
#print axioms Observer.Records.causal_trans
#print axioms Observer.Records.persistent
#print axioms Observer.Records.fault_threshold
#print axioms Observer.Records.knowledge_invariant
#print axioms Observer.Records.survives
#print axioms Observer.Records.different_access
