import Directional
import Survey

/-! Finite two-axis designs. Causal access is ideal delivery and retention
of calibrated slots. A boost acts on events, not on the apparatus labels. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Directional
open Finset Observer.Records Observer.Frames Observer.Gravity QuantumInfo.Born
open Synergetics.GyroHigher
variable {I : Type} [DecidableEq I]

def first (m : I -> Bool) (i : I) : Real := if m i then 1 else 0
def second (m : I -> Bool) (i : I) : Real := if m i then 0 else 1
def error (m : I -> Bool) (r u : Real) (i : I) := if m i then r else u
def slots (s : Finset I) (m : I -> Bool) (v : Bool) :=
  s.filter (fun i => m i = v)

omit [DecidableEq I] in
/-- Each axis must survive the faults by itself. A diagonal difference
can still hide inside the rectangle of overlapping error bars. -/
theorem axes_iff (s : Finset I) (m : I -> Bool) (e t : Nat)
    {r u d : Real} (hr : 0 <= r) (hu : 0 <= u) (hd : 0 < d) :
    covers s (first m) (second m) (error m r u) e t d <->
      e + 2*t < (slots s m true).card /\ e + 2*t < (slots s m false).card /\
      (2*r)^2 + (2*u)^2 < d^2 := by
  constructor
  . intro h
    have right := h d 0 (by ring)
    have up := h 0 d (by ring)
    refine And.intro (lt_of_lt_of_le right (card_le_card ?_))
      (And.intro (lt_of_lt_of_le up (card_le_card ?_)) ?_)
    . intro i hi
      have k := mem_filter.mp hi
      refine mem_filter.mpr (And.intro k.1 ?_)
      cases v : m i
      . have := k.2
        simp [error,first,second,v] at this
        linarith
      rfl
    . intro i hi
      have k := mem_filter.mp hi
      refine mem_filter.mpr (And.intro k.1 ?_)
      cases v : m i
      . rfl
      have := k.2
      simp [error,first,second,v] at this
      linarith
    by_contra! far
    have impossible := outward h hd far
    unfold clears at impossible
    have empty : (s.filter (fun i =>
        2*error m r u i < abs (2*r*first m i + 2*u*second m i))) = ({} : Finset I) := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have k := (mem_filter.mp hi).2
      cases v : m i <;>
        simp [error,first,second,v,abs_of_nonneg hr,abs_of_nonneg hu] at k
    rw [empty,card_empty] at impossible
    omega
  intro h a b eq
  by_cases ha : 2*r < abs a
  . apply lt_of_lt_of_le h.1
    apply card_le_card
    intro i hi
    have k := mem_filter.mp hi
    exact mem_filter.mpr (And.intro k.1 (by simpa [error,first,second,k.2] using ha))
  have hb : 2*u < abs b := by
    by_contra! small
    have x := mul_self_le_mul_self (abs_nonneg a) (le_of_not_gt ha)
    have y := mul_self_le_mul_self (abs_nonneg b) small
    rw [<- sq,sq_abs] at x y
    nlinarith only [x,y,h.2.2,eq]
  apply lt_of_lt_of_le h.2.1
  apply card_le_card
  intro i hi
  have k := mem_filter.mp hi
  exact mem_filter.mpr (And.intro k.1 (by simpa [error,first,second,k.2] using hb))

/-- One fixed source for which a null contraction reads the coupling
and a time contraction reads the offset, in the supplied units. -/
def source : Unit -> SymForm := fun _ => SymForm.mk 1 0 0 0 0 (-1) 0 0 0 0
def probe (m : I -> Bool) (i : I) : Setting Unit :=
  Setting.mk () 1 (first m i) 0 0

theorem dual_design (s : Finset I) (m : I -> Bool) (err : I -> Real) (e t : Nat)
    (he : forall i, 0 <= err i) {d : Real} (hd : 0 < d) (limit : d <= 1) :
    gravity s source (probe m) err e t d <->
      quantum s (first m) (second m) err e t d := by
  have physical (i : I) : disk (first m i) (second m i) := by
    cases v : m i <;> norm_num [first,second,v,disk]
  have x : (fun i => sourceAt source (probe m i)) = first m := by
    funext i
    cases v : m i <;>
      norm_num [sourceAt,source,probe,weight,readAt,SymForm.q,metric,halfTrace,first,v]
  have z : (fun i => weight (probe m i)) = second m := by
    funext i
    cases v : m i <;> norm_num [weight,metric,probe,first,second,v]
  rw [gravity_iff _ _ _ _ _ _ he hd, quantum_iff _ _ _ _ _ _ physical he hd limit,x,z]

theorem tomography_iff (s : Finset I) (m : I -> Bool) (e t : Nat)
    {r u d : Real} (hr : 0 <= r) (hu : 0 <= u) (hd : 0 < d) (limit : d <= 1) :
    quantum s (first m) (second m) (error m r u) e t d <->
      e + 2*t < (slots s m true).card /\ e + 2*t < (slots s m false).card /\
      (2*r)^2 + (2*u)^2 < d^2 := by
  have physical (i : I) : disk (first m i) (second m i) := by
    cases v : m i <;> norm_num [first,second,v,disk]
  have he (i : I) : 0 <= error m r u i := by unfold error; split <;> assumption
  rw [quantum_iff _ _ _ _ _ _ physical he hd limit,axes_iff _ _ _ _ hr hu hd]

open scoped Classical
variable [Fintype I]

omit [DecidableEq I] in
/-- Frame changes preserve the decision when the record locations
transform together and the calibration labels remain fixed. -/
theorem frame {V : Type} [NormedAddCommGroup V] [InnerProductSpace Real V]
    (src : I -> Prod Real V) (p : Prod Real V) (v : Ball V) (x z err : I -> Real)
    (e t : Nat) (d : Real) :
    quantum (available (fun i => boost v (src i)) (boost v p)) x z err e t d <->
      quantum (available src p) x z err e t d := by
  rw [same_records]

/-- Recovery at some time on the accelerated trajectory is equivalent
to circle coverage by the eventual mask. -/
theorem ever (src : I -> Prod Real Real) (x z err : I -> Real) (e t : Nat)
    (physical : forall i, disk (x i) (z i)) (he : forall i, 0 <= err i)
    {d : Real} (hd : 0 < d) (limit : d <= 1) :
    (Exists fun time => quantum (available src (Survey.path time)) x z err e t d) <->
    covers (univ.filter (fun i => (src i).1 < (src i).2)) x z err e t d := by
  constructor
  . intro h
    apply Exists.elim h
    intro time q a b eq
    have hit := (quantum_iff _ _ _ _ _ _ physical he hd limit).mp q a b eq
    apply lt_of_lt_of_le hit
    apply card_le_card
    intro i hi
    have k := mem_filter.mp hi
    have v := mem_filter.mp k.1
    exact mem_filter.mpr (And.intro (mem_filter.mpr (And.intro v.1 (Survey.visible v.2))) k.2)
  intro h
  apply Exists.elim (Survey.eventual_mask src)
  intro T ht
  refine Exists.intro T ?_
  rw [ht T le_rfl,quantum_iff _ _ _ _ _ _ physical he hd limit]
  exact h

/-- Any finite number of first-axis reports at (0,1), supplemented by
second-axis reports at (0,0). A stationary receiver gets the complete
design by time one. No report from the second axis reaches the path. -/
theorem split_schedule (m : I -> Bool) (e t : Nat)
    (a : e + 2*t < (slots univ m true).card) (b : e + 2*t < (slots univ m false).card)
    {r u d : Real} (hr : 0 <= r) (hu : 0 <= u) (hd : 0 < d) (limit : d <= 1)
    (noise : (2*r)^2 + (2*u)^2 < d^2) :
    let src : I -> Prod Real Real := fun i => (0,first m i)
    let ok := fun p => quantum (available src p) (first m) (second m) (error m r u) e t d
    ok (1,0) /\ forall time, Not (ok (Survey.path time)) := by
  intro src ok
  have all : available src (1,0) = univ := by
    ext i
    cases v : m i <;>
      norm_num [available,src,reaches,light_cone,Real.norm_eq_abs,first,v]
  have ready (p : Prod Real Real) := tomography_iff (available src p) m e t hr hu hd limit
  constructor
  . apply (ready _).mpr
    rw [all]
    exact And.intro a (And.intro b noise)
  intro time h
  have k := ((ready _).mp h).2.1
  have none : slots (available src (Survey.path time)) m false = ({} : Finset I) := by
    apply eq_empty_of_forall_notMem
    intro i hi
    have v := mem_filter.mp hi
    have impossible := Survey.visible (mem_filter.mp v.1).2
    simp [src,first,v.2] at impossible
  rw [none,card_empty] at k
  omega

end Observer.Directional
