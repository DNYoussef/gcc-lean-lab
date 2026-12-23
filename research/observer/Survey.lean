import Geometry
import Records

/-! Compare two static networks with the same solo readings. A source
broadcasts the result of a calibrated, exact pair comparison. Only the
transmitted copies are subject to the specified fault model. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Survey
open Synergetics.GyroHigher Observer.Geometry Observer.Frames Observer.Records
open scoped Classical
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace Real E]

def pulse (A : Fin 4 -> Fin 4 -> Real) : Real :=
  if pair A 0 3 = pair uniform 0 3 then 0 else 1

def indistinguishable (src : I -> Prod Real E) (r : Prod Real E)
    (eps : Real) (e t : Nat) : Prop :=
  (forall plan, run (solo uniform) plan = run (solo uneven) plan) /\
  Discovery.Collision (available src r) (fun _ => pulse uniform)
    (fun _ => pulse uneven) eps e t

theorem criterion (src : I -> Prod Real E) (r : Prod Real E)
    {eps : Real} (he : 0 <= eps) (hl : eps < 1) (e t : Nat) :
    indistinguishable src r eps e t <-> (available src r).card <= e + 2*t := by
  have u : pulse uniform = 0 := by simp [pulse]
  have v : pulse uneven = 1 := by simp [pulse,Ne.symm blind.2.1]
  unfold indistinguishable
  rw [u,v,and_iff_right solo_limit]
  exact fault_threshold _ _ _ he hl

theorem invariant (src : I -> Prod Real E) (r : Prod Real E)
    (eps : Real) (e t : Nat) (v : Ball E) :
    indistinguishable (fun i => boost v (src i)) (boost v r) eps e t <->
      indistinguishable src r eps e t := by
  unfold indistinguishable
  rw [same_records]

/-- Every fixed spatial position has a finite time by which every
emission can arrive. Time need not be uniform over unbounded space. -/
theorem complete_at (src : I -> Prod Real E) (x : E) :
    Exists fun T : Real => forall t, T <= t -> available src (t,x) = Finset.univ := by
  let bound := fun i => max ((src i).1 + Norm.norm (x - (src i).2)) 0
  refine Exists.intro (Finset.univ.sum bound) ?_
  intro t ht
  ext i
  have hi : bound i <= Finset.univ.sum bound :=
    Finset.single_le_sum (f := bound) (fun j _ => le_max_right _ _) (Finset.mem_univ i)
  have arr : (src i).1 + Norm.norm (x - (src i).2) <= t :=
    (le_max_left _ _).trans (hi.trans ht)
  have ok : reaches (src i) (t,x) := by
    rw [reaches,light_cone]
    simp only [Prod.snd_sub,Prod.fst_sub]
    linarith
  simp [available,ok]

/-- Exact threshold for eventual distinguishability. It holds separately
at every stationary receiver. Repetition helps only for an informative bit. -/
theorem eventually (src : I -> Prod Real E) (x : E)
    {eps : Real} (he : 0 <= eps) (hl : eps < 1) (e t : Nat) :
    (Exists fun T : Real => forall s, T <= s ->
      Not (indistinguishable src (s,x) eps e t)) <-> e + 2*t < Fintype.card I := by
  have c := complete_at src x
  cases c
  rename_i T hT
  constructor
  . intro h
    cases h
    rename_i U hU
    have z := hU (max T U) (le_max_right ..)
    rw [criterion _ _ he hl,hT _ (le_max_left ..),Finset.card_univ] at z
    exact lt_of_not_ge z
  . intro n
    refine Exists.intro T ?_
    intro s h
    rw [criterion _ _ he hl,hT _ h,Finset.card_univ]
    exact not_le.mpr n

/-- A hyperbolic trajectory in one spatial dimension. -/
def path (t : Real) : Prod Real Real := (t,Real.sqrt (1+t^2))

private theorem path_facts (t : Real) :
    (path t).2 ^ 2 = 1+t^2 /\ t < (path t).2 /\ -t < (path t).2 := by
  have eq : (path t).2 ^ 2 = 1+t^2 := Real.sq_sqrt (by positivity)
  have nn : 0 <= (path t).2 := Real.sqrt_nonneg _
  exact And.intro eq (by constructor <;> nlinarith)

/-- Any two ordered samples have strictly timelike separation. -/
theorem timelike {s t : Real} (st : s < t) :
    Norm.norm ((path t).2 - (path s).2) < (path t).1 - (path s).1 := by
  have a := path_facts s
  have b := path_facts t
  have k : 0 < (path t).2 + (path s).2 := by linarith [a.2.1,a.2.2,b.2.1,b.2.2]
  have upper : t+s < (path t).2 + (path s).2 := by linarith [a.2.1,b.2.1]
  have lower : -(t+s) < (path t).2 + (path s).2 := by linarith [a.2.2,b.2.2]
  rw [Real.norm_eq_abs,abs_lt]
  change -(t-s) < _ /\ _ < t-s
  constructor
  . apply lt_of_mul_lt_mul_right _ k.le
    nlinarith only [a.1,b.1,mul_lt_mul_of_pos_left lower (sub_pos.mpr st)]
  . apply lt_of_mul_lt_mul_right _ k.le
    nlinarith only [a.1,b.1,mul_lt_mul_of_pos_left upper (sub_pos.mpr st)]

/-- Exact light-cone test on the hyperbola. The second null coordinate
is the reciprocal of the first, so the two inequalities use one clock. -/
theorem reception (p : Prod Real Real) (t : Real) :
    reaches p (path t) <->
      p.1+p.2 <= (path t).2+t /\ 1 <= (p.2-p.1)*((path t).2+t) := by
  have h := path_facts t
  have pos : 0 < (path t).2+t := by linarith [h.2.2]
  have unit : ((path t).2-t)*((path t).2+t) = 1 := by nlinarith only [h.1]
  rw [reaches,light_cone,Prod.snd_sub,Prod.fst_sub,Real.norm_eq_abs,abs_le,
    <- unit,mul_le_mul_iff_of_pos_right pos]
  change -(t-p.1) <= (path t).2-p.2 /\ (path t).2-p.2 <= t-p.1 <-> _
  constructor <;> intro a <;> constructor <;> linarith [a.1,a.2]

theorem visible {p : Prod Real Real} {t : Real} (h : reaches p (path t)) : p.1 < p.2 := by
  have k := ((reception p t).mp h).2
  have pos : 0 < (path t).2+t := by linarith [(path_facts t).2.2]
  by_contra! b
  linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr b) pos.le]

/-- Every finite schedule eventually stabilizes to exactly these slots.
Emissions on the horizon itself are excluded. -/
theorem eventual_mask (src : I -> Prod Real Real) :
    Exists fun T : Real => forall t, T <= t ->
      available src (path t) = Finset.univ.filter (fun i => (src i).1 < (src i).2) := by
  let bound := fun i => max (max ((src i).1 + (src i).2)
    (1 / ((src i).2 - (src i).1))) 0
  refine Exists.intro (Finset.univ.sum bound) ?_
  intro t ht
  ext i
  simp only [available,Finset.mem_filter,Finset.mem_univ,true_and]
  refine Iff.intro visible ?_
  intro v
  have hi : bound i <= Finset.univ.sum bound :=
    Finset.single_le_sum (f := bound) (fun j _ => le_max_right _ _) (Finset.mem_univ i)
  have big : max ((src i).1 + (src i).2) (1 / ((src i).2 - (src i).1)) <=
      (path t).2+t := by
    have nn : 0 <= (path t).2 := Real.sqrt_nonneg _
    exact (le_max_left _ _).trans (hi.trans (ht.trans (le_add_of_nonneg_left nn)))
  rw [reception]
  refine And.intro ((max_le_iff.mp big).1) ?_
  rw [mul_comm]
  have b := (max_le_iff.mp big).2
  have pos := sub_pos.mpr v
  field_simp at b
  linarith

/-- No number of replicas at the origin emission event can convey the
distinguishing bit to this trajectory, even without channel faults. -/
theorem horizon (n : Nat) (t : Real) :
    indistinguishable (fun _ : Fin n => (0,0)) (path t) 0 0 0 := by
  rw [criterion _ _ le_rfl zero_lt_one]
  have no : Not (reaches (0,0) (path t)) := by
    intro h
    exact lt_irrefl (0:Real) (visible h)
  simp [available,no]

end Observer.Survey

#print axioms Observer.Survey.criterion
#print axioms Observer.Survey.invariant
#print axioms Observer.Survey.complete_at
#print axioms Observer.Survey.eventually
#print axioms Observer.Survey.timelike
#print axioms Observer.Survey.horizon
