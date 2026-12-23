import FisherPath
import LocalAgreement

/-! Smooth pieces can meet at corners. The observation channel and
the meanings of its input and output labels remain fixed. -/
set_option autoImplicit false
noncomputable section
namespace Observer.JoinedRecovery
open Translation ModularGap FlagFisher FisherPath LocalAgreement

variable {S X Y : Type} [Fintype X] [Fintype Y]
variable (P : S -> Law X) (K : X -> Law Y)

/-- A directed edge is certified by a path of input laws. Intermediate
laws need not be members of the original family. -/
structure Piece (i j : S) where
  curve : Real -> Law X
  speed : Real -> X -> Real
  start : curve 0 = P i
  finish : curve 1 = P j
  positive : forall t, Membership.mem (Set.Icc 0 1) t -> forall x, 0 < (curve t).mass x
  visible : forall t, Membership.mem (Set.Icc 0 1) t -> forall y, 0 < (send (curve t) K).mass y
  tangent : forall t, Membership.mem (Set.Icc 0 1) t -> forall x,
    HasDerivAt (fun u => (curve u).mass x) (speed t x) t
  preserve : forall t, Membership.mem (Set.Icc 0 1) t ->
    fisher (curve t).mass (speed t) = fisher (send (curve t) K).mass (push K (speed t))

def weight (p : Law X) (y : Y) (x : X) :=
  p.mass x*(K x).mass y / (send p K).mass y

theorem same_posterior {i j : S} (path : Route (Piece P K) i j) :
    weight K (P i) = weight K (P j) := by
  induction path with
  | stay => rfl
  | join _ _ a b => exact a.trans b
  | edge r =>
    rw [<- r.start, <- r.finish]
    funext y x
    exact (posterior_constant r.curve K r.speed (Set.Icc 0 1)
      (convex_Icc _ _) r.positive r.visible r.tangent r.preserve
      0 1 (by simp) (by simp) y x).symm

variable (root : S) (paths : forall s, Route (Piece P K) root s)
    (hp : forall s x, 0 < (P s).mass x)
    (hq : forall s y, 0 < (send (P s) K).mass y)

include paths hq in
theorem common_reverse (s : S) :
    send (send (P s) K) (reverse (P root) K (hq root)) = P s := by
  have eq : (send (send (P s) K) (reverse (P root) K (hq root))).mass = (P s).mass := by
    funext x
    change (Finset.univ.sum fun y =>
      (send (P s) K).mass y * weight K (P root) y x) = _
    rw [same_posterior P K (paths s)]
    have term (y : Y) : (send (P s) K).mass y * weight K (P s) y x =
        (P s).mass x * (K x).mass y := by
      have h := hq s y
      unfold weight
      field_simp
    simp_rw [term]
    rw [<- Finset.mul_sum, Law.total, mul_one]
  have ext (u w : Law X) (e : u.mass = w.mass) : u = w := by
    cases u
    cases w
    congr
  exact ext _ _ eq

include paths hp hq in
/-- Fisher preservation along the pieces implies preservation of
relative entropy between every pair and one simulator for all tests. -/
theorem global_result :
    (forall s t, rel (P s) (P t) = rel (send (P s) K) (send (P t) K)) /\
    Simulates (fun s => send (P s) K) P 0 := by
  have eq := common_reverse P K root paths hq
  have kept (s t : S) :
      rel (P s) (P t) = rel (send (P s) K) (send (P t) K) := by
    have back := Sufficiency.data_processing (send (P s) K) (send (P t) K)
      (reverse (P root) K (hq root)) (hq t) (by rw [eq]; exact hp t)
    rw [eq,eq] at back
    exact le_antisymm back (Sufficiency.data_processing _ _ K (hp t) (hq t))
  exact And.intro kept ((Sufficiency.equality_iff P K root (hp root) (hq root)).mp
    (fun s => kept s root))

private theorem contraction (p : Law X) (d : X -> Real)
    (a : forall x, 0 < p.mass x) (b : forall y, 0 < (send p K).mass y) :
    fisher (send p K).mass (push K d) <= fisher p.mass d := by
  apply sub_nonneg.mp
  rw [<- score_loss p K d a b]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (p.pos _) ((K _).pos _)) (sq_nonneg _)

private theorem pushed (F : Real -> Law X) (d : X -> Real) (t : Real)
    (hd : forall x, HasDerivAt (fun u => (F u).mass x) (d x) t) (y : Y) :
    HasDerivAt (fun r => (send (F r) K).mass y) (push K d y) t :=
  HasDerivAt.fun_sum (A := fun i u => (F u).mass i * (K i).mass y)
    (A' := fun i => d i * (K i).mass y) (u := Finset.univ)
    fun i _ => (hd i).mul_const _

/-- On an open interval, exact recovery also forces Fisher equality.
Differentiate through the common reverse and apply contraction twice. -/
theorem path_iff (F : Real -> Law X) (d : Real -> X -> Real)
    (I : Set Real) (hI : Convex Real I) (op : IsOpen I) (a : Real)
    (ha : Membership.mem I a)
    (pos : forall t, Membership.mem I t -> forall x, 0 < (F t).mass x)
    (out : forall t, Membership.mem I t -> forall y, 0 < (send (F t) K).mass y)
    (diff : forall t, Membership.mem I t -> forall x,
      HasDerivAt (fun u => (F u).mass x) (d t x) t) :
    (forall t, Membership.mem I t ->
        fisher (F t).mass (d t) = fisher (send (F t) K).mass (push K (d t))) <->
      Exists fun R : Y -> Law X => forall t, Membership.mem I t ->
        send (send (F t) K) R = F t := by
  constructor
  . intro h
    exact Exists.intro (reverse (F a) K (out a ha))
      (global_recovery F K d I hI pos out diff h a ha)
  intro h t ht
  cases h; rename_i R eq
  have tangent : push R (push K (d t)) = d t := by
    funext x
    have k := pushed R (fun u => send (F u) K) (push K (d t)) t
      (pushed K F (d t) t (diff t ht)) x
    have localEq : Filter.EventuallyEq (nhds t) (fun u => (F u).mass x)
        (fun u => (send (send (F u) K) R).mass x) := by
      filter_upwards [op.mem_nhds ht] with u hu
      rw [eq u hu]
    exact (k.congr_of_eventuallyEq localEq).unique (diff t ht x)
  have back := contraction R (send (F t) K) (push K (d t)) (out t ht)
    (by rw [eq t ht]; exact pos t ht)
  rw [eq t ht,tangent] at back
  exact le_antisymm back (contraction K _ _ (pos t ht) (out t ht))

/-- On separate components even zero score loss everywhere need
not make the choice of component recoverable. Each component here
is a constant path, and all four input/output masses are positive. -/
def island (b : Bool) := binaryLaw (if b then Subtype.mk (3/4) (by norm_num)
  else Subtype.mk (1/4) (by norm_num))

def erase (_ : Bool) := binaryLaw FlagFisher.midpoint

theorem disconnected :
    (forall b, fisher (island b).mass (fun _ => 0) =
      fisher (send (island b) erase).mass (push erase (fun _ => 0))) /\
    (forall e, Simulates (fun b => send (island b) erase) island e <-> 1/4 <= e) := by
  constructor
  . intro b
    simp [fisher,push]
  intro e
  constructor
  . intro h
    cases h; rename_i R g
    let f : Bool -> DualReading.Prob := fun b => if b then hi else lo
    have c := (abs_le.mp (g true f)).1
    have d := (abs_le.mp (g false f)).2
    norm_num [mean, send, island, erase, FlagFisher.midpoint, binaryLaw, f, hi, lo] at c d
    linarith only [c,d]
  intro bound
  refine Exists.intro erase (fun b f => ?_)
  cases b <;> norm_num [mean,send,pull,island,erase,FlagFisher.midpoint,binaryLaw] <;>
    apply abs_le.mpr <;> constructor <;> linarith [(f true).property.1,(f true).property.2,
      (f false).property.1,(f false).property.2]

end Observer.JoinedRecovery
