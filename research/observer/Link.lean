import Plan
import Parity
import Series

/-! Record collisions for two distributed protocols. Each channel has n
classical transmissions, e erasures and t arbitrary corruptions. A reported
bit has level zero or one, with absolute error strictly below one half. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Link
open Observer.Frames Observer.Records Observer.Arrivals Observer.Meeting
open Observer.Parity Discovery.Series
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace Real V]

def collision (a r : Prod Real V) (n e t : Nat) (eps : Real) (i u : Bool) :=
  ambiguous (available (fun _ : Fin n => a) r)
    (fun _ => if i then 1 else 0) (fun _ => if u then 1 else 0) (fun _ => eps) e t

theorem block (a r : Prod Real V) (n e t : Nat) (eps : Real)
    (lo : 0 <= eps) (hi : 2 * eps < 1) (i u : Bool) :
    collision a r n e t eps i u <->
      i = u \/ Not (reaches a r /\ e + 2*t < n) := by
  classical
  have h : Not (2 * eps < 0) := by linarith
  unfold collision
  rw [threshold _ _ _ _ e t (fun _ => lo)]
  by_cases ar : reaches a r <;> cases i <;> cases u <;>
    simp [separated,available,ar,h,hi]

/-- A common received record cannot be explained by both labels, even
when the two explanations use different possible random outcomes. -/
def identifiesAt (a b r : Prod Real V) (n e t : Nat) (eps : Real) : Prop :=
  forall i j u v, 0 < chance true i j -> 0 < chance false u v ->
    collision a r n e t eps i u -> collision b r n e t eps j v -> False

theorem identifies_iff (a b r : Prod Real V) (n e t : Nat) (eps : Real)
    (lo : 0 <= eps) (hi : 2 * eps < 1) :
    identifiesAt a b r n e t eps <-> both a b r /\ e + 2*t < n := by
  unfold identifiesAt
  simp only [block _ _ _ _ _ _ lo hi]
  constructor
  . intro h
    have p : 0 < chance true true true := by norm_num [distribution]
    have q : 0 < chance false false true := by norm_num [distribution]
    have s : 0 < chance false true false := by norm_num [distribution]
    have l := not_not.mp (fun miss => h true true false true p q (Or.inr miss) (Or.inl rfl))
    have k := not_not.mp (fun miss => h true true true false p s (Or.inl rfl) (Or.inr miss))
    exact And.intro (And.intro l.1 k.1) l.2
  . intro ok i j u v pos neg hu hv
    have a1 := hu.resolve_right (not_not.mpr (And.intro ok.1.1 ok.2))
    have b1 := hv.resolve_right (not_not.mpr (And.intro ok.1.2 ok.2))
    subst u
    subst v
    by_cases ij : i = j
    . simp [distribution,ij] at neg
    . simp [distribution,ij] at pos

/-- Both destinations can read the label, using one shared reference and
one target pair. Classical blocks have independent fault budgets. -/
theorem speed (x y : V) (T : Real) (n e t : Nat) (eps : Real)
    (lo : 0 <= eps) (hi : 2 * eps < 1) :
    (identifiesAt (0,x) (0,-x) (T,y) n e t eps /\
      identifiesAt (0,x) (0,-x) (T,-y) n e t eps) <->
      max (Norm.norm (y-x)) (Norm.norm (y+x)) <= T /\ e + 2*t < n := by
  rw [identifies_iff _ _ _ _ _ _ _ lo hi, identifies_iff _ _ _ _ _ _ _ lo hi,
    <- separate]
  tauto

/-- Boundary measurements coincide. Only sufficiently precise internal
readings received by the observer can overcome the fault budget. -/
theorem internal {I : Type} [Fintype I] [DecidableEq I]
    (tx : I -> Prod Real V) (r : Prod Real V) (err : I -> Real)
    (ok : forall i, 0 <= err i) (e t : Nat) (p q : Real)
    (hp : sensed 3 6 drive (probe (1/2)) p) (hq : sensed 4 4 drive (probe (1/2)) q) :
    profile 3 6 = profile 4 4 /\ boundary 3 6 = boundary 4 4 /\
    (Not (ambiguous (available tx r) (fun _ => p) (fun _ => q) err e t) <->
      e + 2*t < ((available tx r).filter (fun i => err i < 1/24)).card) := by
  refine And.intro witness.1 (And.intro witness.2.1 ?_)
  rw [sensor_iff] at hp hq
  rw [threshold _ _ _ _ e t ok,not_le]
  have eq : separated (available tx r) (fun _ => p) (fun _ => q) err =
      (available tx r).filter (fun i => err i < 1/24) := by
    ext i
    simp only [separated, Finset.mem_filter]
    apply and_congr_right
    intro _
    rw [hp.2,hq.2]
    norm_num
    constructor <;> intro h <;> linarith
  rw [eq]

end Observer.Link
#print axioms Observer.Link.block
#print axioms Observer.Link.identifies_iff
#print axioms Observer.Link.speed
#print axioms Observer.Link.internal
