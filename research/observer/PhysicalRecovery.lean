import GlobalRecovery
import PairRecovery
import Anchor

/-! Two continuous ambiguities. A single exact real-valued reading
can remove a whole family that no auxiliary packet of fixed finite bit length can resolve.
These are expectation values and contractions, not single outcomes. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Recovery
open QuantumInfo QuantumInfo.Pair Matrix

/-- Product statistics of a pair of real two-level systems. -/
abbrev LocalData := Option Bool -> Option Bool -> Real

def products (D : PairOp) (r : LocalData) : Prop :=
  D.PosSemidef /\ trace D = 1 /\ data D = r

def mixture (p : Real) : PairOp :=
  HSMul.hSMul p (rho true) + HSMul.hSMul (1-p) (rho false)

theorem hidden (p : Real) (lo : 0 <= p) (hi : p <= 1) :
    products (mixture p) (data (rho true)) /\
    trace (mixture p * effect true) = p := by
  refine And.intro (And.intro ?_ (And.intro ?_ ?_)) ?_
  . exact ((rho_positive true).smul lo).add
      ((rho_positive false).smul (sub_nonneg.mpr hi))
  . simp only [mixture, trace_add, trace_smul, rho_normalized, smul_eq_mul]
    ring
  . funext a b
    have h := (projectors a).1
    simp only [data, mixture,add_mul,smul_mul_assoc,trace_add,trace_smul,
      product_statistics _ _ _ h,smul_eq_mul]
    ring
  . simp [mixture,add_mul,trace_add,trace_smul,joint_statistics]

theorem product_limit (k : Nat) : Not (Shared products id k) := by
  intro h
  let p (n : Nat) := 1 / ((n : Real) + 1)
  have q (n : Nat) := hidden (p n) (by unfold p; positivity)
    (by unfold p; apply (div_le_one (by positivity)).mpr; simp)
  have inj : Function.Injective (fun n => id (mixture (p n))) := by
    intro n m eq
    change mixture (p n) = mixture (p m) at eq
    have a := (q n).2
    rw [eq,(q m).2] at a
    simp [p] at a
    exact a.symm
  haveI := (obstruction products id k h (data (rho true))
    (fun n => mixture (p n)) (fun n => (q n).1) inj).1
  exact not_finite Nat

/-- An added joint expectation, with exactly the existing contrast
criterion, gives a decoder for the entire normalized state. -/
theorem joint_iff (F : PairOp) :
    Recovers (fun D (r : Prod LocalData Real) =>
      products D r.1 /\ trace (D * F) = r.2) id <->
      Ne (trace (K * F)) 0 := by
  rw [unique_iff, <- identifies_iff]
  constructor
  . intro h R S p q r s same eq
    have d : data R = data S := by funext a b; exact same a b
    exact h (data S,trace (S*F)) R S (And.intro (And.intro p (And.intro r d)) eq)
      (And.intro (And.intro q (And.intro s rfl)) rfl)
  intro ok r R S a b
  apply ok R S a.1.1 b.1.1 a.1.2.1 b.1.2.1
  . intro i j
    rw [a.1.2.2,b.1.2.2]
  exact a.2.trans b.2.symm

theorem joint_decoder :
    Recovers (fun D (r : Prod LocalData Real) =>
      products D r.1 /\ trace (D * effect true) = r.2) id := by
  rw [joint_iff,joint_response]
  norm_num

open Observer.Gravity
variable {P : Type} (T : P -> SymForm) (k : Real)

abbrev Model (P : Type) := Prod (P -> SymForm) Real

/-- The source and coupling are fixed. A record gives every null
contraction, with no constraints on unused entries. -/
def light (w : Model P) (r : Evaluations P) : Prop :=
  Solves w.1 T k w.2 /\ forall p t x y z, metric t x y z = 0 ->
    (w.1 p).q t x y z = r p t x y z

theorem light_limit {R : P -> SymForm} {L : Real}
    (base : Solves R T k L) (bits : Nat) :
    Not (Shared (light T k) Prod.snd bits) := by
  intro h
  let f (a : Real) : Model P :=
    (Classical.choose (shifted_solution base a), L+a)
  have ok (a : Real) : light T k (f a) (field R) := by
    have hs : Solves (f a).1 T k (L+a) := Classical.choose_spec (shifted_solution base a)
    refine And.intro hs ?_
    intro p t x y z hn
    have e := transfer hs base p t x y z
    rw [hn,mul_zero] at e
    exact sub_eq_zero.mp e
  have inj : Function.Injective (fun a => (f a).2) :=
    fun _ _ eq => add_left_cancel eq
  haveI := (obstruction _ _ bits h (field R) f ok inj).1
  exact not_finite Real

/-- A single non-null reading at a known site recovers both the field
of contractions and its constant, conditional on the solution law. -/
theorem anchored {R : P -> SymForm} {L : Real} (base : Solves R T k L)
    (p : P) (t x y z : Real) :
    Recovers (fun w (r : Prod (Evaluations P) Real) =>
      light T k w r.1 /\ (w.1 p).q t x y z = r.2)
      (fun w => (field w.1,w.2)) <-> Ne (metric t x y z) 0 := by
  rw [unique_iff]
  constructor
  . intro ok
    apply (identifies_iff base p t x y z).mp
    intro S M hs eq
    have other : light T k (S,M) (field R) := by
      refine And.intro hs ?_
      intro i a b c d hn
      have h := transfer hs base i a b c d
      rw [hn,mul_zero] at h
      exact sub_eq_zero.mp h
    exact Prod.mk.inj (ok (field R,(S p).q t x y z) (R,L) (S,M)
      (And.intro (And.intro base (by intros; rfl)) eq) (And.intro other rfl))
  intro nz r u v a b
  have e := (identifies_iff a.1.1 p t x y z).mpr nz _ _ b.1.1 (a.2.trans b.2.symm)
  exact Prod.ext e.1 e.2

end Observer.Recovery
