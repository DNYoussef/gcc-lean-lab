import Belief
import Mathlib.SetTheory.Cardinal.Finite

/-! Zero-error recovery of a target from a possibly ambiguous record.
The sender knows the world. Whether the sender sees the record matters.
Codes have fixed length. No probability distribution is assumed. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Recovery
open Fuller.Belief

variable {W R Y : Type} (can : W -> R -> Prop) (goal : W -> Y)

def Recovers := Exists fun read : R -> Y =>
  forall w r, can w r -> read r = goal w

def Shared (k : Nat) :=
  Exists fun send : R -> W -> Packet k => Exists fun read : R -> Packet k -> Y =>
    forall w r, can w r -> read r (send r w) = goal w

def Blind (k : Nat) :=
  Exists fun send : W -> Packet k => Exists fun read : R -> Packet k -> Y =>
    forall w r, can w r -> read r (send w) = goal w

/-- Distinct possible answers, even if many worlds yield each answer. -/
abbrev Answers (r : R) := {y : Y // Exists fun w => can w r /\ goal w = y}

variable [Nonempty Y]

theorem unique_iff : Recovers can goal <->
    forall r w v, can w r -> can v r -> goal w = goal v := by
  classical
  constructor
  . intro hh r w v hw hv
    cases hh; rename_i read h
    exact (h w r hw).symm.trans (h v r hv)
  intro h
  let read (r : R) := if a : Exists fun w => can w r then
    goal (Classical.choose a) else Classical.arbitrary Y
  refine Exists.intro read ?_
  intro w r hw
  have a : Exists fun v => can v r := Exists.intro w hw
  dsimp [read]
  rw [dif_pos a]
  exact h r _ w (Classical.choose_spec a) hw

theorem shared_iff (k : Nat) :
    Shared can goal k <-> forall r, Finite (Answers can goal r) /\
      Nat.card (Answers can goal r) <= 2^k := by
  classical
  have size : Fintype.card (Packet k) = 2^k := by simp [Packet]
  constructor
  . intro hh r
    cases hh; rename_i send ht
    cases ht; rename_i read ok
    let code (y : Answers can goal r) := send r (Classical.choose y.property)
    have left (y : Answers can goal r) : read r (code y) = y.val := by
      have a := Classical.choose_spec y.property
      exact (ok _ _ a.1).trans a.2
    have inj : Function.Injective code := by
      intro a b eq
      apply Subtype.ext
      rw [<- left a, <- left b, eq]
    letI := Fintype.ofInjective code inj
    rw [Nat.card_eq_fintype_card, <- size]
    exact And.intro (by infer_instance) (Fintype.card_le_of_injective code inj)
  intro h
  have choices (r : R) :
      Nonempty (Function.Embedding (Answers can goal r) (Packet k)) := by
    letI := (h r).1
    letI := Fintype.ofFinite (Answers can goal r)
    apply Function.Embedding.nonempty_of_card_le
    rw [size, <- Nat.card_eq_fintype_card]
    exact (h r).2
  let code (r : R) := Classical.choice (choices r)
  let send (r : R) (w : W) := if a : can w r then
    code r (Subtype.mk (goal w) (Exists.intro w (And.intro a rfl))) else fun _ => false
  let read (r : R) := Function.extend (code r) Subtype.val (fun _ => Classical.arbitrary Y)
  refine Exists.intro send (Exists.intro read ?_)
  intro w r hw
  dsimp [send,read]
  rw [dif_pos hw, (code r).injective.extend_apply]

/-- One code per world must separate conflicting answers for every
shared record. This is the characteristic graph coloring criterion. -/
theorem blind_iff (k : Nat) :
    Blind can goal k <-> Exists fun code : W -> Packet k =>
      forall r w v, can w r -> can v r -> code w = code v -> goal w = goal v := by
  constructor
  . intro hh
    cases hh; rename_i send ht
    cases ht; rename_i read ok
    refine Exists.intro send ?_
    intro r w v hw hv eq
    rw [<- ok w r hw, <- ok v r hv, eq]
  intro hh
  cases hh; rename_i code sep
  let obs (w : W) (p : Prod R (Packet k)) := can w p.1 /\ code w = p.2
  have ok : Recovers obs goal := (unique_iff obs goal).mpr
    (fun p w v a b => sep p.1 w v a.1 b.1 (a.2.trans b.2.symm))
  cases ok; rename_i read h
  exact Exists.intro code (Exists.intro (fun r m => read (r,m))
    (fun w r a => h w (r,code w) (And.intro a rfl)))

omit [Nonempty Y] in
theorem share (k : Nat) (h : Blind can goal k) : Shared can goal k := by
  cases h; rename_i send ht
  cases ht; rename_i read ok
  exact Exists.intro (fun _ => send) (Exists.intro read ok)

omit [Nonempty Y] in
theorem zero : Shared can goal 0 <-> Recovers can goal := by
  constructor
  . intro hh
    cases hh; rename_i send ht
    cases ht; rename_i read ok
    refine Exists.intro (fun r => read r (fun _ => false)) ?_
    intro w r hw
    have eq : send r w = fun _ => false := by funext i; exact Fin.elim0 i
    rw [<- eq]
    exact ok w r hw
  intro hh
  cases hh; rename_i read h
  exact Exists.intro (fun _ _ _ => false) (Exists.intro (fun r _ => read r) h)

/-- If one record admits an injectively labelled family, any shared
message must distinguish the whole family. -/
theorem obstruction {A : Type} (k : Nat) (h : Shared can goal k)
    (r : R) (f : A -> W) (ok : forall a, can (f a) r)
    (inj : Function.Injective (fun a => goal (f a))) :
    Finite A /\ Nat.card A <= 2^k := by
  have t := (shared_iff can goal k).mp h r
  let g (a : A) : Answers can goal r :=
    Subtype.mk (goal (f a)) (Exists.intro (f a) (And.intro (ok a) rfl))
  have i : Function.Injective g := fun _ _ e => inj (congrArg Subtype.val e)
  letI := t.1
  exact And.intro (Finite.of_injective g i) (le_trans (Nat.card_le_card_of_injective g i) t.2)

/-- A record names a pair of candidates. If the sender sees the pair
one bit works regardless of the size of the original population. -/
def pair {A : Type} (a : A) (r : Prod A A) := a = r.1 \/ a = r.2

theorem pair_shared {A : Type} (x y : A) (ne : Ne x y) (k : Nat) :
    Shared (@pair A) id k <-> 1 <= k := by
  classical
  constructor
  . intro h
    by_contra! small
    have e : k = 0 := by omega
    subst k
    letI : Nonempty A := Nonempty.intro x
    have a := (unique_iff pair id).mp ((zero pair id).mp h)
    exact ne (a (x,y) x y (Or.inl rfl) (Or.inr rfl))
  intro hk
  refine Exists.intro (fun r a _ => decide (a = r.1))
    (Exists.intro (fun r bits => if bits (Fin.mk 0 hk) then r.1 else r.2) ?_)
  intro a r hr
  by_cases e : a = r.1
  . simp [e]
  . simp only [decide_eq_true_eq, if_neg e, id_eq]
    exact (hr.resolve_left e).symm

/-- Without access to the pair, every two worlds can collide. -/
theorem pair_blind (A : Type) [Nonempty A] (k : Nat) :
    Blind (@pair A) id k <-> Enough A k := by
  constructor
  . intro h
    cases h; rename_i code ht
    cases ht; rename_i read ok
    have inj : Function.Injective code := by
      intro a b e
      have h1 := ok a (a,b) (Or.inl rfl)
      have h2 := ok b (a,b) (Or.inr rfl)
      rw [e] at h1
      exact h1.symm.trans h2
    exact Exists.intro code (Exists.intro _ (Function.leftInverse_invFun inj))
  intro h
  cases h; rename_i code ht
  cases ht; rename_i read ok
  exact Exists.intro code (Exists.intro (fun _ => read) (fun a _ _ => ok a))

theorem pair_cost (n k : Nat) :
    Blind (@pair (Fin (2^n))) id k <-> n <= k := by
  rw [pair_blind, capacity, Fintype.card_fin]
  exact Nat.pow_le_pow_iff_right (by decide : 1 < 2)

end Observer.Recovery
