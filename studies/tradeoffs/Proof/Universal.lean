import Std

namespace Audit
variable {A : Type}
def onFront (r : A -> A -> Prop) (menu : A -> Prop) (x : A) : Prop :=
  menu x /\ forall y, menu y -> Not (r y x)

theorem pair (r : A -> A -> Prop) (h : forall x, Not (r x x)) (a b : A) :
    onFront r (fun y => y = a \/ y = b) b <-> Not (r a b) := by
  constructor
  case mp => intro hf; exact hf.2 a (Or.inl rfl)
  case mpr =>
    intro hab
    refine And.intro (Or.inr rfl) ?_
    intro y hy
    rcases hy with ha | hb
    case inl => subst y; exact hab
    case inr => subst y; exact h b

theorem universal (r s : A -> A -> Prop)
    (hr : forall x, Not (r x x)) (hs : forall x, Not (s x x)) :
    (forall menu x, onFront r menu x <-> onFront s menu x)
      <-> (forall a b, r a b <-> s a b) := by
  classical
  constructor
  case mp =>
    intro h a b
    have hn := (pair r hr a b).symm.trans ((h _ b).trans (pair s hs a b))
    constructor
    case mp => intro hab; exact Classical.byContradiction (fun hnS => (hn.mpr hnS) hab)
    case mpr => intro hab; exact Classical.byContradiction (fun hnR => (hn.mp hnR) hab)
  case mpr =>
    intro h menu x
    simp only [onFront, h]
end Audit
#print axioms Audit.universal