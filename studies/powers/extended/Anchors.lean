import Std

namespace Anchors
variable {A C D : Type} [LE C] [LT C] [LE D] [LT D]
variable (work : A -> C) (size : A -> D)

def Dom (x y : A) : Prop :=
  work x <= work y /\ size x <= size y /\ (work x < work y \/ size x < size y)

def Front (pass : A -> Prop) (x : A) : Prop :=
  pass x /\ forall y, pass y -> Not (Dom work size y x)

def Visible (anchor : A -> Prop) (x : A) : Prop :=
  forall a, anchor a -> Not (Dom work size a x)

variable [Std.IsPreorder C] [Std.LawfulOrderLT C] [Std.IsPreorder D] [Std.LawfulOrderLT D]
variable {work size} {anchor p q keep : A -> Prop}

theorem chain {x y z : A} (d : Dom work size x y) (e : Dom work size y z) :
    Dom work size x z :=
  And.intro (Std.le_trans d.1 e.1) (And.intro (Std.le_trans d.2.1 e.2.1)
    (d.2.2.elim (fun h => Or.inl (Std.lt_of_lt_of_le h e.1))
                (fun h => Or.inr (Std.lt_of_lt_of_le h e.2.1))))

private theorem move (good : forall a, anchor a -> p a)
    (agree : forall x, Visible work size anchor x -> (p x <-> q x))
    {x : A} (win : Front work size p x) : Front work size q x := by
  have free : Visible work size anchor x := fun a ha => win.2 a (good a ha)
  refine And.intro ((agree x free).mp win.1) ?_
  intro y hy d
  -- Every challenger to a visible point is itself visible.
  have vy : Visible work size anchor y := fun a ha da => free a ha (chain da d)
  exact win.2 y ((agree y vy).mpr hy) d

theorem invariant (hp : forall a, anchor a -> p a) (hq : forall a, anchor a -> q a)
    (agree : forall x, Visible work size anchor x -> (p x <-> q x)) :
    Front work size p = Front work size q := by
  funext x
  exact propext (Iff.intro (move hp agree) (move hq (fun i hi => (agree i hi).symm)))

theorem suppress (cert : forall a, anchor a -> p a /\ keep a)
    (hidden : forall y, p y -> Not (keep y) -> exists a, anchor a /\ Dom work size a y) :
    Front work size p = Front work size (fun x => p x /\ keep x) := by
  apply invariant (fun a h => (cert a h).1) cert
  intro x visible
  refine Iff.intro (fun hx => And.intro hx ?_) And.left
  apply Classical.byContradiction
  intro missing
  exact (hidden x hx missing).elim fun a h => visible a h.1 h.2

namespace Swap
def effort (b : Bool) : Nat := if b then 2 else 1
def width (_ : Bool) : Nat := 1
def retain (b : Bool) : Prop := b = false
def source (_ : Bool) : Prop := True
def target (b : Bool) : Prop := b = true

theorem transferFails :
    Front effort width source = Front effort width (fun y => source y /\ retain y) /\
    (forall y, Visible effort width retain y -> (target y <-> target y /\ retain y)) /\
    Not (target false) /\ Front effort width target true /\
    Not (Front effort width (fun y => target y /\ retain y) true) := by
  have d : Dom effort width false true := by unfold Dom effort width; decide
  constructor
  case left =>
    apply suppress (anchor := retain) (fun _ h => And.intro trivial h)
    intro y _ h
    cases y
    case false => exact False.elim (h rfl)
    case true => exact Exists.intro false (And.intro rfl d)
  constructor
  case left =>
    intro y v
    cases y
    case false => simp [target]
    case true => exact False.elim (v false rfl d)
  simp [Front, target, Dom, retain]
end Swap
end Anchors

#print axioms Anchors.chain
#print axioms Anchors.invariant
#print axioms Anchors.suppress
#print axioms Anchors.Swap.transferFails
