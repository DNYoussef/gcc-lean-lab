import Std

/-! What extra public information can coexist with exact agreement? -/
namespace Connections.JointInformation

variable {X Y H M A : Type}

/-- Holding both local reports fixed, the instrument can still change. -/
def Extra (m : X -> Y -> H -> M) :=
  exists x y u v, Ne (m x y u) (m x y v)

/-- Each observer must recover the same prescribed decision from its own
report and the common instrument reading. All triples are possible. -/
def Enough (m : X -> Y -> H -> M) (task : X -> Y -> A) :=
  exists left : X -> M -> A, exists right : Y -> M -> A, forall x y h,
    left x (m x y h) = task x y /\ right y (m x y h) = task x y

/-- At a fixed first report, each second report needs its own reading if
it changes the decision. Extra variation needs one further distinct reading.
Option Y is a copy of Y together with one extra point. -/
theorem capacity {m : X -> Y -> H -> M} {task : X -> Y -> A}
    (different : forall x y z, task x y = task x z -> y = z)
    (extra : Extra m) (ok : Enough m task) :
    exists code : Option Y -> M, forall i j, code i = code j -> i = j := by
  cases extra
  rename_i x hx
  cases hx
  rename_i y hy
  cases hy
  rename_i u hu
  cases hu
  rename_i v diff
  cases ok
  rename_i left hl
  cases hl
  rename_i right answer
  have same (z w : Y) (a b : H) (h : m x z a = m x w b) : z = w :=
    different x z w ((answer x z a).1.symm.trans
      ((congrArg (left x) h).trans (answer x w b).1))
  have spare (z : Y) (h : m x y v = m x z u) : False := by
    have yz := same _ _ _ _ h
    subst z
    exact diff h.symm
  refine Exists.intro (fun i => i.elim (m x y v) (fun z => m x z u)) ?_
  intro i j h
  cases i <;> cases j
  . rfl
  . exact False.elim (spare _ h)
  . exact False.elim (spare _ h.symm)
  . exact congrArg some (same _ _ u u h)

def total (x y : Bool) := x.toNat + y.toNat

/-- Even a single fixed row forces three readings. -/
theorem binary (m : Bool -> Bool -> Bool -> Bool) (extra : Extra m) :
    Not (Enough m total) := by
  intro ok
  have separate : forall x y z, total x y = total x z -> y = z := by decide
  have emb := capacity separate extra ok
  cases emb
  rename_i code inj
  have p : Ne (code none) (code (some false)) := fun h => by cases inj _ _ h
  have q : Ne (code none) (code (some true)) := fun h => by cases inj _ _ h
  have r : Ne (code (some false)) (code (some true)) := fun h => by cases inj _ _ h
  have impossible : forall a b c : Bool, Ne a b -> Ne a c -> Ne b c -> False := by decide
  exact impossible _ _ _ p q r

/-- An alarm only when both loads are present and the joint condition holds. -/
def alarm (x y h : Bool) := x && y && h

theorem alarmLimit : Extra alarm /\ Not (Enough alarm total) := by
  have h : Extra alarm := Exists.intro true (Exists.intro true
    (Exists.intro false (Exists.intro true (by decide))))
  exact And.intro h (binary alarm h)

/-- A lamp indicates mixed loads, or equal loads in either of two conditions. -/
def lamp (x y h : Bool) : Fin 3 := if x != y then 1 else if h then 2 else 0

def readLamp (localLoad : Bool) (v : Fin 3) : Nat :=
  if v == 1 then 1 else 2*localLoad.toNat

theorem tight : Extra lamp /\ Enough lamp total := by
  constructor
  . exact Exists.intro false (Exists.intro false (Exists.intro false
      (Exists.intro true (by decide))))
  . exact Exists.intro readLamp (Exists.intro readLamp (by decide))

/-- The three-valued lamp on its own cannot determine the total. -/
theorem alone :
    Not (exists d : Fin 3 -> Nat, forall x y h, d (lamp x y h) = total x y) := by
  intro e
  cases e
  rename_i d hd
  have p : d 0 = 0 := hd false false false
  have q : d 0 = 2 := hd true true false
  omega

/-- Conversely, reporting whether the loads differ suffices without any extra variation. -/
theorem plain :
    let m := fun (x y : Bool) (_ : Bool) => x != y
    Not (Extra m) /\ Enough m total := by
  intro m
  constructor
  . unfold Extra m
    decide
  . let d := fun (x : Bool) (v : Bool) => if v then 1 else 2*x.toNat
    exact Exists.intro d (Exists.intro d (by unfold m d; decide))

end Connections.JointInformation
