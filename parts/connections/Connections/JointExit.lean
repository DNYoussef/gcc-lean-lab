import Std

/-! # A unanimous route from local reports

A key is everything that can be used by a local decision rule by the
deadline. Every possible key in a world must yield one common safe
answer. The rule is deterministic. There is no extra round of talks. -/

set_option autoImplicit false
namespace Connections.JointExit

variable {W K A : Type}

/-- All keys possible in a world agree on one admissible action.
Even a world without keys must admit some action. -/
def Works (seen : W -> K -> Prop) (ok : W -> A -> Prop) : Prop :=
  exists rule : K -> A, forall w, exists a, ok w a /\
    forall k, seen w k -> rule k = a

/-- Connect worlds by a finite sequence of overlaps in possible keys. -/
inductive Chain (seen : W -> K -> Prop) : W -> W -> Prop where
  | stay (x : W) : Chain seen x x
  | overlap {x y : W} (k : K) : seen x k -> seen y k -> Chain seen x y
  | join {x y z : W} : Chain seen x y -> Chain seen y z -> Chain seen x z

variable {seen : W -> K -> Prop} {ok : W -> A -> Prop}

theorem Chain.back {x y : W} (c : Chain seen x y) : Chain seen y x := by
  induction c with
  | stay => exact .stay _
  | overlap k h j => exact .overlap k j h
  | join _ _ p q => exact .join q p

theorem necessary (h : Works seen ok) (x : W) :
    exists a, forall y, Chain seen x y -> ok y a := by
  cases h; rename_i rule law
  let f (w : W) := Classical.choose (law w)
  have good (w : W) : ok w (f w) /\ forall k, seen w k -> rule k = f w :=
    Classical.choose_spec (law w)
  have constant {v w : W} (l : Chain seen v w) : f v = f w := by
    induction l with
    | stay => rfl
    | overlap k p q => exact ((good _).2 k p).symm.trans ((good _).2 k q)
    | join _ _ p q => exact p.trans q
  exact Exists.intro (f x) (fun y l => by rw [constant l]; exact (good y).1)

-- A shared key connects any two of its possible origins, even if different
-- people supplied it. Include the role in K to forbid such cross-role links.
/-- Exactly one feasibility test per connected class suffices. A default
action allows a total decoder on keys that never occur. -/
theorem component [fallback : Nonempty A] :
    Works seen ok <-> forall x, exists a, forall y, Chain seen x y -> ok y a := by
  constructor
  . exact fun a => necessary a
  intro h
  classical
  let pick (s : W -> Prop) := if yes : exists a, forall y, s y -> ok y a then
    Classical.choose yes else Classical.choice fallback
  let region (k : K) := fun y => exists z, seen z k /\ Chain seen z y
  refine Exists.intro (fun k => pick (region k)) ?_
  intro w
  refine Exists.intro (pick (Chain seen w)) (And.intro ?_ ?_)
  . dsimp only [pick]
    rw [dif_pos (h w)]
    exact Classical.choose_spec (h w) w (.stay w)
  intro k hw
  apply congrArg pick
  funext y
  apply propext
  constructor
  . intro e
    cases e with
    | intro z p => exact .join (.overlap k hw p.1) p.2
  . exact fun t => Exists.intro w (And.intro hw t)

abbrev Pair := Prod Bool Bool
abbrev Key := Prod Bool (Prod Bool Bool)

/-- A role tag if available, the observer's own bit, and optionally disagreement. -/
def view (named flag second : Bool) (w : Pair) : Key :=
  (named && second, (if second then w.2 else w.1), flag && xor w.1 w.2)

def reads (named flag : Bool) (w : Pair) (k : Key) :=
  k = view named flag false w \/ k = view named flag true w

def swap (w : Pair) : Pair := (w.2,w.1)

-- Own bit and a public disagreement bit recover the ordered pair if
-- the observer knows which position is theirs.
theorem namedIff (safe : Pair -> A -> Prop) :
    Works (reads true true) safe <-> forall w, exists a, safe w a := by
  constructor
  . intro h w
    cases necessary h w with
    | intro a yes => exact Exists.intro a (yes w (.stay w))
  intro h
  let decode (k : Key) : Pair := if k.1 then (xor k.2.1 k.2.2,k.2.1)
                                  else (k.2.1,xor k.2.1 k.2.2)
  let f (w : Pair) := Classical.choose (h w)
  refine Exists.intro (fun k => f (decode k)) ?_
  intro w
  refine Exists.intro (f w) (And.intro (Classical.choose_spec (h w)) ?_)
  intro k hk
  apply congrArg f
  cases w with
  | mk x y => cases hk with
    | inl e => rw [e]; cases x <;> cases y <;> rfl
    | inr e => rw [e]; cases x <;> cases y <;> rfl

-- Without roles, swapping the two private reports preserves both keys.
-- Conversely, one common choice on each swap class is sufficient.
theorem anonymousIff (safe : Pair -> A -> Prop) :
    Works (reads false true) safe <->
      forall w, exists a, safe w a /\ safe (swap w) a := by
  constructor
  . intro h w
    have linked : Chain (reads false true) w (swap w) := by
      refine .overlap (view false true false w) (Or.inl rfl) (Or.inr ?_)
      cases w with
      | mk x y => cases x <;> cases y <;> rfl
    cases necessary h w with
    | intro a yes => exact Exists.intro a (And.intro (yes w (.stay w)) (yes _ linked))
  intro h
  cases h (false,false) with
  | intro l hl =>
    cases h (false,true) with
    | intro m hm =>
      cases h (true,true) with
      | intro r hr =>
        let decideRoute (k : Key) := if k.2.2 then m else if k.2.1 then r else l
        refine Exists.intro decideRoute ?_
        intro w
        cases w with
        | mk x y =>
          cases x <;> cases y
          . exact Exists.intro l (And.intro hl.1 (by intro k hk; cases hk <;> subst k <;> rfl))
          . exact Exists.intro m (And.intro hm.1 (by intro k hk; cases hk <;> subst k <;> rfl))
          . exact Exists.intro m (And.intro hm.2 (by intro k hk; cases hk <;> subst k <;> rfl))
          . exact Exists.intro r (And.intro hr.1 (by intro k hk; cases hk <;> subst k <;> rfl))

-- No swap-invariant public label, even one with many values, can
-- enable more common choices if roles stay hidden and own bits stay visible.
def publicKey {S : Type} (signal : Pair -> S) (w : Pair) (k : Prod Bool S) :=
  k = (w.1, signal w) \/ k = (w.2, signal w)

theorem maximal {S : Type} (signal : Pair -> S)
    (anon : forall w, signal w = signal (swap w)) (safe : Pair -> A -> Prop)
    (h : Works (publicKey signal) safe) : Works (reads false true) safe := by
  apply (anonymousIff safe).mpr
  intro w
  have linked : Chain (publicKey signal) w (swap w) :=
    .overlap (w.1, signal w) (Or.inl rfl) (Or.inr (Prod.ext rfl (anon w)))
  cases necessary h w with
  | intro a yes => exact Exists.intro a (And.intro (yes w (.stay w)) (yes _ linked))

def either (w : Pair) (a : Bool) := a = w.1 \/ a = w.2
def first (w : Pair) (a : Bool) := a = w.1

theorem eachAlone (w : Pair) : either w w.1 /\ either w w.2 :=
  And.intro (Or.inl rfl) (Or.inr rfl)

theorem chainFails : Not (Works (reads true false) either) := by
  intro h
  have left : Chain (reads true false) (false,false) (false,true) :=
    .overlap (false,false,false) (Or.inl rfl) (Or.inl rfl)
  have right : Chain (reads true false) (false,true) (true,true) :=
    .overlap (true,true,false) (Or.inr rfl) (Or.inr rfl)
  cases necessary h (false,false) with
  | intro a yes =>
    have no := And.intro (yes _ (.stay _)) (yes _ (.join left right))
    cases a <;> simp [either] at no

theorem fallback : Works (reads false true) either :=
  (anonymousIff either).mpr (fun w => Exists.intro w.1
    (And.intro (Or.inl rfl) (Or.inr rfl)))

theorem rolesMatter :
    Works (reads true true) first /\ Not (Works (reads false true) first) := by
  refine And.intro ((namedIff first).mpr (fun w => Exists.intro w.1 rfl)) ?_
  intro h
  have bad := (anonymousIff first).mp h (false,true)
  simp [first,swap] at bad


/-- Exact identification of a world from any key that occurs there. -/
def Recovers (seen : W -> K -> Prop) : Prop :=
  exists decode : K -> W, forall w k, seen w k -> decode k = w

/-- With roles and disagreement visible, either key identifies both reports. -/
theorem namedRecovers : Recovers (reads true true) := by
  have named := (namedIff (fun w a => a = w)).mpr (fun w => Exists.intro w rfl)
  cases named with
  | intro decode good =>
    refine Exists.intro decode ?_
    intro w k hk
    cases good w with
    | intro a ha => exact (ha.2 k hk).trans ha.1

/-- Recovery supports every pointwise feasible decision problem. -/
theorem worksOfRecovery (rec : Recovers seen) (possible : forall w, exists a, ok w a) :
    Works seen ok := by
  cases rec
  rename_i decode exactKey
  let select (w : W) := Classical.choose (possible w)
  refine Exists.intro (fun k => select (decode k)) ?_
  intro w
  exact Exists.intro (select w) (And.intro (Classical.choose_spec (possible w))
    (fun k hk => congrArg select (exactKey w k hk)))

/-- Anonymous keys suffice for a common allowed recommendation even when
they cannot identify the ordered pair that generated them. -/
theorem agreementWithoutRecovery :
    Works (reads false true) either /\ Not (Recovers (reads false true)) := by
  refine And.intro fallback ?_
  intro rec
  exact rolesMatter.2 (worksOfRecovery rec (fun w => Exists.intro w.1 rfl))

end Connections.JointExit
