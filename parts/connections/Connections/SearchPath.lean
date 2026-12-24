import Std

/-! Full-menu preservation and the archive of a budgeted adaptive search. -/

namespace Connections.PathTest
variable {X S : Type}

def Front (better : X -> X -> Prop) (seen : X -> Prop) (x : X) :=
  seen x /\ forall y, seen y -> Not (better y x)

-- Either this key is shared, or some shared key strictly improves on it.
def Covered (better : X -> X -> Prop) (a b : X -> Prop) :=
  forall x, a x -> b x \/ exists y, a y /\ b y /\ better y x

variable {better : X -> X -> Prop}

/-- If improvement is transitive and every exclusive key in either archive loses
to a shared key, both archives have the same frontier. -/
theorem sameFront (chain : forall x y z, better x y -> better y z -> better x z)
    {a b : X -> Prop} (ab : Covered better a b) (ba : Covered better b a) (x : X) :
    Front better a x <-> Front better b x := by
  have transfer : forall p q, Covered better p q -> Covered better q p ->
      Front better p x -> Front better q x := by
    intro p q pq qp h
    constructor
    . cases pq x h.1 with
      | inl kept => exact kept
      | inr out =>
        cases out with
        | intro z hz => exact False.elim (h.2 z hz.1 hz.2.2)
    . intro y hy beat
      cases qp y hy with
      | inl kept => exact h.2 y kept beat
      | inr out =>
        cases out with
        | intro z hz => exact h.2 z hz.2.1 (chain z y x hz.2.2 beat)
  exact Iff.intro (transfer a b ab ba) (transfer b a ba ab)

-- One visit per slot, including repeated proposals. The state can store
-- history and the remaining random stream. prior is a common paid archive.
def seen (prior : X -> Prop) (next : S -> X -> S) (ask : S -> X) :
    Nat -> S -> X -> Prop
  | 0, _, x => prior x
  | n+1, s, x => x = ask s \/ seen prior next ask n (next s (ask s)) x

variable (prior : X -> Prop) (next : S -> X -> S)

theorem old (ask : S -> X) (n : Nat) (s : S) (x : X) (hx : prior x) :
    seen prior next ask n s x := by
  induction n generalizing s with
  | zero => exact hx
  | succ n ih => exact Or.inr (ih _)

def Guard (better : X -> X -> Prop) (a b : S -> X) :=
  forall s, a s = b s \/ exists y, prior y /\ better y (a s)

private theorem coveredRun (a b : S -> X)
    (sync : forall s, next s (a s) = next s (b s))
    (guard : Guard prior better a b) (n : Nat) (s : S) :
    Covered better (seen prior next a n s) (seen prior next b n s) := by
  induction n generalizing s with
  | zero => exact fun _ h => Or.inl h
  | succ n ih =>
    intro x h
    rw [seen] at h
    cases h with
    | inl now =>
      cases guard s with
      | inl eq => exact Or.inl (Or.inl (now.trans eq))
      | inr hit =>
        cases hit with
        | intro y hy =>
          subst x
          exact Or.inr (Exists.intro y (And.intro (old prior next a _ _ y hy.1)
            (And.intro (old prior next b _ _ y hy.1) hy.2)))
    | inr later =>
      cases ih (next s (a s)) x later with
      | inl kept =>
        rw [sync] at kept
        exact Or.inl (Or.inr kept)
      | inr hit =>
        cases hit with
        | intro z hz =>
          have other := hz.2.1
          rw [sync] at other
          exact Or.inr (Exists.intro z (And.intro (Or.inr hz.1)
            (And.intro (Or.inr other) hz.2.2)))

/-- Matching state transitions and strict prior witnesses suffice at every common budget. -/
theorem safeEdit (chain : forall x y z, better x y -> better y z -> better x z)
    (a b : S -> X) (sync : forall s, next s (a s) = next s (b s))
    (left : Guard prior better a b) (right : Guard prior better b a)
    (n : Nat) (s : S) (x : X) :
    Front better (seen prior next a n s) x <-> Front better (seen prior next b n s) x :=
  sameFront chain (coveredRun prior next a b sync left n s)
    (coveredRun prior next b a (fun t => (sync t).symm) right n s) x

-- Costs for keys 0..4 are 0,0,1,2,3. Both global winners remain.
namespace Toy
abbrev Key := Fin 5
def cost (x : Key) := x.val - 1
def cheaper (x y : Key) := cost x < cost y
def ask (s : Nat) : Key := if s == 0 then 4 else if s == 4 then 0 else 2
def edit (s : Nat) : Key := if ask s == 4 then 3 else ask s
def update (_ : Nat) (x : Key) := 1 + cost x
def run (a : Nat -> Key) := seen (fun _ => False) update a 2 0

/-- Deleting key four preserves both globally cheapest identities. -/
theorem menu :
    cheaper 3 4 /\
    forall x, (Front cheaper (fun _ => True) x <-> x = 0 \/ x = 1) /\
              (Front cheaper (fun k => Not (k = 4)) x <-> x = 0 \/ x = 1) := by
  unfold Front
  unfold cheaper
  decide

/-- Redirecting to a cheaper first proposal can worsen the best result in two visits. -/
theorem changed :
    (forall x, Front cheaper (run ask) x <-> x = 0) /\
    (forall x, Front cheaper (run edit) x <-> x = 2) /\ cost 0 < cost 2 := by
  unfold Front run
  simp only [seen]
  unfold cheaper
  decide
-- Paid key 2 beats both the original proposal 4 and its replacement 3.
-- Coarse feedback gives both proposals the same next state.
def coarse (_ : Nat) (x : Key) := if cost x >= 2 then 4 else 1

/-- Grouping the two reports and paying for a common witness makes this edit safe. -/
theorem guarded (n : Nat) (x : Key) :
    Front cheaper (seen (fun k => k = 2) coarse ask n 0) x <->
    Front cheaper (seen (fun k => k = 2) coarse edit n 0) x := by
  apply safeEdit
  . exact fun _ _ _ => Nat.lt_trans
  . intro s
    unfold edit
    split
    . rename_i h
      rw [eq_of_beq h]
      rfl
    . rfl
  . intro s
    unfold edit
    split
    . rename_i h
      rw [eq_of_beq h]
      exact Or.inr (Exists.intro 2 (And.intro rfl (by unfold cheaper; decide)))
    . exact Or.inl rfl
  . intro s
    unfold edit
    split
    . exact Or.inr (Exists.intro 2 (And.intro rfl (by unfold cheaper; decide)))
    . exact Or.inl rfl
end Toy

end Connections.PathTest
