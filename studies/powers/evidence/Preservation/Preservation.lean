import Cut
namespace Preservation
open Cut

variable {X : Type} (better : X -> X -> Prop)
variable (chain : forall a b c, better a b -> better b c -> better a c)
variable (strict : forall x, Not (better x x))

def pool (xs : List X) (x : X) := List.Mem x xs

include chain strict in
theorem above (xs : List X) (x : X) :
    (forall y, pool xs y -> Not (better y x)) \/
    (exists y, Front (pool xs) better y /\ better y x) := by
  induction xs with
  | nil => exact Or.inl (fun _ h => by cases h)
  | cons a xs ih =>
    have head : (forall y, pool xs y -> Not (better y a)) -> better a x ->
        exists y, Front (pool (a :: xs)) better y /\ better y x := by
      intro clean ax
      refine Exists.intro a (And.intro (And.intro (List.Mem.head _) ?_) ax)
      intro z hz
      cases hz with
      | head => exact strict a
      | tail _ h => exact clean z h
    cases ih with
    | inl clear =>
      by_cases ax : better a x
      . exact Or.inr (head (fun y hy ya => clear y hy (chain y a x ya ax)) ax)
      . apply Or.inl
        intro y hy
        cases hy with
        | head => exact ax
        | tail _ h => exact clear y h
    | inr hit =>
      cases hit with
      | intro y h =>
        by_cases ay : better a y
        . exact Or.inr (head (fun z hz za => h.1.2 z hz (chain z a y za ay))
            (chain a y x ay h.2))
        . apply Or.inr
          refine Exists.intro y (And.intro (And.intro (List.Mem.tail a h.1.1) ?_) h.2)
          intro z hz
          cases hz with
          | head => exact ay
          | tail _ ht => exact h.1.2 z ht

include chain strict in
theorem exactFilter (xs : List X) (keep : X -> Prop) :
    (forall x, Front (pool xs) better x <->
      Front (fun y => pool xs y /\ keep y) better x) <->
    (forall x, Front (pool xs) better x -> keep x) := by
  constructor
  . exact fun same x h => ((same x).mp h).1.2
  . intro kept
    apply preserve chain
    intro x hx out
    cases above better chain strict xs x with
    | inl clear => exact False.elim (out (kept x (And.intro hx clear)))
    | inr hit =>
      cases hit with
      | intro y h =>
        exact Exists.intro y (And.intro h.1.1 (And.intro (kept y h.1) h.2))

theorem triples (xs : List X) (keep : X -> Prop) (work size loss : X -> Nat) :
    (forall x, Front (pool xs) (Dom work size loss) x <->
      Front (fun y => pool xs y /\ keep y) (Dom work size loss) x) <->
    (forall x, Front (pool xs) (Dom work size loss) x -> keep x) := by
  apply exactFilter
  all_goals unfold Dom; intros; omega

theorem prices32 (xs : List X) (keep : X -> Prop) (work size : X -> Nat) :
    let cheaper := fun y x => work y + 32 * size y < work x + 32 * size x
    (forall x, Front (pool xs) cheaper x <->
      Front (fun y => pool xs y /\ keep y) cheaper x) <->
    (forall x, Front (pool xs) cheaper x -> keep x) := by
  dsimp only
  apply exactFilter
  . exact fun _ _ _ => Nat.lt_trans
  . exact fun _ => Nat.lt_irrefl _

#print axioms above
#print axioms exactFilter
#print axioms triples
#print axioms prices32
end Preservation
