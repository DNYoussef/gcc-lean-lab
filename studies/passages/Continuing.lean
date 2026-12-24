import History

/- Carse, section 101. A reading of "one" that needs no final position.
   The order means preserves as a subhistory. The proposal can itself
   be a history. A next state may add much more than the proposal. -/
set_option autoImplicit false
namespace Carse.Notes

variable {S : Type} [PartialOrder S]

def SharedFuture (S : Type) [PartialOrder S] :=
  Nonempty S /\ forall x y : S, exists z, x <= z /\ y <= z

-- Along a comparison, the set of histories admitting a common
-- continuation with a fixed x stays constant if forks can rejoin.
theorem sharedIff : SharedFuture S <-> Connected S /\ CanRejoin S := by
  constructor
  . intro h
    apply Nonempty.elim h.1
    intro x
    refine And.intro (Exists.intro x ?_) (fun _ y z _ _ => h.2 y z)
    intro y
    apply Exists.elim (h.2 x y)
    intro z hz
    exact Chain.add (Chain.add (Chain.same x) (Or.inl hz.1)) (Or.inr hz.2)
  . intro h
    apply Exists.elim h.1
    intro root toAll
    refine And.intro (Nonempty.intro root) ?_
    intro x y
    let joins := fun a => exists z, x <= z /\ a <= z
    have stable : forall a b : S, a <= b -> joins a = joins b := by
      intro a b ab
      apply propext
      constructor
      . intro hab
        apply Exists.elim hab
        intro z hz
        apply Exists.elim (h.2 a b z ab hz.2)
        intro w hw
        exact Exists.intro w (And.intro (le_trans hz.1 hw.2) hw.1)
      . intro hba
        apply Exists.elim hba
        intro z hz
        exact Exists.intro z (And.intro hz.1 (le_trans ab hz.2))
    have same := fun b => constantAlong (link := fun a b : S => a <= b)
      (label := joins) stable (toAll b)
    exact Eq.mp ((same x).symm.trans (same y))
      (Exists.intro x (And.intro le_rfl le_rfl) : joins x)

-- Each call must extend the current position strictly and accommodate
-- the incoming request. The function has no future input.
def Responds (next : S -> S -> S) :=
  forall x y, x < next x y /\ y <= next x y

theorem responseIff :
    (Nonempty S /\ exists next : S -> S -> S, Responds next) <->
    Connected S /\ CanRejoin S /\ (forall x : S, exists y, x < y) := by
  constructor
  . intro h
    apply Exists.elim h.2
    intro next hn
    have c := sharedIff.mp (And.intro h.1 (fun x y =>
      Exists.intro (next x y) (And.intro (hn x y).1.le (hn x y).2)) : SharedFuture S)
    exact And.intro c.1 (And.intro c.2 (fun x => Exists.intro (next x x) (hn x x).1))
  . intro h
    have f := sharedIff.mpr (And.intro h.1 h.2.1)
    have possible : forall x y : S, exists z, x < z /\ y <= z := by
      intro x y
      apply Exists.elim (f.2 x y)
      intro u hu
      apply Exists.elim (h.2.2 u)
      intro z uz
      exact Exists.intro z (And.intro (lt_of_le_of_lt hu.1 uz) (le_trans hu.2 uz.le))
    exact And.intro f.1 (Exists.intro (fun x y => Classical.choose (possible x y))
      (fun x y => Classical.choose_spec (possible x y)))

def respond (next : S -> S -> S) (start : S) (requests : Nat -> S) : Nat -> S
  | 0 => start
  | n+1 => next (respond next start requests n) (requests n)

theorem everyRequest {next : S -> S -> S} (hn : Responds next)
    (start : S) (requests : Nat -> S) :
    StrictMono (respond next start requests) /\
    forall i j, i < j -> requests i <= respond next start requests j := by
  have grows : StrictMono (respond next start requests) :=
    strictMono_nat_of_lt_succ (fun n => (hn (respond next start requests n) (requests n)).1)
  refine And.intro grows ?_
  intro i j ij
  exact le_trans (hn (respond next start requests i) (requests i)).2
    (grows.monotone (show i+1 <= j from ij))

-- A growing history can remain open forever, even with repeated requests.
theorem naturalExample :
    Responds (fun x y : Nat => max (x+1) y) /\ Not (EndsAbove Nat) := by
  constructor
  . intro x y
    exact And.intro (lt_of_lt_of_le (Nat.lt_succ_self x) (le_max_left _ _)) (le_max_right _ _)
  . intro h
    apply Exists.elim (h 0)
    intro m hm
    have eq := (maxTest m).mp hm.2 (m+1) (Nat.le_succ m)
    omega

end Carse.Notes
