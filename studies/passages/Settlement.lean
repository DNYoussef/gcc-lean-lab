import Carse.Counterexamples

/- On the date at which one can distinguish a growing language from
   a settled one. We use the very same counterexample as the audit.
   A reading is an ID. Preserving that ID says nothing about its meaning. -/
set_option autoImplicit false
namespace Carse.Notes
open CategoryTheory Carse.Alignment.Counterexamples

def capped (k : Nat) : ExplanationFunctor Nat where
  interp := {
    obj := fun n => Fin (min n k + 1)
    map := fun f => asHom (fun x => Fin.castLE
      (Nat.succ_le_succ (min_le_min (leOfHom f) (le_refl k))) x)
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl
  }
  settledAt := k
  stabilizes := by
    intro d f
    constructor
    . intro x y e
      exact Fin.ext (congrArg (@Fin.val (min d k + 1)) e)
    . intro y
      change Fin (min d k + 1) at y
      exact Exists.intro (Fin.mk y.val (by omega)) (Fin.ext rfl)

-- Include every retained ID. This is an embedding even after settlement.
def keep (k : Nat) : NatTrans (capped k).interp moralDriftMyth.interp where
  app := fun n => asHom (fun x => Fin.castLE (Nat.succ_le_succ (min_le_left n k)) x)
  naturality := fun _ _ _ => rfl

-- Send all newer IDs to the last retained ID. The operation commutes
-- with every arrow, including those that cross the date of settlement.
def clip (k : Nat) : NatTrans moralDriftMyth.interp (capped k).interp where
  app := fun n => asHom (fun (x : Fin (n+1)) =>
    Fin.mk (min x.val k) (show min x.val k < min n k + 1 by omega))
  naturality := fun _ _ _ => rfl

-- A retraction at every era. The maps are natural by construction.
theorem retained (k n : Nat) (x : (capped k).interp.obj n) :
    (clip k).app n ((keep k).app n x) = x := by
  change Fin (min n k + 1) at x
  apply Fin.ext
  change min x.val k = x.val
  omega

-- No loss through time k, for arbitrarily large k.
theorem exactPrefix {k n : Nat} (early : n <= k) (x : moralDriftMyth.interp.obj n) :
    (keep k).app n ((clip k).app n x) = x := by
  change Fin (n + 1) at x
  apply Fin.ext
  change min x.val k = x.val
  omega

theorem firstLoss (k : Nat) :
    Not (Function.Injective ((clip k).app (k+1))) := by
  let a : Fin (k+1+1) := Fin.mk k (by omega)
  let b : Fin (k+1+1) := Fin.mk (k+1) (by omega)
  intro inj
  have same : (clip k).app (k+1) a = (clip k).app (k+1) b := by
    apply Fin.ext
    change min k k = min (k+1) k
    omega
  have bad : k = k+1 := congrArg Fin.val (inj same)
  omega

theorem prefixBijections {k : Nat} :
    (forall n, n <= k -> Function.Bijective ((clip k).app n)) /\
    Not (Nonempty (Iso moralDriftMyth.interp (capped k).interp)) := by
  refine And.intro ?_ (moralDrift_avoids_formal_lockin (capped k))
  intro n early
  constructor
  . intro x y eq
    exact (exactPrefix early x).symm.trans
      ((congrArg ((keep k).app n) eq).trans (exactPrefix early y))
  . exact fun x => Exists.intro ((keep k).app n x) (retained k n x)

end Carse.Notes
