import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max

/- S is the available decision state, which can be a set of possible
   worlds or a full observed history. All admissible successor states
   must be handled. Empty successor sets count as dead ends. -/
set_option autoImplicit false
namespace Frontier.Horizon

variable {S A : Type}
variable (live : S -> Prop) (step : S -> A -> S -> Prop)

def can : Nat -> S -> Prop
  | 0, x => live x
  | n+1, x => live x /\ exists a, (exists y, step x a y) /\
      forall y, step x a y -> can n y

def invariant (start : S) :=
  exists region : S -> Prop, region start /\ forall x, region x ->
    live x /\ exists a, (exists y, step x a y) /\ forall y, step x a y -> region y

theorem shorter {n m : Nat} (le : n <= m) (x : S) :
    can live step m x -> can live step n x := by
  induction n generalizing m x with
  | zero =>
    cases m with
    | zero => exact id
    | succ _ => exact fun h => h.1
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      intro h
      cases h.2; rename_i a ha
      exact And.intro h.1 (Exists.intro a (And.intro ha.1
        (fun y t => ih (Nat.le_of_succ_le_succ le) y (ha.2 y t))))

theorem fromInvariant (x : S) (h : invariant live step x) :
    forall n, can live step n x := by
  cases h; rename_i region cert
  suffices result : forall n y, region y -> can live step n y from
    fun n => result n x cert.1
  intro n
  induction n with
  | zero => exact fun y hy => (cert.2 y hy).1
  | succ n ih =>
    intro y hy
    have c := cert.2 y hy
    cases c.2; rename_i a ha
    exact And.intro c.1 (Exists.intro a (And.intro ha.1
      (fun z t => ih z (ha.2 z t))))

-- The first move may depend on the test horizon. With finitely many
-- moves, some single move must leave all horizons open.
theorem infiniteIff [Fintype A] (x : S) :
    invariant live step x <-> forall n, can live step n x := by
  classical
  refine Iff.intro (fromInvariant live step x) ?_
  intro ok
  refine Exists.intro (fun y => forall n, can live step n y) (And.intro ok ?_)
  intro y hy
  refine And.intro (hy 0) ?_
  let works (a : A) (n : Nat) := (exists z, step y a z) /\
    forall z, step y a z -> can live step n z
  have first : exists a, forall n, works a n := by
    by_contra! bad
    let limit (a : A) := Classical.choose (bad a)
    let stop := Finset.univ.sup limit
    cases (hy (stop+1)).2; rename_i a good
    have bound : limit a <= stop := Finset.le_sup (f := limit) (Finset.mem_univ a)
    exact Classical.choose_spec (bad a) (And.intro good.1
      (fun z t => shorter live step bound z (good.2 z t)))
  cases first; rename_i a ha
  exact Exists.intro a (And.intro (ha 0).1 (fun z t n => (ha n).2 z t))

-- A region certificate gives a single policy on the available records.
-- Check the abstraction against a physical run before transferring safety.
theorem transfer {Z : Type} [Nonempty A] (view : Z -> S)
    (physical : Z -> A -> Z -> Prop) (protectedState : Z -> Prop)
    (covers : forall z a w, physical z a w -> step (view z) a (view w))
    (available : forall z a, exists w, physical z a w)
    (sound : forall z, live (view z) -> protectedState z)
    (start : Z) (ok : invariant live step (view start)) :
    exists policy : S -> A, (exists path : Nat -> Z, path 0 = start /\
      forall n, physical (path n) (policy (view (path n))) (path (n+1))) /\
      forall run : Nat -> Z, run 0 = start ->
      (forall n, physical (run n) (policy (view (run n))) (run (n+1))) ->
      forall n, protectedState (run n) := by
  classical
  cases ok; rename_i region cert
  let policy := fun x => if h : region x then Classical.choose (cert.2 x h).2
    else Classical.arbitrary A
  refine Exists.intro policy (And.intro ?_ ?_)
  . let path : Nat -> Z := fun n => Nat.rec (motive := fun _ => Z) start (fun _ z => Classical.choose (available z (policy (view z)))) n
    exact Exists.intro path (And.intro rfl (fun n => Classical.choose_spec
      (available (path n) (policy (view (path n))))))
  intro run h0 moves
  have inside : forall n, region (view (run n)) := by
    intro n
    induction n with
    | zero => rw [h0]; exact cert.1
    | succ n ih =>
      have next := covers _ _ _ (moves n)
      simp only [policy, dif_pos ih] at next
      exact (Classical.choose_spec (cert.2 _ ih).2).2 _ next
  exact fun n => sound _ (cert.2 _ (inside n)).1

-- At entry one chooses a natural lifetime. Each later step consumes
-- one tick. All finite tests pass, but no viable region contains entry.
def countdown : Option Nat -> Nat -> Option Nat -> Prop
  | none, a, y => y = some a
  | some 0, _, _ => False
  | some (k+1), _, y => y = some k

theorem ticks (n k : Nat) :
    can (fun _ => True) countdown n (some k) <-> n <= k := by
  induction n generalizing k with
  | zero => simp [can]
  | succ n ih =>
    cases k with
    | zero => simp [can, countdown]
    | succ k => simp [can, countdown, ih]

theorem unlimitedMenu :
    (forall n, can (fun _ => True) countdown n none) /\
    Not (invariant (fun _ => True) countdown none) := by
  constructor
  . intro n
    cases n with
    | zero => exact trivial
    | succ m =>
      refine And.intro trivial (Exists.intro m (And.intro (Exists.intro (some m) rfl) ?_))
      intro z hz
      change z = some m at hz
      rw [hz]
      exact (ticks m m).mpr le_rfl
  . intro h
    cases h; rename_i region cert
    cases (cert.2 _ cert.1).2; rename_i a ha
    have good : invariant (fun _ => True) countdown (some a) :=
      Exists.intro region (And.intro (ha.2 (some a) rfl) cert.2)
    exact Nat.not_succ_le_self a ((ticks (a+1) a).mp
      (fromInvariant _ _ _ good (a+1)))

end Frontier.Horizon
