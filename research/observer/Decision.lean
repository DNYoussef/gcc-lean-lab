import GlobalRecovery
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Finite-horizon, deterministic worst-case decisions. Earlier records
restrict the initial candidates. With nonnegative test radii, the true
world survives the branch for its actual reading if that reading satisfies
the error bound. This is the operational interpretation of `adaptive_iff`.
The cost of a test and the loss of an action share units. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Decision
open Observer.Recovery Fuller.Belief
variable {W I A Y : Type}

def after (s : W -> Prop) (mu : I -> W -> Real) (err : I -> Real)
    (i : I) (y : Real) (w : W) := s w /\ abs (y - mu i w) <= err i

def act (loss : A -> W -> Real) (s : W -> Prop) (b : Real) :=
  0 <= b /\ Exists fun a => forall w, s w -> loss a w <= b

/-- A feasible budget admits a decision now or a test backed by
a feasible continuation at every possible reading. -/
def search (finish : (W -> Prop) -> Real -> Prop)
    (mu : I -> W -> Real) (err cost : I -> Real) :
    Nat -> (I -> Prop) -> (W -> Prop) -> Real -> Prop
  | 0, _, s, b => finish s b
  | n+1, menu, s, b => finish s b \/
    Exists fun i => menu i /\ cost i <= b /\
      forall y, (Exists fun w => after s mu err i y w) ->
        search finish mu err cost n (fun j => menu j /\ Ne j i)
          (after s mu err i y) (b - cost i)

variable (mu : I -> W -> Real) (err cost : I -> Real) (loss : A -> W -> Real)

/-- Shrinking the initial version space or making future measurements
more precise cannot destroy an achievable guarantee. -/
theorem refine_budget {fine : I -> Real} (better : forall i, fine i <= err i)
    (n : Nat) (menu : I -> Prop) (s u : W -> Prop) (sub : forall w, u w -> s w)
    (b : Real) (h : search (act loss) mu err cost n menu s b) :
    search (act loss) mu fine cost n menu u b := by
  have narrow (p q : W -> Prop) (z : Real) (le : forall w, q w -> p w)
      (a : act loss p z) : act loss q z := by
    cases a.2; rename_i x hx
    exact And.intro a.1 (Exists.intro x (fun w hw => hx w (le w hw)))
  induction n generalizing menu s u b with
  | zero => exact narrow s u b sub h
  | succ n ih =>
    rw [search] at h
    rw [search]
    cases h with
    | inl a => exact Or.inl (narrow s u b sub a)
    | inr a =>
      cases a; rename_i i hi
      refine Or.inr (Exists.intro i (And.intro hi.1 (And.intro hi.2.1 ?_)))
      intro y live
      have poss (w : W) (hw : after u mu fine i y w) : after s mu err i y w :=
        And.intro (sub w hw.1) (le_trans hw.2 (better i))
      apply ih _ _ _ poss
      apply hi.2.2 y
      cases live; rename_i w hw
      exact Exists.intro w (poss w hw)

/-- If continuation prices are sharp and each test has a worst reachable
reading, compare the best immediate action to every cost plus worst
continuation. A finite world list gives only finitely many subsets. -/
theorem bellman (n : Nat) (menu : I -> Prop) (s : W -> Prop)
    (now : Real) (future : I -> Real -> Real) (worst : I -> Real)
    (direct : forall b, act loss s b <-> now <= b)
    (next : forall i, menu i -> forall y, (Exists fun w => after s mu err i y w) ->
      forall b, search (act loss) mu err cost n (fun j => menu j /\ Ne j i)
        (after s mu err i y) b <-> future i y <= b)
    (peak : forall i, menu i -> 0 <= worst i /\
      (Exists fun y => (Exists fun w => after s mu err i y w) /\ future i y = worst i) /\
      forall y, (Exists fun w => after s mu err i y w) -> future i y <= worst i)
    (b : Real) :
    search (act loss) mu err cost (n+1) menu s b <->
      now <= b \/ Exists fun i => menu i /\ cost i + worst i <= b := by
  rw [search,direct]
  apply or_congr Iff.rfl
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  have p := peak i hi
  constructor
  . intro h
    cases p.2.1; rename_i y hy
    have a := (next i hi y hy.1 _).mp (h.2 y hy.1)
    linarith only [a,hy.2]
  intro h
  refine And.intro (by linarith only [h,p.1]) ?_
  intro y hy
  apply (next i hi y hy _).mpr
  linarith only [h,p.2.2 y hy]

/-- A candidate stop with worst loss b is optimal iff no affordable first
test has guaranteed continuations under any strictly smaller budget. -/
theorem stop_iff (n : Nat) (menu : I -> Prop) (s : W -> Prop) (b : Real)
    (best : IsLeast (setOf (act loss s)) b) :
    IsLeast (setOf (search (act loss) mu err cost (n+1) menu s)) b <->
    forall d : Real, d < b -> forall i, menu i -> cost i <= d ->
      Exists fun y => (Exists fun w => after s mu err i y w) /\
        Not (search (act loss) mu err cost n (fun j => menu j /\ Ne j i)
          (after s mu err i y) (d-cost i)) := by
  classical
  constructor
  . intro opt d lt i hi hd
    by_contra! no
    apply (not_le_of_gt lt)
    apply opt.2
    change search _ _ _ _ _ _ _ _
    rw [search]
    exact Or.inr (Exists.intro i (And.intro hi (And.intro hd no)))
  intro block
  constructor
  . change search _ _ _ _ _ _ _ _
    rw [search]
    exact Or.inl best.1
  intro d hd
  change search _ _ _ _ _ _ _ _ at hd
  rw [search] at hd
  cases hd with
  | inl a => exact best.2 a
  | inr a =>
    cases a; rename_i i hi
    apply le_of_not_gt
    intro lt
    cases block d lt i hi.1 hi.2.1; rename_i y bad
    exact bad.2 (hi.2.2 y bad.1)

/-- At a proposed radius increase, every rival must still violate
some bound. This criterion does not assume a least destabilizing increase. -/
theorem stable_iff {J : Type} (pred : J -> W -> Real) (obs rad : J -> Real)
    (answer : W -> Y) (current : Y) (d : Real) :
    (forall w, (forall j, abs (obs j - pred j w) <= rad j + d) ->
      answer w = current) <->
    forall w, Ne (answer w) current ->
      Exists fun j => d < abs (obs j - pred j w) - rad j := by
  constructor
  . intro h w ne
    by_contra! no
    exact ne (h w (fun j => by linarith [no j]))
  intro h w fits
  by_contra ne
  cases h w ne; rename_i j hj
  linarith [fits j]

/-- The strict quality threshold for a single new measurement. -/
theorem quality_iff [Nonempty Y] (s : W -> Prop) (answer : W -> Y) (i : I) :
    Recovers (fun w y => after s mu err i y w) answer <->
    forall u v, s u -> s v -> Ne (answer u) (answer v) ->
      2*err i < abs (mu i u - mu i v) := by
  rw [unique_iff]
  constructor
  . intro h u v hu hv ne
    by_contra! small
    have a := abs_le.mp small
    apply ne
    apply h ((mu i u + mu i v)/2)
    . exact And.intro hu (abs_le.mpr (And.intro (by linarith) (by linarith)))
    exact And.intro hv (abs_le.mpr (And.intro (by linarith) (by linarith)))
  intro h y u v hu hv
  by_contra ne
  have a := h u v hu.1 hv.1 ne
  have l := abs_le.mp hu.2
  have r := abs_le.mp hv.2
  exact (not_le_of_gt a) (abs_le.mpr (And.intro (by linarith) (by linarith)))

/-- Decode the true answer with a supplementary fixed-size packet
from a sender who knows the terminal record. Zero bits means one action. -/
abbrev Code (W Y : Type) (k : Nat) := Prod (W -> Packet k) (Packet k -> Y)

def miss [DecidableEq Y] (answer : W -> Y) (k : Nat) (a : Code W Y k) (w : W) : Real :=
  if a.2 (a.1 w) = answer w then 0 else 1

def room (answer : W -> Y) (k : Nat) (s : W -> Prop) (b : Real) :=
  0 <= b /\ forall r : Unit, Finite (Answers (fun w _ => s w) answer r) /\
    Nat.card (Answers (fun w _ => s w) answer r) <= 2^k

theorem terminal_iff [DecidableEq Y] [Nonempty Y] (answer : W -> Y)
    (k : Nat) (s : W -> Prop) (b : Real) (small : b < 1) :
    act (miss answer k) s b <-> room answer k s b := by
  unfold act room
  rw [<- shared_iff (fun w (_ : Unit) => s w) answer k]
  constructor
  . intro h
    cases h.2; rename_i a ha
    refine And.intro h.1 (Exists.intro (fun _ => a.1) (Exists.intro (fun _ => a.2) ?_))
    intro w _ hw
    have x := ha w hw
    unfold miss at x
    split at x
    . assumption
    linarith
  intro h
  cases h.2; rename_i send ht
  cases ht; rename_i read ok
  refine And.intro h.1 (Exists.intro (send (),read ()) ?_)
  intro w hw
  simpa [miss,ok w () hw] using h.1

/-- The decision tree meets a sub-unit worst-case budget for unit
misclassification loss iff it can pay for tests until each possible
terminal record has at most one answer per supplementary packet.
The test choice and the final code may depend on previous readings. -/
theorem adaptive_iff [DecidableEq Y] [Nonempty Y] (answer : W -> Y)
    (k n : Nat) (menu : I -> Prop) (s : W -> Prop) (b : Real)
    (nonneg : forall i, 0 <= cost i) (small : b < 1) :
    search (act (miss answer k)) mu err cost n menu s b <->
    search (room answer k) mu err cost n menu s b := by
  induction n generalizing menu s b with
  | zero => exact terminal_iff answer k s b small
  | succ n ih =>
    rw [search,search,terminal_iff answer k s b small]
    apply or_congr Iff.rfl
    apply exists_congr
    intro i
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply forall_congr'
    intro y
    exact imp_congr_right (fun _ => ih _ _ _ (by linarith [nonneg i]))

end Observer.Decision
