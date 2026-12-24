import Carse.Cooperation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A settlement has one real coordinate, e.g. the date of handover.
   Each civilization has a moving ideal and its own tolerance. The
   decision is simultaneous in logical time, with asynchronous records. -/
set_option autoImplicit false
noncomputable section
namespace Sol.Delayed
open Carse.Cooperation

-- Absolute drift per tick implies an uncertainty interval after n ticks.
theorem drift (x : Nat -> Real) (speed : Real)
    (steps : forall k, |x (k+1) - x k| <= speed) (t n : Nat) :
    |x (t+n) - x t| <= n * speed := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := abs_add_le (x (t+n+1) - x (t+n)) (x (t+n) - x t)
    rw [sub_add_sub_cancel] at h
    rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * speed)]
    exact h.trans (add_le_add (steps _) ih)

structure Record where
  center : Real
  radius : Real
  tol : Real
  nonneg : 0 <= radius

def accepts (r : Record) (a : Real) :=
  forall actual : Real, |actual - r.center| <= r.radius -> |a - actual| <= r.tol

def low (r : Record) := r.center + r.radius - r.tol
def high (r : Record) := r.center - r.radius + r.tol

theorem endpoints (r : Record) (a : Real) :
    accepts r a <-> low r <= a /\ a <= high r := by
  unfold accepts low high
  have pos := r.nonneg
  constructor
  . intro ok
    have first := abs_le.mp (ok (r.center + r.radius) (by rw [abs_le]; constructor <;> linarith))
    have last := abs_le.mp (ok (r.center - r.radius) (by rw [abs_le]; constructor <;> linarith))
    constructor <;> linarith
  . intro bounds actual mem
    rw [abs_le] at mem
    rw [abs_le]
    constructor <;> linarith

variable {W I R P : Type}
variable (obs : I -> W -> R) (data : W -> P -> Record)

-- Signers I and affected parties P can differ. A record may include a
-- shared transcript or local measurements. No central pooling assumed.
theorem agreementWindow :
    (exists f, Implementable obs f /\ forall w p, accepts (data w p) (f w)) <->
    forall w u, Linked obs w u -> forall p q, low (data w p) <= high (data u q) := by
  constructor
  . intro solution w u link p q
    cases solution with
    | intro f h =>
      have b := (endpoints _ _).mp (h.2 w p)
      have c := (endpoints _ _).mp (h.2 u q)
      rw [constantOnLinks obs h.1 link] at b
      exact b.1.trans c.2
  . intro pair
    apply (agreementIff obs (fun w a => forall p, accepts (data w p) a)).mpr
    intro x
    let lows : Set Real := fun a => exists w, Linked obs x w /\ exists p, a = low (data w p)
    have mem : forall w, Linked obs x w -> forall p, Membership.mem lows (low (data w p)) :=
      fun w h p => Exists.intro w (And.intro h (Exists.intro p rfl))
    have ub : forall w, Linked obs x w -> forall p a, Membership.mem lows a -> a <= high (data w p) := by
      intro w hw p a ha
      cases ha with
      | intro y hy =>
        cases hy.2 with
        | intro q eq =>
          rw [eq]
          exact pair y w (.chain (.rev hy.1) hw) q p
    refine Exists.intro (sSup lows) ?_
    intro w hw p
    exact (endpoints _ _).mpr (And.intro
      (le_csSup (Exists.intro _ (fun {a} ha => ub w hw p a ha)) (mem w hw p))
      (csSup_le (Exists.intro _ (mem w hw p)) (fun a ha => ub w hw p a ha)))

-- Possibly unequal tolerances, independent lags and two different reported centers.
-- Each party must also have enough tolerance for its own uncertainty.
theorem twoParties (r s : Record) :
    (exists a, accepts r a /\ accepts s a) <->
    r.radius <= r.tol /\ s.radius <= s.tol /\
      |r.center - s.center| + r.radius + s.radius <= r.tol + s.tol := by
  simp only [endpoints, low, high]
  constructor
  . rintro h
    cases h with
    | intro a ha =>
      have bound : |r.center - s.center| <= r.tol + s.tol - r.radius - s.radius := by
        rw [abs_le]; constructor <;> linarith
      exact And.intro (by linarith) (And.intro (by linarith) (by linarith))
  . intro h
    have b : |r.center - s.center| <= r.tol + s.tol - r.radius - s.radius := by linarith
    rw [abs_le] at b
    refine Exists.intro (max (r.center+r.radius-r.tol) (s.center+s.radius-s.tol)) ?_
    exact And.intro (And.intro (le_max_left _ _) (max_le (by linarith) (by linarith)))
      (And.intro (le_max_right _ _) (max_le (by linarith) (by linarith)))

-- Separate sensors can jointly identify the world even though no
-- private agreement is possible. A public bit in this binary example is sufficient.
def demand (w : Bool) (_ : Unit) : Record :=
  {center := if w then 5 else 0, radius := 1, tol := 2, nonneg := by norm_num}

def lag (i w : Bool) := if i then w else false

theorem staleSigner :
    Function.Injective (fun w => (lag true w, lag false w)) /\
    Not (exists f, Implementable lag f /\ forall w p, accepts (demand w p) (f w)) := by
  constructor
  . intro a b eq
    simpa [lag] using congrArg Prod.fst eq
  . intro h
    have bad := (agreementWindow lag demand).mp h true false (.same false rfl) () ()
    norm_num [low, high, demand] at bad

theorem refreshed :
    exists f, Implementable (fun i w => (lag i w,w)) f /\
      forall w p, accepts (demand w p) (f w) := by
  refine Exists.intro (fun w => if w then 5 else 0) (And.intro ?_ ?_)
  . exact fun _ => Exists.intro (fun x => if x.2 then 5 else 0) (fun _ => rfl)
  . intro w p
    cases w <;> norm_num [endpoints, demand, low, high]

end Sol.Delayed
