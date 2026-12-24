import Threshold
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open Observer.Decision PaidObservation
open scoped Classical
namespace SafetyThreshold

variable {W I A : Type} (m : Model W I A)

def charges : List I -> Real
  | [] => 0
  | i :: xs => m.price i + charges xs

theorem charges_nonneg (xs : List I) : 0 <= charges m xs := by
  induction xs with
  | nil => exact le_rfl
  | cons i xs ih => exact add_nonneg (m.paid i) ih

private theorem erase_le (i : I) (xs : List I) :
    charges m (rest xs i) <= charges m xs := by
  induction xs with
  | nil => exact le_rfl
  | cons j xs ih =>
    by_cases e : j = i
    . subst j
      simpa [rest, charges] using le_trans ih (le_add_of_nonneg_left (m.paid i))
    . simpa [rest, charges, e] using add_le_add_right ih (m.price j)

theorem spend (i : I) (xs : List I) (present : Membership.mem xs i) :
    m.price i + charges m (rest xs i) <= charges m xs := by
  induction xs with
  | nil => cases present
  | cons j xs ih =>
    by_cases e : j = i
    . subst j
      simpa [rest, charges] using add_le_add_right (erase_le m i xs) (m.price i)
    . have left := ih ((List.mem_cons.mp present).resolve_left (Ne.symm e))
      simpa [rest, charges, e, add_left_comm] using add_le_add_right left (m.price j)

variable [Fintype W] [Nonempty W] [Fintype A] [Nonempty A]

def largest : Real :=
  Finset.univ.sup' Finset.univ_nonempty (fun a =>
    Finset.univ.sup' Finset.univ_nonempty (m.loss a))

theorem within (a : A) (w : W) : m.loss a w <= largest m := by
  have all : largest m <= largest m := le_rfl
  unfold largest at all
  rw [Finset.sup'_le_iff] at all
  exact (Finset.sup'_le_iff _ _).mp (all a (Finset.mem_univ a)) w (Finset.mem_univ w)

def bound (xs : List I) := charges m xs + largest m

variable (ok : A -> W -> Prop) (base : forall a w, 0 <= m.loss a w)
include base

private theorem enough (n : Nat) (xs : List I) (s : W -> Prop) (t : Tree I A)
    (b : Real) (budget : bound m xs <= b) (safe : Safe m ok n (Membership.mem xs) s t) :
    Fits m n (Membership.mem xs) s b t := by
  have terminal (d : Nat) (ys : List I) (u : W -> Prop) (a : A)
      (z : Real) (hz : bound m ys <= z) : Fits m d (Membership.mem ys) u z (.stop a) := by
    have upper (w : W) : m.loss a w <= z :=
      le_trans (within m a w) (le_trans (le_add_of_nonneg_left (charges_nonneg m ys)) hz)
    rw [Fits]
    exact And.intro (le_trans (base a _) (upper (Classical.arbitrary W))) (fun w _ => upper w)
  induction n generalizing xs s t b with
  | zero =>
    cases t with
    | stop a => exact terminal _ _ _ _ _ budget
    | ask _ _ => simp [Safe] at safe
  | succ n ih =>
    cases t with
    | stop a => exact terminal _ _ _ _ _ budget
    | ask i k =>
      rw [Safe] at safe
      have paid := spend m i xs safe.1
      have left : bound m (rest xs i) <= b - m.price i := by
        unfold bound at budget
        unfold bound
        linarith only [paid, budget]
      have nn := le_trans (base (Classical.arbitrary A) (Classical.arbitrary W)) (within m _ _)
      have afford := le_trans (add_nonneg (charges_nonneg m (rest xs i)) nn) left
      rw [Fits]
      refine And.intro safe.1 (And.intro (sub_nonneg.mp afford) ?_)
      intro y hy
      have eq : Membership.mem (rest xs i) = (fun j => Membership.mem xs j /\ Ne j i) :=
        funext (fun j => propext (mem_rest xs i j))
      rw [<- eq]
      apply ih _ _ _ _ left
      rw [eq]
      exact safe.2 y hy

theorem charge_bound (n : Nat) (menu : List I) (s : W -> Prop) (t : Tree I A)
    (safe : Safe m ok n (Membership.mem menu) s t) :
    Fits m n (Membership.mem menu) s (bound m menu) t :=
  enough m ok base n menu s t _ le_rfl safe

theorem calibrated (n : Nat) (menu : List I) (s : W -> Prop) :
    plan (billed m ok (bound m menu + 1)) n menu s < bound m menu + 1 <->
    Exists fun t => Safe m ok n (Membership.mem menu) s t :=
  threshold m ok _ base n menu s _ (lt_add_one _) (charge_bound m ok base n menu s)

omit base

def demo : Model Unit Unit Unit :=
  finiteModel (fun _ _ => 0) (fun _ => 0) (fun _ => 3)
    (fun _ => by norm_num) (fun _ _ => 5)

def demoTree : Tree Unit Unit := .ask () (fun _ => .stop ())

theorem example_bound :
    bound demo [()] = 8 /\
    Safe demo (fun _ _ => True) 1 (Membership.mem [()]) (fun _ => True) demoTree := by
  constructor
  . norm_num [bound, charges, largest, demo, finiteModel]
  . simp [Safe, demoTree]

theorem example_tight (b : Real) :
    Fits demo 1 (Membership.mem [()]) (fun _ => True) b demoTree <-> 8 <= b := by
  simp only [demoTree, Fits]
  constructor
  . intro h
    have live : after (fun _ => True) demo.mu demo.err () 0 () := by
      norm_num [after, demo, finiteModel]
    have cost := (h.2.2 0 (Exists.intro () live)).2 () live
    change (5 : Real) <= b - 3 at cost
    linarith
  . intro h
    refine And.intro (.head _) (And.intro ?_ ?_)
    . change (3 : Real) <= b
      linarith
    intro y _
    constructor
    . change (0 : Real) <= b - 3
      linarith
    intro w _
    change (5 : Real) <= b - 3
    linarith

#print axioms SafetyThreshold.charge_bound
#print axioms SafetyThreshold.calibrated
#print axioms SafetyThreshold.example_bound
#print axioms SafetyThreshold.example_tight
end SafetyThreshold
