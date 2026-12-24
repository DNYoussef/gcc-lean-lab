import FiniteRule

set_option autoImplicit false
noncomputable section
open Observer.Decision PaidObservation
open scoped Classical
namespace SafetyThreshold

variable {W I A : Type}
variable (m : Model W I A) (ok : A -> W -> Prop) (p : Real)

/-- Charge once on each failing terminal path. -/
def billed : Model W I A :=
  {m with loss := fun a w => m.loss a w + if ok a w then 0 else p}

/-- Legality and protection for every possible reading, independent of prices. -/
def Safe : Nat -> (I -> Prop) -> (W -> Prop) -> Tree I A -> Prop
  | _, _, s, .stop a => forall w, s w -> ok a w
  | 0, _, _, .ask _ _ => False
  | n+1, menu, s, .ask i k => menu i /\
      forall y, (Exists fun w => after s m.mu m.err i y w) ->
        Safe n (fun j => menu j /\ Ne j i) (after s m.mu m.err i y) (k y)

variable (base : forall a w, 0 <= m.loss a w)
include base

theorem below (n : Nat) (menu : I -> Prop) (s : W -> Prop) (t : Tree I A)
    (b : Real) (low : b < p) :
    Fits (billed m ok p) n menu s b t <->
    Fits m n menu s b t /\ Safe m ok n menu s t := by
  induction n generalizing menu s t b with
  | zero =>
    cases t with
    | ask _ _ => simp [Fits, Safe]
    | stop a =>
      rw [Fits, Fits, Safe]
      constructor
      . intro h
        have clean (w : W) (hw : s w) : ok a w := by
          by_contra bad
          have cost := h.2 w hw
          simp only [billed, if_neg bad] at cost
          linarith [base a w]
        refine And.intro (And.intro h.1 ?_) clean
        intro w hw
        simpa only [billed, if_pos (clean w hw), add_zero] using h.2 w hw
      . intro h
        refine And.intro h.1.1 ?_
        intro w hw
        simpa only [billed, if_pos (h.2 w hw), add_zero] using h.1.2 w hw
  | succ n ih =>
    cases t with
    | stop a =>
      simpa only [Fits, Safe] using ih menu s (.stop a) b low
    | ask i k =>
      rw [Fits, Fits, Safe]
      have smaller : b - m.price i < p := lt_of_le_of_lt (sub_le_self b (m.paid i)) low
      constructor
      . intro h
        have pair (y : Real) (hy : Exists fun w => after s m.mu m.err i y w) :=
          (ih (fun j => menu j /\ Ne j i) (after s m.mu m.err i y) (k y) _ smaller).mp
            (h.2.2 y hy)
        exact And.intro (And.intro h.1 (And.intro h.2.1 (fun y hy => (pair y hy).1)))
          (And.intro h.1 (fun y hy => (pair y hy).2))
      . intro h
        refine And.intro h.1.1 (And.intro h.1.2.1 ?_)
        intro y hy
        exact (ih _ _ _ _ smaller).mpr (And.intro (h.1.2.2 y hy) (h.2.2 y hy))

variable [Fintype W] [Nonempty W] [Fintype A] [Nonempty A]
variable (n : Nat) (menu : List I) (s : W -> Prop)

/-- No safe policy is assumed to exist. -/
theorem threshold (B : Real) (gap : B < p)
    (bound : forall t, Safe m ok n (Membership.mem menu) s t ->
      Fits m n (Membership.mem menu) s B t) :
    plan (billed m ok p) n menu s < p <->
    Exists fun t => Safe m ok n (Membership.mem menu) s t := by
  have opt := optimal (billed m ok p) n menu s
  constructor
  . intro low
    cases opt.1; rename_i t ht
    exact Exists.intro t ((below m ok p base n _ s t _ low).mp ht).2
  . intro h
    cases h; rename_i t ht
    exact lt_of_le_of_lt (opt.2 (Exists.intro t
      ((below m ok p base n _ s t B gap).mpr (And.intro (bound t ht) ht)))) gap

/-- Every minimizer passes. Its base cost is minimal among safe trees. -/
theorem accepted (low : plan (billed m ok p) n menu s < p) (t : Tree I A)
    (attains : Fits (billed m ok p) n (Membership.mem menu) s
      (plan (billed m ok p) n menu s) t) :
    Safe m ok n (Membership.mem menu) s t /\
    IsLeast (setOf (fun b => Exists fun u => Fits m n (Membership.mem menu) s b u /\
      Safe m ok n (Membership.mem menu) s u)) (plan (billed m ok p) n menu s) := by
  have pair := (below m ok p base n _ s t _ low).mp attains
  refine And.intro pair.2 (And.intro (Exists.intro t pair) ?_)
  intro b hb
  by_cases h : b < p
  . cases hb; rename_i u hu
    exact (optimal (billed m ok p) n menu s).2
      (Exists.intro u ((below m ok p base n _ s u b h).mpr hu))
  exact le_trans low.le (le_of_not_gt h)

/-- Each member of a finite menu can itself be a complete policy.
Here W indexes all its possible scenarios and the loss is its whole path cost. -/
theorem finite_menu (B : Real) (nonneg : 0 <= B) (gap : B < p)
    (bound : forall a, (forall w, ok a w) -> forall w, m.loss a w <= B) :
    now (billed m ok p) (fun _ => True) < p <-> Exists fun a => forall w, ok a w := by
  have limit (t : Tree I A) (h : Safe m ok 0 (Membership.mem ([] : List I)) (fun _ => True) t) :
      Fits m 0 (Membership.mem ([] : List I)) (fun _ => True) B t := by
    cases t with
    | ask _ _ => simp [Safe] at h
    | stop a =>
      rw [Safe] at h
      rw [Fits]
      exact And.intro nonneg (fun w _ => bound a (fun v => h v trivial) w)
  apply (threshold m ok p base 0 [] (fun _ => True) B gap limit).trans
  constructor
  . intro h
    cases h; rename_i t ht
    cases t with
    | ask _ _ => simp [Safe] at ht
    | stop a => rw [Safe] at ht; exact Exists.intro a (fun w => ht w trivial)
  . intro h
    cases h; rename_i a ha
    exact Exists.intro (.stop a) (by rw [Safe]; exact fun w _ => ha w)

omit base
def reject : Model Unit Unit Unit :=
  finiteModel (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ _ => 0)

/-- The only action fails. Its zero base cost makes its billed optimum exactly 1. -/
theorem equality :
    plan (billed reject (fun _ _ => False) 1) 0 [] (fun _ => True) = 1 /\
    Not (Exists fun t => Safe reject (fun _ _ => False) 0
      (Membership.mem ([] : List Unit)) (fun _ => True) t) := by
  constructor
  . simp [plan, now, billed, reject, finiteModel]
  . intro h
    cases h; rename_i t ht
    cases t <;> simp [Safe] at ht

#print axioms SafetyThreshold.below
#print axioms SafetyThreshold.threshold
#print axioms SafetyThreshold.accepted
#print axioms SafetyThreshold.finite_menu
#print axioms SafetyThreshold.equality
end SafetyThreshold
