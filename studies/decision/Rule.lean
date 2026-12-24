import Decision
import Mathlib.Data.Finset.Lattice.Fold

set_option autoImplicit false
noncomputable section
open Observer.Decision
open scoped Classical

namespace PaidObservation
variable {W I A : Type}

/-- Only the enumeration of survivor sets is supplied. It carries no values. -/
structure Model (W I A : Type) where
  mu : I -> W -> Real
  err : I -> Real
  price : I -> Real
  paid : forall i, 0 <= price i
  loss : A -> W -> Real
  states : (W -> Prop) -> I -> List (W -> Prop)
  covers : forall s i u, Membership.mem (states s i) u <->
    Exists fun y => (Exists fun w => after s mu err i y w) /\ u = after s mu err i y

variable (m : Model W I A)

inductive Tree (I A : Type)
  | stop (a : A)
  | ask (i : I) (next : Real -> Tree I A)

/-- Legal paid policies can condition on the full reading, including its history. -/
def Fits : Nat -> (I -> Prop) -> (W -> Prop) -> Real -> Tree I A -> Prop
  | _, _, s, b, .stop a => 0 <= b /\ forall w, s w -> m.loss a w <= b
  | 0, _, _, _, .ask _ _ => False
  | n+1, menu, s, b, .ask i k => menu i /\ m.price i <= b /\
      forall y, (Exists fun w => after s m.mu m.err i y w) ->
        Fits n (fun j => menu j /\ Ne j i) (after s m.mu m.err i y) (b - m.price i) (k y)

abbrev feasible := search (act m.loss) m.mu m.err m.price

theorem legal_iff [Nonempty A] (n : Nat) (menu : I -> Prop) (s : W -> Prop) (b : Real) :
    feasible m n menu s b <-> Exists fun t => Fits m n menu s b t := by
  unfold feasible
  induction n generalizing menu s b with
  | zero =>
    rw [search]
    constructor
    . intro h; cases h; rename_i hb h; cases h; rename_i a ha
      exact Exists.intro (.stop a) (by rw [Fits]; exact And.intro hb ha)
    . intro h; cases h; rename_i t ht
      cases t with
      | stop a => rw [Fits] at ht; exact And.intro ht.1 (Exists.intro a ht.2)
      | ask i k => rw [Fits] at ht; contradiction
  | succ n ih =>
    rw [search]
    constructor
    . rintro (h | h)
      . cases h; rename_i hb h; cases h; rename_i a ha
        exact Exists.intro (.stop a) (by rw [Fits]; exact And.intro hb ha)
      . cases h; rename_i i h; cases h; rename_i hi h; cases h; rename_i hp hk
        have child (y : Real) : Exists fun t =>
            (Exists fun w => after s m.mu m.err i y w) ->
            Fits m n (fun j => menu j /\ Ne j i) (after s m.mu m.err i y) (b - m.price i) t := by
          by_cases hy : Exists fun w => after s m.mu m.err i y w
          . cases (ih _ _ _).mp (hk y hy); rename_i t ht
            exact Exists.intro t (fun _ => ht)
          . exact Exists.intro (.stop (Classical.arbitrary A)) (fun h => False.elim (hy h))
        refine Exists.intro (.ask i (fun y => Classical.choose (child y))) ?_
        rw [Fits]
        exact And.intro hi (And.intro hp (fun y => Classical.choose_spec (child y)))
    . intro h; cases h; rename_i t ht
      cases t with
      | stop a =>
        rw [Fits] at ht
        exact Or.inl (And.intro ht.1 (Exists.intro a ht.2))
      | ask i k =>
        rw [Fits] at ht
        exact Or.inr (Exists.intro i (And.intro ht.1 (And.intro ht.2.1
          (fun y hy => (ih _ _ _).mpr (Exists.intro (k y) (ht.2.2 y hy))))))


/-- The incumbent stays fixed while checking a single candidate.
The initial running maximum is its price. A tie retains the incumbent. -/
def cap (s : W -> Prop) (quote : (W -> Prop) -> Real) (best : Real) :
    Real -> List (W -> Prop) -> Real
  | worst, [] => min best worst
  | worst, u :: us =>
    if best <= worst then best
    else if u = s then best
    else cap s quote best (max worst (quote u)) us

theorem cap_iff (s : W -> Prop) (quote : (W -> Prop) -> Real) (best worst b : Real)
    (us : List (W -> Prop)) :
    cap s quote best worst us <= b <->
    best <= b \/ (worst <= b /\ forall u, Membership.mem us u -> Ne u s /\ quote u <= b) := by
  induction us generalizing worst with
  | nil => simp [cap]
  | cons u us ih =>
    rw [cap]
    by_cases h : best <= worst
    . rw [if_pos h]
      exact Iff.intro Or.inl (fun k => k.elim id (fun t => le_trans h t.1))
    rw [if_neg h]
    by_cases hs : u = s
    . rw [if_pos hs]
      exact Iff.intro Or.inl (fun k => k.elim id
        (fun bad => False.elim ((bad.2 u (.head _)).1 hs)))
    rw [if_neg hs, ih, max_le_iff]
    apply or_congr Iff.rfl
    constructor
    . intro k
      refine And.intro k.1.1 ?_
      intro v hv
      cases hv with
      | head => exact And.intro hs k.1.2
      | tail _ ht => exact k.2 v ht
    . intro k
      exact And.intro (And.intro k.1 (k.2 u (.head _)).2)
        (fun v hv => k.2 v (.tail _ hv))

variable [Fintype W] [Nonempty W] [Fintype A] [Nonempty A]

/-- The zero floor agrees with nonnegative loss on every nonempty state. -/
def now (s : W -> Prop) : Real :=
  Finset.univ.inf' Finset.univ_nonempty (fun a =>
    Finset.univ.sup' Finset.univ_nonempty (fun w =>
      max 0 (if s w then m.loss a w else 0)))

theorem now_iff (s : W -> Prop) (b : Real) :
    now m s <= b <-> act m.loss s b := by
  simp only [now, Finset.inf'_le_iff, Finset.sup'_le_iff, Finset.mem_univ,
    true_and, forall_const, max_le_iff]
  constructor
  . intro h
    cases h; rename_i a ha
    refine And.intro (ha (Classical.arbitrary W)).1 (Exists.intro a ?_)
    intro w hw
    simpa only [if_pos hw] using (ha w).2
  . intro h
    cases h.2; rename_i a ha
    refine Exists.intro a (fun w => And.intro h.1 ?_)
    split
    . exact ha w (by assumption)
    . exact h.1


def rest (menu : List I) (i : I) := menu.filter (fun j => decide (Ne j i))

theorem mem_rest (menu : List I) (i j : I) :
    Membership.mem (rest menu i) j <-> Membership.mem menu j /\ Ne j i := by
  simp [rest]

def plan : Nat -> List I -> (W -> Prop) -> Real
  | 0, _, s => now m s
  | n+1, menu, s =>
    menu.foldl (fun best i =>
      cap s (fun u => m.price i + plan n (rest menu i) u)
        best (m.price i) (m.states s i)) (now m s)

theorem scan (step : Real -> I -> Real) (b : Real) (ok : I -> Prop)
    (spec : forall x i, step x i <= b <-> x <= b \/ ok i) (xs : List I) (x : Real) :
    xs.foldl step x <= b <-> x <= b \/ Exists fun i => Membership.mem xs i /\ ok i := by
  induction xs generalizing x with
  | nil => simp
  | cons i xs ih =>
    rw [List.foldl_cons, ih, spec, or_assoc]
    apply or_congr Iff.rfl
    constructor
    . rintro (h | h)
      . exact Exists.intro i (And.intro (.head _) h)
      . cases h; rename_i j hj
        exact Exists.intro j (And.intro (.tail _ hj.1) hj.2)
    . intro h
      cases h; rename_i j hj
      cases List.mem_cons.mp hj.1 with
      | inl he => exact Or.inl (by rw [<- he]; exact hj.2)
      | inr ht => exact Or.inr (Exists.intro j (And.intro ht hj.2))

theorem step_iff (n : Nat) (menu : List I) (s : W -> Prop) (b : Real) :
    plan m (n+1) menu s <= b <->
    act m.loss s b \/ Exists fun i => Membership.mem menu i /\ m.price i <= b /\
      forall u, Membership.mem (m.states s i) u ->
        Ne u s /\ plan m n (rest menu i) u <= b - m.price i := by
  rw [plan, <- now_iff]
  apply scan
  intro x i
  rw [cap_iff]
  simp only [le_sub_iff_add_le, add_comm (m.price i)]

theorem sound (n : Nat) (menu : List I) (s : W -> Prop) (b : Real)
    (h : plan m n menu s <= b) :
    feasible m n (Membership.mem menu) s b := by
  unfold feasible
  induction n generalizing menu s b with
  | zero =>
    rw [search]
    exact (now_iff m s b).mp h
  | succ n ih =>
    rw [search]
    cases (step_iff m n menu s b).mp h with
    | inl ha => exact Or.inl ha
    | inr ht =>
      cases ht; rename_i i hi
      refine Or.inr (Exists.intro i (And.intro hi.1 (And.intro hi.2.1 ?_)))
      intro y hy
      have hu := (m.covers s i _).mpr (Exists.intro y (And.intro hy rfl))
      have good := ih _ _ _ (hi.2.2 _ hu).2
      have menuEq : Membership.mem (rest menu i) =
          (fun j => Membership.mem menu j /\ Ne j i) :=
        funext (fun j => propext (mem_rest menu i j))
      rw [menuEq] at good
      exact good

theorem can_stop (n : Nat) (menu : List I) (s : W -> Prop) (b : Real)
    (ha : act m.loss s b) : plan m n menu s <= b := by
  cases n with
  | zero => exact (now_iff m s b).mpr ha
  | succ n => exact (step_iff m n menu s b).mpr (Or.inl ha)

/-- Compare a policy with the full search. The policy may have fewer tests
or fewer steps. This permits dropping a root that can leave s unchanged. -/
theorem complete (d n : Nat) (allowed : I -> Prop) (menu : List I)
    (s : W -> Prop) (b : Real) (depth : d <= n)
    (sub : forall i, allowed i -> Membership.mem menu i)
    (h : feasible m d allowed s b) : plan m n menu s <= b := by
  unfold feasible at h
  induction d generalizing n allowed menu s b with
  | zero =>
    rw [search] at h
    exact can_stop m n menu s b h
  | succ d ih =>
    rw [search] at h
    cases h with
    | inl ha => exact can_stop m n menu s b ha
    | inr ht =>
      cases ht; rename_i i hi
      by_cases same : Membership.mem (m.states s i) s
      . cases (m.covers s i s).mp same; rename_i y hy
        have cont := hi.2.2 y hy.1
        rw [<- hy.2] at cont
        exact le_trans (ih n _ menu s _ (Nat.le_of_succ_le depth)
          (fun j hj => sub j hj.1) cont) (sub_le_self b (m.paid i))
      cases n with
      | zero => exact False.elim (Nat.not_succ_le_zero _ depth)
      | succ n =>
        refine (step_iff m n menu s b).mpr (Or.inr
          (Exists.intro i (And.intro (sub i hi.1) (And.intro hi.2.1 ?_))))
        intro u hu
        refine And.intro (fun he => same (by rw [he] at hu; exact hu)) ?_
        cases (m.covers s i u).mp hu; rename_i y hy
        rw [hy.2]
        exact ih n _ _ _ _ (Nat.le_of_succ_le_succ depth)
          (fun j hj => (mem_rest menu i j).mpr (And.intro (sub j hj.1) hj.2)) (hi.2.2 y hy.1)

theorem sharp (n : Nat) (menu : List I) (s : W -> Prop) (b : Real) :
    plan m n menu s <= b <-> feasible m n (Membership.mem menu) s b :=
  Iff.intro (sound m n menu s b) (complete m n n _ menu s b le_rfl (fun _ h => h))

theorem optimal (n : Nat) (menu : List I) (s : W -> Prop) :
    IsLeast (setOf (fun b => Exists fun t => Fits m n (Membership.mem menu) s b t))
      (plan m n menu s) := by
  have iffB (b : Real) := (sharp m n menu s b).trans (legal_iff m n _ s b)
  exact And.intro ((iffB _).mp le_rfl) (fun b hb => (iffB b).mpr hb)

theorem stop_iff_tie (n : Nat) (menu : List I) (s : W -> Prop) :
    now m s = plan m n menu s <->
    forall b, b < now m s -> Not (Exists fun t => Fits m n (Membership.mem menu) s b t) := by
  have opt := optimal m n menu s
  constructor
  . intro eq b hb t
    rw [eq] at hb
    exact (not_le_of_gt hb) (opt.2 t)
  . intro h
    exact le_antisymm (le_of_not_gt (fun bad => h _ bad opt.1))
      (can_stop m n menu s _ ((now_iff m s _).mp le_rfl))

#print axioms PaidObservation.sharp
#print axioms PaidObservation.optimal
#print axioms PaidObservation.stop_iff_tie
end PaidObservation
