import Carse.Communication

/- Binary conventions. An edge reports whether its endpoints disagree.
   An anchor gives an absolute reading. Conventions are unrestricted and
   the endpoints and meanings of the tests are known to the observer. -/
set_option autoImplicit false
namespace Carse.SharedMeaning

variable {V A : Type} (link : V -> V -> Prop) (anchor : V -> Prop)

def absolute (x : V -> Bool) := fun i (_ : anchor i) => x i
def relative (x : V -> Bool) := fun i j (_ : link i j) => xor (x i) (x j)
abbrev PanelData := Prod (forall i, anchor i -> Bool) (forall i j, link i j -> Bool)
def panel (x : V -> Bool) := (absolute anchor x, relative link x)

def calibrated (v : V) := exists a, anchor a /\ Chain link a v

-- A disagreement between two explanations cannot change along an edge.
theorem agreementAlong {x y : V -> Bool} (same : relative link x = relative link y)
    {i j : V} (path : Chain link i j) : x i = y i <-> x j = y j := by
  have parity (a b c d : Bool) : xor a b = xor c d -> (a = c <-> b = d) := by
    decide +revert
  apply Iff.of_eq
  apply constantAlong (label := fun k => x k = y k) _ path
  intro a b e
  exact propext (parity _ _ _ _ (congrFun (congrFun (congrFun same a) b) e))

-- No finiteness, connectedness or preferred root is assumed.
theorem site_iff (v : V) :
    Determines (panel link anchor) (fun x => x v) <-> calibrated link anchor v := by
  constructor
  . intro recover
    classical
    by_contra missing
    let flip := fun i => if calibrated link anchor i then false else true
    have stable (i j : V) (e : link i j) : flip i = flip j := by
      have eq : calibrated link anchor i <-> calibrated link anchor j := by
        constructor
        . intro h
          cases h with
          | intro a ha => exact Exists.intro a (And.intro ha.1 (Chain.add ha.2 (Or.inl e)))
        . intro h
          cases h with
          | intro a ha => exact Exists.intro a (And.intro ha.1 (Chain.add ha.2 (Or.inr e)))
      simp only [flip, eq]
    have same : panel link anchor flip = panel link anchor (fun _ => false) := by
      apply Prod.ext
      . funext i ha
        have ready : calibrated link anchor i := Exists.intro i (And.intro ha (Chain.same i))
        simp [panel, absolute, flip, ready]
      . funext i j e
        simp [panel, relative, stable i j e]
    have h : flip v = false := recover _ _ same
    simp [flip, missing] at h
  intro ok x y same
  cases ok with
  | intro a ha =>
    have h : absolute anchor x = absolute anchor y := congrArg Prod.fst same
    exact (agreementAlong link (x := x) (y := y) (congrArg Prod.snd same) ha.2).mp
      (congrFun (congrFun h a) ha.1)

theorem oneAnchorPerComponent :
    Function.Injective (panel link anchor) <-> forall v, calibrated link anchor v := by
  constructor
  . intro inj v
    exact (site_iff link anchor v).mp (fun x y h => congrFun (inj h) v)
  . intro all x y same
    exact funext (fun v => (site_iff link anchor v).mpr (all v) x y same)

-- Neither data source answers the question alone at an unanchored site.
theorem pooledOnly (v : V) (missing : Not (anchor v)) (path : calibrated link anchor v) :
    Not (Determines (absolute anchor) (fun x => x v)) /\
    Not (Determines (relative link) (fun x => x v)) /\
    Determines (panel link anchor) (fun x => x v) := by
  classical
  refine And.intro ?_ (And.intro ?_ ((site_iff link anchor v).mpr path))
  . apply lostDistinction (x := fun _ => false) (y := fun i => decide (i = v))
    . funext i hi
      have h : Ne i v := fun eq => missing (eq.subst hi)
      simp [absolute, h]
    . simp
  . apply lostDistinction (x := fun _ => false) (y := fun _ => true)
    . rfl
    . exact Bool.false_ne_true

open Channel

-- For any observation relation, when only one bit affects acceptability,
-- every ambiguous report needs an action acceptable for both answers.
theorem binaryAction {W R : Type} (can : W -> R -> Prop) (bit : W -> Bool)
    (allowed : Bool -> A -> Prop) (possible : forall b, exists a, allowed b a) :
    (exists act : R -> A, forall w r, can w r -> allowed (bit w) (act r)) <->
      Recovers can bit \/ (exists a, allowed false a /\ allowed true a) := by
  rw [Communication.commonAction can (fun w => allowed (bit w))]
  constructor
  . intro h
    by_cases ok : Recovers can bit
    . exact Or.inl ok
    right
    by_contra none
    apply ok
    apply (unique_iff can bit).mpr
    intro r x y hx hy
    cases h r; rename_i a good
    have ax := good x hx
    have ay := good y hy
    cases ex : bit x <;> cases ey : bit y
    . rfl
    . rw [ex] at ax
      rw [ey] at ay
      exact False.elim (none (Exists.intro a (And.intro ax ay)))
    . rw [ex] at ax
      rw [ey] at ay
      exact False.elim (none (Exists.intro a (And.intro ay ax)))
    . rfl
  intro h r
  cases h with
  | inr ok =>
    cases ok with
    | intro a both =>
      refine Exists.intro a ?_
      intro x _
      cases bit x
      . exact both.1
      . exact both.2
  | inl ok =>
    cases ok with
    | intro read correct =>
      cases possible (read r) with
      | intro a good =>
        refine Exists.intro a ?_
        intro w hw
        rw [(correct w r hw).symm]
        exact good

theorem action_iff (v : V) (allowed : Bool -> A -> Prop)
    (possible : forall b, exists a, allowed b a) :
    (exists act : PanelData link anchor -> A,
      forall x : V -> Bool, allowed (x v) (act (panel link anchor x))) <->
      calibrated link anchor v \/ (exists a, allowed false a /\ allowed true a) := by
  have h := binaryAction (fun x r => panel link anchor x = r) (fun x => x v) allowed possible
  rw [unique_iff] at h
  have eq : (forall r x y, panel link anchor x = r -> panel link anchor y = r -> x v = y v)
      <-> calibrated link anchor v := by
    rw [show calibrated link anchor v = Determines (panel link anchor) (fun x => x v)
      from propext (site_iff link anchor v).symm]
    exact Iff.intro (fun H x y same => H _ x y same rfl)
      (fun H _ x y a b => H x y (a.trans b.symm))
  rw [eq] at h
  simpa only [forall_eq'] using h


-- A slot compares two sites, or a site and the trusted reference (none).
-- Repeated slots may compare the same pair. Erasures and bad slots are
-- counted per report, with no independence assumption.
noncomputable section
variable {I : Type} [DecidableEq I] (slots : Finset I)
    (left right : I -> Option V) (err : I -> Real)

def side (x : V -> Bool) : Option V -> Bool
  | none => false
  | some v => x v

def wire (x : V -> Bool) (i : I) : Real :=
  if side x (left i) = side x (right i) then 0 else 1

def crossing (x : V -> Bool) :=
  slots.filter (fun i => Ne (side x (left i)) (side x (right i)) /\ 2*err i < 1)

omit [DecidableEq I] in
theorem margin_cut (x y : V -> Bool) (positive : forall i, 0 <= err i) :
    separated slots (wire left right x) (wire left right y) err =
      crossing slots left right err (fun v => xor (x v) (y v)) := by
  have side_eq (u : Option V) :
      side (fun v => xor (x v) (y v)) u = xor (side x u) (side y u) := by
    cases u <;> rfl
  ext i
  have zero : Not (2*err i < 0) := by linarith [positive i]
  simp only [separated, crossing, Finset.mem_filter, wire, side_eq]
  cases side x (left i) <;> cases side y (left i) <;>
    cases side x (right i) <;> cases side y (right i) <;> norm_num [zero]

-- Recover just one answer. Only cuts separating it from the reference
-- matter, including those induced by flipping a whole group at once.
theorem robustSite (v : V) (e t : Nat) (positive : forall i, 0 <= err i) :
    Recovers (report slots (wire left right) err e t) (fun x => x v) <->
      forall x : V -> Bool, x v = true ->
        e + 2*t < (crossing slots left right err x).card := by
  rw [robust_iff slots (wire left right) err e t _ positive]
  constructor
  . intro h x hv
    have ne : Ne (x v) false := by simp [hv]
    have bound := h x (fun _ => false) ne
    rw [margin_cut slots left right err _ _ positive] at bound
    simpa using bound
  intro h x y diff
  rw [margin_cut slots left right err _ _ positive]
  apply h
  change Ne (x v) (y v) at diff
  cases hx : x v <;> cases hy : y v <;> simp_all

theorem robustAction (v : V) (e t : Nat) (positive : forall i, 0 <= err i)
    (allowed : Bool -> A -> Prop) (possible : forall b, exists a, allowed b a) :
    (exists act : Prod (Finset I) (I -> Real) -> A,
      forall x r, report slots (wire left right) err e t x r -> allowed (x v) (act r)) <->
      (forall x : V -> Bool, x v = true ->
        e + 2*t < (crossing slots left right err x).card) \/
      (exists a, allowed false a /\ allowed true a) := by
  rw [binaryAction (report slots (wire left right) err e t) (fun x => x v) allowed possible,
      robustSite slots left right err v e t positive]

end


-- The entire sequence of changes through n cannot compensate for
-- forgetting which convention was in force at time zero.
theorem history_iff (n : Nat) (remember : Bool -> A) :
    Determines (fun x : Nat -> Bool =>
      (remember (x 0), fun i : Fin n => xor (x i.val) (x (i.val + 1))))
      (fun x => x n) <-> Function.Injective remember := by
  constructor
  . intro recover a b hab
    apply recover (fun _ => a) (fun _ => b)
    exact Prod.ext hab (by funext i; simp)
  intro inj x y same
  have agree (k : Nat) (hk : k <= n) : x k = y k := by
    induction k with
    | zero => exact inj (congrArg Prod.fst same)
    | succ k ih =>
      have a := congrFun (congrArg Prod.snd same) (Fin.mk k hk)
      change xor (x k) (x (k+1)) = xor (y k) (y (k+1)) at a
      rw [ih (by omega)] at a
      have cancel : forall u b c : Bool, xor u b = xor u c -> b = c := by decide
      exact cancel _ _ _ a
  exact agree n le_rfl

end Carse.SharedMeaning