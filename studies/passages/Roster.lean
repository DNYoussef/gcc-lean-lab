import Carse.Reading

/- Carse, sections on agreement and audience. Use the existing Verdict and
   Standing exactly. An admissible roster is a set of eligible voters.
   The language of certificates below concerns consistency, not legitimacy. -/
set_option autoImplicit false
namespace Carse.Notes
variable {P A : Type}

-- With unrestricted control of the roster, one supporter suffices.
theorem selectable (b : P -> Option A) (a : A) :
    (exists e, Verdict e b a) <-> exists p, b p = some a := by
  constructor
  . intro select
    apply Exists.elim select
    intro e v
    exact Exists.elim v.1 (fun p hp => Exists.intro p (v.2 p hp))
  . intro supporter
    apply Exists.elim supporter
    intro p hp
    exact Exists.intro (fun q => q = p)
      (And.intro (Exists.intro p rfl) (fun q h => Eq.trans (congrArg b h) hp))

-- Narrowing the electorate can preserve a unanimous result. Recognition
-- of an earned title instead survives enlargement of its audience.
theorem restrictVote {e f : P -> Prop} {b : P -> Option A} {a : A}
    (nonempty : exists p, e p) (sub : forall p, e p -> f p)
    (v : Verdict f b a) : Verdict e b a :=
  And.intro nonempty (fun p h => v.2 p (sub p h))

theorem extendAudience {r s : P -> Prop} {earned : Prop}
    (sub : forall p, r p -> s p) (h : Standing earned r) : Standing earned s :=
  And.intro h.1 (Exists.elim h.2 (fun p hp => Exists.intro p (sub p hp)))

-- Two observers can receive different reports. Members of reliable may
-- abstain, but cannot appear to endorse contradictory options in the
-- two reports. This says nothing about whether their choices are free.
def Compatible (reliable : P -> Prop) (b c : P -> Option Bool) :=
  forall p, reliable p -> forall x y, b p = some x -> c p = some y -> x = y

def CrossConsistent (first second : (P -> Prop) -> Prop) (reliable : P -> Prop) :=
  forall e f, first e -> second f -> forall b c, Compatible reliable b c ->
    forall x y, Verdict e b x -> Verdict f c y -> x = y

def CrossIntersect (first second : (P -> Prop) -> Prop) (reliable : P -> Prop) :=
  forall e f, first e -> second f -> (exists p, e p) -> (exists p, f p) ->
    exists p, e p /\ f p /\ reliable p

theorem crossIff (first second : (P -> Prop) -> Prop) (reliable : P -> Prop) :
    CrossConsistent first second reliable <-> CrossIntersect first second reliable := by
  classical
  constructor
  . intro stable e f ae af ne nf
    apply Classical.byContradiction
    intro disjoint
    let b : P -> Option Bool := fun p => if e p then some false else none
    let c : P -> Option Bool := fun p => if f p then some true else none
    have matchReports : Compatible reliable b c := by
      intro p rp x y xb yc
      by_cases ep : e p
      . by_cases fp : f p
        . exact False.elim (disjoint (Exists.intro p (And.intro ep (And.intro fp rp))))
        . simp [c, fp] at yc
      . simp [b, ep] at xb
    have vb : Verdict e b false := And.intro ne (fun p ep => if_pos ep)
    have vc : Verdict f c true := And.intro nf (fun p fp => if_pos fp)
    exact Bool.false_ne_true (stable e f ae af b c matchReports false true vb vc)
  . intro meet e f ae af b c compat x y vx vy
    apply Exists.elim (meet e f ae af vx.1 vy.1)
    intro p hp
    exact compat p hp.2.2 x y (vx.2 p hp.1) (vy.2 p hp.2.1)

abbrev Consistent (allow : (P -> Prop) -> Prop) := CrossConsistent allow allow

theorem consistencyIff (allow : (P -> Prop) -> Prop) (reliable : P -> Prop) :
    Consistent allow reliable <-> CrossIntersect allow allow reliable :=
  crossIff allow allow reliable

-- A common veto holder is unnecessary. Any two of three people suffice.
def twoOfThree (e : Fin 3 -> Prop) := exists i, forall j, e j <-> Ne j i

theorem rotating :
    Consistent twoOfThree (fun _ => True) /\
    Not (exists p, forall e, twoOfThree e -> e p) := by
  constructor
  . apply (consistencyIff _ _).2
    intro e f ae af _ _
    apply Exists.elim ae
    intro i hi
    apply Exists.elim af
    intro j hj
    have spare : forall a b : Fin 3, exists c : Fin 3, Ne c a /\ Ne c b := by decide
    apply Exists.elim (spare i j)
    intro k hk
    exact Exists.intro k (And.intro ((hi k).2 hk.1) (And.intro ((hj k).2 hk.2) trivial))
  . intro voter
    apply Exists.elim voter
    intro p hp
    exact hp (fun q => Ne q p) (Exists.intro p (fun _ => Iff.rfl)) rfl

-- Only the shared member would need to equivocate in this example.
theorem oneEquivocator :
    Not (Consistent twoOfThree (fun p => Ne p 0)) := by
  intro stable
  have h := (consistencyIff _ _).1 stable
  apply Exists.elim (h (fun i => Ne i 1) (fun i => Ne i 2)
    (Exists.intro 1 (fun _ => Iff.rfl)) (Exists.intro 2 (fun _ => Iff.rfl))
    (Exists.intro 0 (by decide)) (Exists.intro 0 (by decide)))
  intro p hp
  exact (show forall i : Fin 3, Ne i 1 -> Ne i 2 -> Ne i 0 -> False by decide)
    p hp.1 hp.2.1 hp.2.2

-- Two changing electorates. Number common members last in the first roll
-- and first in the second. The rolls are [0,m) and [m-i,m+n-i).
-- A roster is a subset that actually signs. Missing participants are
-- allowed. Cross-roll consistency compares one certificate from each
-- roll on the same issue. It does not compare two on a single roll.
open scoped Classical
noncomputable def votes (e : Nat -> Prop) : Nat -> Nat
  | 0 => 0
  | k+1 => votes e k + if e k then 1 else 0

def interval (l h : Nat) (p : Nat) := l <= p /\ p < h

theorem rangeCount (l h k : Nat) : votes (interval l h) k = min k h - l := by
  induction k with
  | zero => rw [votes]; omega
  | succ k ih =>
    rw [votes, ih]
    unfold interval
    split <;> omega

theorem totalLimit (e f reliable : Nat -> Prop)
    (none : Not (exists p, e p /\ f p /\ reliable p)) (k : Nat) :
    votes e k + votes f k <= k + votes (fun p => Not (reliable p)) k := by
  induction k with
  | zero => simp [votes]
  | succ k ih =>
    have one : Not (e k /\ f k /\ reliable k) := fun h => none (Exists.intro k h)
    simp only [votes]
    by_cases a : e k <;> by_cases b : f k <;> by_cases r : reliable k <;>
      simp [a, b, r] at one <;> simp [a, b, r] <;> omega

def Signed (total lo hi q : Nat) (e : Nat -> Prop) :=
  (forall p, e p -> interval lo hi p) /\ q <= votes e total

def CrossSafe (m n i q r b : Nat) :=
  let u := m + n - i
  forall reliable, votes (fun p => Not (reliable p)) u <= b ->
    CrossConsistent (Signed u 0 m q) (Signed u (m-i) u r) reliable

-- This is a worst-case threshold. A smaller overlap might happen to
-- work on a particular pair of reports. The converse constructs counter-
-- reports at or below the threshold with just the shared signers at risk.
theorem threshold {m n i q r b : Nat} (im : i <= m) (inext : i <= n)
    (qa : 0 < q) (qb : q <= m) (ra : 0 < r) (rb : r <= n) :
    CrossSafe m n i q r b <-> m + n - i + b < q + r := by
  let u := m + n - i
  have whole : u = m + n - i := rfl
  constructor
  . intro safe
    apply Classical.byContradiction
    intro low
    let bad := interval (u-r) q
    have budget : votes (fun p => Not (Not (bad p))) u <= b := by
      have same : (fun p => Not (Not (bad p))) = bad := by
        funext p
        exact propext (Iff.intro Classical.byContradiction (fun h neg => neg h))
      rw [same]
      unfold bad
      rw [rangeCount]
      omega
    have left : Signed u 0 m q (interval 0 q) := by
      constructor
      . intro p h
        exact And.intro h.1 (Nat.lt_of_lt_of_le h.2 qb)
      . rw [rangeCount]; omega
    have right : Signed u (m-i) u r (interval (u-r) u) := by
      constructor
      . intro p h
        unfold interval at h
        unfold interval
        omega
      . rw [rangeCount]; omega
    have le : exists p, interval 0 q p := Exists.intro 0 (And.intro (Nat.le_refl _) qa)
    have re : exists p, interval (u-r) u p :=
      Exists.intro (u-r) (And.intro (Nat.le_refl _) (by omega))
    have meet := (crossIff _ _ _).1 (safe (fun p => Not (bad p)) budget)
    exact Exists.elim (meet _ _ left right le re)
      (fun _ h => h.2.2 (And.intro h.2.1.1 h.1.2))
  . intro good reliable bound
    apply (crossIff _ _ _).2
    intro e f he hf _ _
    apply Classical.byContradiction
    intro disjoint
    have t := totalLimit e f reliable disjoint u
    have a : q <= votes e u := he.2
    have z : r <= votes f u := hf.2
    have cap : votes (fun p => Not (reliable p)) u <= b := bound
    omega

-- A roll of size m with a unavailable can supply at most m-a signatures.
-- This numerical constraint alone promises neither turnout nor agreement.
theorem feasible {m n i b a d : Nat} (im : i <= m) (inext : i <= n) :
    (exists q r, 0 < q /\ 0 < r /\ q + a <= m /\ r + d <= n /\
      CrossSafe m n i q r b) <-> b + a + d < i := by
  constructor
  . intro witnesses
    apply Exists.elim witnesses
    intro q qr
    apply Exists.elim qr
    intro r h
    have hq := h.2.2.1
    have hr := h.2.2.2.1
    have t := (threshold im inext h.1 (by omega) h.2.1 (by omega)).1 h.2.2.2.2
    omega
  . intro h
    refine Exists.intro (m-a) (Exists.intro (n-d) ?_)
    refine And.intro (by omega) (And.intro (by omega) ?_)
    refine And.intro (by omega) (And.intro (by omega) ?_)
    apply (threshold im inext (by omega) (by omega) (by omega) (by omega)).2
    omega

end Carse.Notes
