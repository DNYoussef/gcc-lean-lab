import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/-! Binary reliability tests, shared dependencies and a last untested import. -/
namespace Connections.Departure
variable {R W : Type}

/-- Stop with the latest probe result, commit without a test, or branch on a test. -/
inductive Plan (R : Type) where
  | stop
  | commit (route : R)
  | test (route : R) (pass fail : Plan R)

open Plan
open scoped Classical

/-- Import slots and probes, both charged on every branch of the plan. -/
def Fits : Plan R -> Nat -> Nat -> Prop
  | stop, _, _ => True
  | commit _, n, _ => 0 < n
  | test _ a b, n, p => 0 < n /\ 0 < p /\ Fits a (n-1) (p-1) /\ Fits b (n-1) (p-1)

/-- Start with no prior success. A failed test gives no diagnostic beyond failure. -/
def Wins (ok : R -> Prop) : Plan R -> Prop -> Prop
  | stop, last => last
  | commit r, _ => ok r
  | test r a b, _ => if ok r then Wins ok a True else Wins ok b False

def path : Plan R -> List R
  | stop => []
  | commit r => [r]
  | test r _ b => r :: path b

def Hits (ok : R -> Prop) (xs : List R) :=
  exists r, Membership.mem xs r /\ ok r

theorem necessary (ok : R -> Prop) (q : Plan R) :
    Wins ok q False -> Hits ok (path q) := by
  induction q with
  | stop => simp [Wins]
  | commit r => simp [Wins, Hits, path]
  | test r a b _ ih =>
    by_cases h : ok r
    . exact fun _ => Exists.intro r (And.intro (by simp [path]) h)
    . intro win
      simp only [Wins, if_neg h] at win
      apply Exists.elim (ih win)
      intro x hx
      exact Exists.intro x (And.intro (List.mem_cons_of_mem r hx.1) hx.2)

theorem budget (q : Plan R) (n p : Nat) (h : Fits q n p) :
    (path q).length <= n /\ (path q).length <= p+1 := by
  induction q generalizing n p with
  | stop => simp [path]
  | commit r => simp [Fits] at h; simp [path]; omega
  | test r a b _ ih =>
    simp only [Fits] at h
    have bound := ih (n-1) (p-1) h.2.2.2
    simp only [path, List.length_cons]
    omega

/-- Probe until the first success. Commit to the last route without a probe. -/
def retry : List R -> Plan R
  | [] => stop
  | [r] => commit r
  | r :: s :: tail => test r stop (retry (s :: tail))

theorem retryFits (xs : List R) (n p : Nat) (hn : xs.length <= n)
    (hp : xs.length <= p+1) : Fits (retry xs) n p := by
  induction xs generalizing n p with
  | nil => trivial
  | cons r tail ih =>
    cases tail with
    | nil => simpa [retry,Fits] using hn
    | cons s tail =>
      simp only [List.length_cons] at hn hp
      simp only [retry, Fits, true_and]
      exact And.intro (by omega) (And.intro (by omega)
        (ih (n-1) (p-1) (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega)))

theorem retryWins (ok : R -> Prop) (xs : List R) :
    Wins ok (retry xs) False <-> Hits ok xs := by
  induction xs with
  | nil => simp [Wins,retry,Hits]
  | cons r tail ih =>
    cases tail with
    | nil => simp [Wins,retry,Hits]
    | cons s tail =>
      change Wins ok (test r stop (retry (s :: tail))) False <-> _
      by_cases h : ok r
      . simp [Wins,h,Hits]
      . rw [Wins, if_neg h, ih]
        simp [Hits,h,or_and_right,exists_or]

/-- A world fixes every route's usability, including any shared dependencies. -/
theorem reduction (ok : W -> R -> Prop) (n p : Nat) :
    (exists q, Fits q n p /\ forall w, Wins (ok w) q False) <->
    (exists xs : List R, xs.length <= n /\ xs.length <= p+1 /\
      forall w, Hits (ok w) xs) := by
  constructor
  . intro h
    apply Exists.elim h
    intro q hq
    have b := budget q n p hq.1
    exact Exists.intro (path q) (And.intro b.1 (And.intro b.2
      (fun w => necessary _ _ (hq.2 w))))
  . intro h
    apply Exists.elim h
    intro xs hx
    exact Exists.intro (retry xs) (And.intro (retryFits xs n p hx.1 hx.2.1)
      (fun w => (retryWins _ _).mpr (hx.2.2 w)))

variable {P : Type} [DecidableEq P]

/-- One required provider per route. Different names may still use the same provider. -/
theorem distinct (provider : R -> P) (xs : List R) (k : Nat) :
    (forall down : Finset P, down.card <= k ->
      Wins (fun r => Not (Membership.mem down (provider r))) (retry xs) False) <->
    k < (xs.map provider).toFinset.card := by
  constructor
  . intro h
    apply lt_of_not_ge
    intro small
    apply Exists.elim ((retryWins _ _).mp (h _ small))
    intro r hr
    exact hr.2 (List.mem_toFinset.mpr (List.mem_map.mpr (Exists.intro r (And.intro hr.1 rfl))))
  . intro h down small
    rw [retryWins]
    by_contra miss
    have sub : forall x, Membership.mem (xs.map provider).toFinset x -> Membership.mem down x := by
      intro x hx
      apply Exists.elim (List.mem_map.mp (List.mem_toFinset.mp hx))
      intro y hy
      rw [<- hy.2]
      by_contra out
      exact miss (Exists.intro y (And.intro hy.1 out))
    exact (not_le_of_gt h) ((Finset.card_le_card (fun {x} => sub x)).trans small)

/-- Two independent providers suffice for one fixed outage and one probe. -/
theorem two :
    Fits (retry [false,true]) 2 1 /\
    forall down : Finset Bool, down.card <= 1 ->
      Wins (fun r => Not (Membership.mem down r)) (retry [false,true]) False := by
  refine And.intro (retryFits _ _ _ (by decide) (by decide)) ?_
  exact (distinct id [false,true] 1).mpr (by decide)

/-- No strategy works when every board needs the same vulnerable provider. -/
theorem aliases :
    Not (exists q : Plan Bool, forall down : Finset Bool, down.card <= 1 ->
      Wins (fun _ => Not (Membership.mem down false)) q False) := by
  intro h
  apply Exists.elim h
  intro q win
  have hit := necessary _ _ (win {false} (by simp))
  simp [Hits] at hit

/-- In this order only, each route label also names its unique attempt time. -/
theorem moving :
    exists down : Bool -> Finset Bool, (forall tick, (down tick).card = 1) /\
      Not (Wins (fun r => Not (Membership.mem (down r) r)) (retry [false,true]) False) := by
  exact Exists.intro (fun tick => {tick}) (by simp [retry, Wins])

/-- Every plan covering all fixed outages of at most k providers needs
at least k probes and at least k+1 import slots. -/
theorem minimum (provider : R -> P) (q : Plan R) (k n p : Nat) (fits : Fits q n p)
    (win : forall down : Finset P, down.card <= k ->
      Wins (fun r => Not (Membership.mem down (provider r))) q False) :
    k <= p /\ k+1 <= n := by
  have count := (distinct provider (path q) k).mp
    (fun down h => (retryWins _ _).mpr (necessary _ q (win down h)))
  have len := count.trans_le (List.toFinset_card_le _)
  rw [List.length_map] at len
  have b := budget q n p fits
  omega

end Connections.Departure
