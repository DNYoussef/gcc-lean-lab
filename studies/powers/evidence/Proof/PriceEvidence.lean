import Std

/-! Determining all cheapest passing settings from paired pass bits.
Only the prices and the bits of queried settings are known.
A setting can be a chart together with any positive integer step count. -/

namespace NecessaryChecks
variable {X I : Type}

def Winner (c : X -> Nat) (ok : X -> Prop) (x : X) :=
  ok x /\ forall y, ok y -> c x <= c y

def Agrees (seen ok alt : X -> Prop) :=
  forall x, seen x -> (ok x <-> alt x)

def Knows (price : I -> X -> Nat) (ok seen : X -> Prop) :=
  forall alt, Agrees seen ok alt -> forall i x,
    (Winner (price i) ok x <-> Winner (price i) alt x)

-- Failures tied at the best price count too.
def Needed (price : I -> X -> Nat) (ok : X -> Prop) (x : X) :=
  exists i, forall y, ok y -> price i x <= price i y

theorem bestBelow (c : X -> Nat) (ok : X -> Prop) (x : X) (hx : ok x) :
    exists y, Winner c ok y /\ c y <= c x := by
  classical
  by_cases better : exists y, ok y /\ c y < c x
  case neg =>
    exact Exists.intro x (And.intro (And.intro hx (fun y hy =>
      Nat.le_of_not_lt (fun lt => better (Exists.intro y (And.intro hy lt))))) (Nat.le_refl _))
  case pos =>
    cases better with
    | intro y hy =>
      cases bestBelow c ok y hy.1 with
      | intro z hz =>
        exact Exists.intro z (And.intro hz.1 (Nat.le_trans hz.2 (Nat.le_of_lt hy.2)))
termination_by c x
decreasing_by exact hy.2

variable (price : I -> X -> Nat) (ok seen : X -> Prop)

-- Two completions agree on every other key, yet disagree on this one.
theorem necessary (h : Knows price ok seen) (x : X) (hx : Needed price ok x) :
    seen x := by
  classical
  let i := Classical.choose hx
  have bound := Classical.choose_spec hx
  apply Classical.byContradiction
  intro missed
  have diff : forall y, seen y -> Not (y = x) := by
    intro y sy eq
    rw [eq] at sy
    exact missed sy
  let withX := fun y => ok y \/ y = x
  let withoutX := fun y => ok y /\ Not (y = x)
  have a : Agrees seen ok withX := by
    intro y sy
    exact Iff.intro Or.inl (fun hy => hy.elim id (fun eq => False.elim (diff y sy eq)))
  have b : Agrees seen ok withoutX := by
    intro y sy
    exact Iff.intro (fun hy => And.intro hy (diff y sy)) And.left
  have win : Winner (price i) withX x := by
    constructor
    . exact Or.inr rfl
    . intro y hy
      cases hy with
      | inl hy => exact bound y hy
      | inr eq =>
        rw [eq]
        exact Nat.le_refl _
  have bad := ((h withoutX b i x).mp ((h withX a i x).mpr win)).1
  exact bad.2 rfl

theorem enough (h : forall x, Needed price ok x -> seen x) :
    Knows price ok seen := by
  intro alt agree i x
  constructor
  . intro w
    constructor
    . exact (agree x (h x (Exists.intro i w.2))).mp w.1
    . intro y hy
      apply Nat.le_of_not_lt
      intro lt
      have sy := h y (Exists.intro i (fun z hz =>
        Nat.le_trans (Nat.le_of_lt lt) (w.2 z hz)))
      exact Nat.not_le_of_gt lt (w.2 y ((agree y sy).mpr hy))
  . intro w
    have least : forall y, ok y -> price i x <= price i y := by
      intro y hy
      cases bestBelow (price i) ok y hy with
      | intro z hz =>
        have sz := h z (Exists.intro i hz.1.2)
        exact Nat.le_trans (w.2 z ((agree z sz).mp hz.1.1)) hz.2
    exact And.intro ((agree x (h x (Exists.intro i least))).mpr w.1) least

theorem exactCertificate :
    Knows price ok seen <-> forall x, Needed price ok x -> seen x :=
  Iff.intro (necessary price ok seen) (enough price ok seen)

-- This rule uses just revealed labels. All cheaper keys on one bill failed.
def Ready (x : X) :=
  Not (seen x) /\ exists i, forall y, price i y < price i x -> seen y /\ Not (ok y)

theorem noWaste (x : X) (r : Ready price ok seen x) : Needed price ok x := by
  cases r.2 with
  | intro i cheap =>
    exact Exists.intro i (fun y hy =>
      Nat.le_of_not_lt (fun lt => (cheap y lt).2 hy))

theorem canProgress (unknown : Not (Knows price ok seen)) :
    exists x, Ready price ok seen x := by
  classical
  apply Classical.byContradiction
  intro blocked
  apply unknown
  apply enough
  intro x hx
  apply Classical.byContradiction
  intro miss
  cases hx with
  | intro i h =>
    cases bestBelow (price i) (fun z => Not (seen z)) x miss with
    | intro z hz =>
      apply blocked
      refine Exists.intro z (And.intro hz.1.1 (Exists.intro i ?_))
      intro y lt
      constructor
      . exact Classical.byContradiction (fun ny =>
          Nat.not_le_of_gt lt (hz.1.2 y ny))
      . exact fun hy => Nat.not_le_of_gt lt (Nat.le_trans hz.2 (h y hy))

theorem stopIff : Knows price ok seen <-> Not (exists x, Ready price ok seen x) := by
  classical
  constructor
  . intro h possible
    cases possible with
    | intro x r => exact r.1 (necessary price ok seen h x (noWaste price ok seen x r))
  . intro no
    exact Classical.byContradiction (fun h => no (canProgress price ok seen h))

-- A finished run records only its new questions.
inductive Run (c : I -> X -> Nat) (pass : X -> Prop) :
    (X -> Prop) -> List X -> Prop where
  | done {s} (stop : Not (exists x, Ready c pass s x)) : Run c pass s []
  | ask {s x xs} (ready : Ready c pass s x)
      (tail : Run c pass (fun z => s z \/ z = x) xs) : Run c pass s (x :: xs)

theorem exactRun {xs : List X} (run : Run price ok seen xs) :
    xs.Nodup /\ forall z, (List.Mem z xs <-> Needed price ok z /\ Not (seen z)) := by
  induction run with
  | @done s stop =>
    constructor
    . exact List.nodup_nil
    . intro z
      constructor
      . intro h
        cases h
      . intro h
        exact False.elim (h.2 (necessary price ok s ((stopIff price ok s).mpr stop) z h.1))
  | @ask s x xs r _ ih =>
    constructor
    . apply List.nodup_cons.mpr
      exact And.intro (fun h => ((ih.2 x).mp h).2 (Or.inr rfl)) ih.1
    . intro z
      change Membership.mem (x :: xs) z <-> _
      rw [List.mem_cons]
      constructor
      . intro m
        cases m with
        | inl eq =>
          subst z
          exact And.intro (noWaste price ok s x r) r.1
        | inr sub =>
          have rest := (ih.2 z).mp sub
          exact And.intro rest.1 (fun h => rest.2 (Or.inl h))
      . intro h
        by_cases eq : z = x
        . exact Or.inl eq
        . exact Or.inr ((ih.2 z).mpr (And.intro h.1 (fun b => b.elim h.2 eq)))

-- Even on an infinite menu, any finite sufficient list bounds the
-- total number of additional queries needed by the rule, duplicates included.
theorem budget (prior : X -> Prop) (xs : List X)
    (enoughBits : Knows price ok (fun z => prior z \/ List.Mem z xs)) :
    exists ys, Run price ok prior ys /\ ys.length <= xs.length := by
  classical
  by_cases done : Knows price ok prior
  case pos =>
    exact Exists.intro [] (And.intro (Run.done ((stopIff price ok prior).mp done))
      (Nat.zero_le _))
  case neg =>
    cases canProgress price ok prior done with
    | intro x r =>
      have hx : List.Mem x xs :=
        (necessary price ok _ enoughBits x (noWaste price ok prior x r)).resolve_left r.1
      have next : Knows price ok
          (fun z => (prior z \/ z = x) \/ List.Mem z (xs.erase x)) := by
        apply enough
        intro z hz
        by_cases eq : z = x
        . exact Or.inl (Or.inr eq)
        . cases necessary price ok _ enoughBits z hz with
          | inl old => exact Or.inl (Or.inl old)
          | inr mem => exact Or.inr ((List.mem_erase_of_ne eq).mpr mem)
      have pos : 0 < xs.length := List.length_pos_of_mem hx
      have sub := List.length_erase_of_mem hx
      cases budget (fun z => prior z \/ z = x) (xs.erase x) next with
      | intro ys rest =>
        refine Exists.intro (x :: ys) (And.intro (Run.ask r rest.1) ?_)
        rw [List.length_cons]
        have := rest.2
        omega
termination_by xs.length
decreasing_by omega

-- Readiness depends only on past answers.
theorem observable {alt : X -> Prop} (a : Agrees seen ok alt)
    (x : X) (r : Ready price ok seen x) : Ready price alt seen x := by
  cases r.2 with
  | intro i h =>
    refine And.intro r.1 (Exists.intro i ?_)
    intro y lt
    have old := h y lt
    exact And.intro old.1 (fun yes => old.2 ((a y old.1).mpr yes))

-- Each distinct question in a completed run has to appear in any
-- successful comparison, even one chosen with hindsight.
theorem shortest {ys : List X} (run : Run price ok seen ys) (xs : List X)
    (other : Knows price ok (fun z => seen z \/ List.Mem z xs)) :
    ys.length <= xs.length := by
  classical
  have h := exactRun price ok seen run
  have sub : forall z, List.Mem z ys -> List.Mem z xs := by
    intro z hz
    have nz := (h.2 z).mp hz
    exact (necessary price ok _ other z nz.1).resolve_left nz.2
  suffices len : forall (as bs : List X), as.Nodup ->
      (forall z, List.Mem z as -> List.Mem z bs) -> as.length <= bs.length from
    len ys xs h.1 sub
  intro as
  induction as with
  | nil => exact fun _ _ _ => Nat.zero_le _
  | cons a as ih =>
    intro bs nd incl
    have mem : List.Mem a bs := incl a (List.Mem.head _)
    have ne := (List.nodup_cons.mp nd).1
    have tail : forall z, List.Mem z as -> List.Mem z (bs.erase a) := by
      intro z hz
      have diff : Not (z = a) := by
        intro eq
        subst z
        exact ne hz
      exact (List.mem_erase_of_ne diff).mpr (incl z (List.Mem.tail _ hz))
    have le := ih _ (List.nodup_cons.mp nd).2 tail
    have pos := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at le
    rw [List.length_cons]
    omega

theorem fits (n : Nat) :
    (exists xs, Knows price ok (fun z => seen z \/ List.Mem z xs) /\ xs.length <= n)
      <-> (exists ys, Run price ok seen ys /\ ys.length <= n) := by
  constructor
  . intro possible
    cases possible with
    | intro xs h =>
      cases budget price ok seen xs h.1 with
      | intro ys good => exact Exists.intro ys (And.intro good.1 (Nat.le_trans good.2 h.2))
  . intro possible
    cases possible with
    | intro ys h =>
      refine Exists.intro ys (And.intro (enough price ok _ ?_) h.2)
      intro z hz
      by_cases haveIt : seen z
      . exact Or.inl haveIt
      . exact Or.inr (((exactRun price ok seen h.1).2 z).mpr (And.intro hz haveIt))

end NecessaryChecks

open NecessaryChecks
#print axioms exactCertificate
#print axioms noWaste
#print axioms canProgress
#print axioms stopIff
#print axioms exactRun
#print axioms budget
#print axioms observable
#print axioms shortest
#print axioms fits
