import Connections.ChoiceQueries

/-! Disjoint supports of adverse completions force distinct adaptive queries. -/
namespace Connections.DisjointQueries
open Connections.ChoiceQueries

variable {K V O : Type}

/-- A fixed output is admissible on every table compatible with the observed keys. -/
def Certificate (ok : (K -> V) -> O -> Prop) (d : K -> V) (paid : List K) (out : O) :=
  forall f, (forall k, Membership.mem paid k -> d k = f k) -> ok f out

/-- The paid values rule out a bad completion precisely when some paid key differs.
    Quantification is over all bad completions for the same proposed output. -/
theorem certificateIff (ok : (K -> V) -> O -> Prop) (d : K -> V) (paid : List K) (out : O) :
    Certificate ok d paid out <->
    forall f, Not (ok f out) -> exists k, Membership.mem paid k /\ Ne (d k) (f k) := by
  constructor
  . intro cert f bad
    apply Classical.byContradiction
    intro no
    apply bad
    apply cert f
    intro k h
    apply Classical.byContradiction
    intro diff
    exact no (Exists.intro k (And.intro h diff))
  . intro hits f agree
    apply Classical.byContradiction
    intro bad
    cases hits f bad with
    | intro k h => exact h.2 (agree k h.1)

/-- A sound deterministic tree chooses one action that works throughout
    the class of tables producing this ordered transcript. -/
theorem commonOutput {ok : (K -> V) -> O -> Prop} {t : Tree K V O}
    (sound : Sound ok t) (d : K -> V) : Certificate ok d (play t d).keys (play t d).output := by
  intro f agree
  have same := replay t d f agree
  rw [same]
  exact sound f

/-- A finite support may be an overestimate. The witness table agrees
    outside the support and makes this particular output inadmissible. -/
def Adverse (ok : (K -> V) -> O -> Prop) (d : K -> V) (out : O) (s : List K) :=
  exists f, (forall k, Not (Membership.mem s k) -> d k = f k) /\ Not (ok f out)

theorem singletonIff (ok : (K -> V) -> O -> Prop) (d : K -> V) (out : O) (k : K) :
    Adverse ok d out [k] <-> Witness ok d out k := by
  constructor
  . intro h
    cases h with
    | intro f p =>
      exact Exists.intro f (And.intro (fun j diff => (p.1 j (by simpa using diff)).symm) p.2)
  . intro h
    cases h with
    | intro f p =>
      exact Exists.intro f (And.intro (fun j miss => (p.1 j (by simpa using miss)).symm) p.2)

theorem hitSupport {ok : (K -> V) -> O -> Prop} {t : Tree K V O}
    (sound : Sound ok t) (d : K -> V) {s : List K}
    (bad : Adverse ok d (play t d).output s) :
    exists k, Membership.mem s k /\ Membership.mem (play t d).keys k := by
  cases bad with
  | intro f h =>
    have cert := commonOutput sound d
    cases (certificateIff _ _ _ _).mp cert f h.2 with
    | intro k v =>
      refine Exists.intro k (And.intro ?_ v.1)
      apply Classical.byContradiction
      exact fun missing => v.2 (h.1 k missing)

def Apart (s t : List K) := forall k, Membership.mem s k -> Not (Membership.mem t k)

/-- Keep one occurrence of each queried key. -/
def distinct [DecidableEq K] : List K -> List K
  | [] => []
  | x :: xs => if Membership.mem xs x then distinct xs else x :: distinct xs

theorem memDistinct [DecidableEq K] (ks : List K) (k : K) :
    Membership.mem (distinct ks) k <-> Membership.mem ks k := by
  induction ks with
  | nil => rfl
  | cons x xs ih =>
    by_cases had : Membership.mem xs x
    . rw [distinct,if_pos had,ih,List.mem_cons]
      exact Iff.intro Or.inr (fun h => h.elim (fun eq => eq.symm.subst had) id)
    . simp only [distinct,if_neg had,List.mem_cons,ih]

theorem distinctNodup [DecidableEq K] (ks : List K) : (distinct ks).Nodup := by
  induction ks with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    by_cases had : Membership.mem xs x
    . simpa only [distinct,if_pos had] using ih
    . rw [distinct,if_neg had,List.nodup_cons]
      exact And.intro (fun h => had ((memDistinct _ _).mp h)) ih

private theorem packing [DecidableEq K] (sets : List (List K)) (paid : List K)
    (disjoint : sets.Pairwise Apart)
    (hits : forall s, Membership.mem sets s -> exists k, Membership.mem s k /\ Membership.mem paid k) :
    sets.length <= paid.length := by
  induction sets generalizing paid with
  | nil => simp
  | cons s ss ih =>
    cases hits s (List.Mem.head _) with
    | intro k chosen =>
      have other (u : List K) (hu : Membership.mem ss u) :
          exists j, Membership.mem u j /\ Membership.mem (paid.erase k) j := by
        cases hits u (List.Mem.tail _ hu) with
        | intro j v =>
          have diff : Ne j k := by
            intro eq
            subst j
            exact (List.pairwise_cons.mp disjoint).1 u hu k chosen.1 v.1
          exact Exists.intro j (And.intro v.1 ((List.mem_erase_of_ne diff).mpr v.2))
      have bound := ih (paid.erase k) (List.pairwise_cons.mp disjoint).2 other
      have nonzero := List.length_pos_of_mem chosen.2
      rw [List.length_erase_of_mem chosen.2] at bound
      simp only [List.length_cons]
      omega

/-- Each listed support has its own bad completion. Disjointness forces
    a different paid key per support, even when the run repeats a key. -/
theorem packingBound [DecidableEq K] {ok : (K -> V) -> O -> Prop} {t : Tree K V O}
    (sound : Sound ok t) (d : K -> V) (sets : List (List K))
    (disjoint : sets.Pairwise Apart)
    (bad : forall s, Membership.mem sets s -> Adverse ok d (play t d).output s) :
    sets.length <= (distinct (play t d).keys).length := by
  apply packing sets _ disjoint
  intro s hs
  cases hitSupport sound d (bad s hs) with
  | intro k v => exact Exists.intro k (And.intro v.1 ((memDistinct _ _).mpr v.2))

namespace Three
open Connections.ChoiceQueries.Interaction

theorem rivals :
    Adverse balanced Tie.failed Setting.first [false,true] := by
  refine Exists.intro Tie.both (And.intro ?_ ?_)
  . intro k missing
    cases k <;> simp at missing
  . intro still
    exact (keepsIff _).mp still (And.intro rfl rfl)

/-- The single bad completion where both failed rivals now pass improves
    the singleton bound from zero to one distinct key on the actual table. -/
theorem improvement {t : Tree Bool (Option Nat) Setting} (sound : Sound balanced t) :
    (forall k, Not (Witness balanced Tie.failed Setting.first k)) /\
    1 <= (distinct (play t Tie.failed).keys).length := by
  refine And.intro noSingleton ?_
  have got : (play t Tie.failed).output = Setting.first := by
    have ok := sound Tie.failed
    cases h : (play t Tie.failed).output with
    | first => rfl
    | middle =>
      rw [h] at ok
      exact False.elim ((by decide : Not (Tie.failed false = some 0)) ok.1)
    | last =>
      rw [h] at ok
      exact False.elim ok
  apply packingBound sound Tie.failed [[false,true]] (by simp)
  intro s member
  have eq : s = [false,true] := by simpa using member
  rw [eq,got]
  exact rivals

/-- The existing rival probe, under the local example's original name. -/
def choose : Tree Bool (Option Nat) Setting := probe

theorem attained : Sound balanced choose /\ (play choose Tie.failed).keys = [false] :=
  And.intro probeSound probeOne

end Three

namespace Overlap

/-- A finite predicate with three candidate bad pairs. All three must be
    hit, but the same query can hit two of them. -/
def majority (d : Fin 3 -> Bool) := (d 0 && d 1) || (d 0 && d 2) || (d 1 && d 2)

def valid (d : Fin 3 -> Bool) (answer : Bool) := answer = majority d

def zero (_ : Fin 3) := false

def pairs : List (List (Fin 3)) := [[0,1],[0,2],[1,2]]

def vote : Tree (Fin 3) Bool Bool :=
  .ask 0 (fun x => .ask 1 (fun y => if x = y then .stop x else .ask 2 (fun z => .stop z)))

theorem voteSound : Sound valid vote := by
  intro d
  cases a : d 0 <;> cases b : d 1 <;> cases c : d 2 <;> simp [valid,vote,play,majority,a,b,c]

private theorem pairBad (s : List (Fin 3))
    (change : majority (fun k => decide (Membership.mem s k)) = true) :
    Adverse valid zero false s := by
  refine Exists.intro (fun k => decide (Membership.mem s k)) (And.intro ?_ ?_)
  . intro k miss
    simp [zero,miss]
  . intro same
    exact Bool.false_ne_true (same.trans change)

theorem threePairs : forall s, Membership.mem pairs s -> Adverse valid zero false s := by
  intro s hs
  simp [pairs] at hs
  rcases hs with h | h | h <;> subst s <;> apply pairBad <;> decide

/-- Each two-element subset is adverse; any pair of these sets overlaps.
    The two distinct calls in this sound run refute counting all three. -/
theorem twoCalls : (play vote zero).keys = [0,1] /\ pairs.length = 3 /\
    (forall s, Membership.mem pairs s -> exists k, Membership.mem s k /\ Membership.mem (play vote zero).keys k) := by
  refine And.intro rfl (And.intro rfl ?_)
  intro s hs
  exact hitSupport voteSound zero (threePairs s hs)

/-- No two of the three adverse pairs may enter a disjoint packing. -/
theorem pairOverlap (s u : List (Fin 3)) (hs : Membership.mem pairs s)
    (hu : Membership.mem pairs u) : Not (Apart s u) := by
  simp [pairs] at hs hu
  rcases hs with h | h | h <;> subst s <;> rcases hu with h | h | h <;> subst u <;>
    unfold Apart <;> decide

private def opposite (k : Fin 3) : List (Fin 3) :=
  if k = 0 then [1,2] else if k = 1 then [0,2] else [0,1]

/-- No two of these pairs are Apart, so packing from them gives one.
    One key misses its opposite pair, so two distinct calls are necessary. -/
theorem needTwo {t : Tree (Fin 3) Bool Bool} (sound : Sound valid t) :
    2 <= (distinct (play t zero).keys).length := by
  have out : (play t zero).output = false := sound zero
  have hits (s : List (Fin 3)) (hs : Membership.mem pairs s) :
      exists k, Membership.mem s k /\ Membership.mem (distinct (play t zero).keys) k := by
    have witness := threePairs s hs
    rw [<- out] at witness
    cases hitSupport sound zero witness with
    | intro k h => exact Exists.intro k (And.intro h.1 ((memDistinct _ _).mpr h.2))
  generalize distinct (play t zero).keys = xs at hits
  cases xs with
  | nil =>
    have hh := hits [0,1] (by decide)
    simp at hh
  | cons x tail =>
    cases tail with
    | cons y rest => simp
    | nil =>
      have avoid : forall k : Fin 3, Membership.mem pairs (opposite k) /\
          Not (Membership.mem (opposite k) k) := by decide
      cases hits (opposite x) (avoid x).1 with
      | intro k h =>
        have same : k = x := by simpa using h.2
        exact False.elim ((avoid x).2 (same.subst h.1))

end Overlap
end Connections.DisjointQueries
