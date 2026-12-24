import Connections.TwoSettings

/-! Instance-specific query lower bounds for a set of winners or one recommendation. -/
namespace Connections.ChoiceQueries

/-- Deterministic decision tree. Its next key or decision can depend on every
    previous answer. There is no requirement that a key be queried just once. -/
inductive Tree (K V O : Type) where
  | stop (output : O)
  | ask (key : K) (next : V -> Tree K V O)

structure Run (K V O : Type) where
  transcript : List (Prod K V)
  output : O

variable {K V O : Type}

def play : Tree K V O -> (K -> V) -> Run K V O
  | .stop output, _ => {transcript := [], output := output}
  | .ask k next, d =>
    let rest := play (next (d k)) d
    {transcript := (k,d k) :: rest.transcript, output := rest.output}

def Run.keys (r : Run K V O) := r.transcript.map Prod.fst

/-- All keys in the actual transcript have the same response on the second
    input. Even the adaptive branch and complete ordered transcript coincide. -/
theorem replay (t : Tree K V O) (d f : K -> V)
    (agree : forall j, Membership.mem (play t d).keys j -> d j = f j) :
    play t d = play t f := by
  induction t with
  | stop o => rfl
  | ask j next ih =>
    have same := agree j (by simp [play, Run.keys])
    have sub := ih (d j) (fun k hk => agree k (by
      simp only [play,Run.keys,List.map_cons]
      exact List.Mem.tail _ hk))
    simp only [play]
    rw [<- same, sub]

/-- Prices and any other known information are fixed parameters of ok.
    Every function d is an admissible table of unseen row answers. -/
def Sound (ok : (K -> V) -> O -> Prop) (t : Tree K V O) :=
  forall d, ok d (play t d).output

def Witness (ok : (K -> V) -> O -> Prop) (d : K -> V) (out : O) (k : K) :=
  exists f : K -> V, (forall j, Ne j k -> f j = d j) /\ Not (ok f out)

/-- A reply-changing completion invalidating this actual output forces its
    key onto the transcript of a sound chooser returning this output here. -/
theorem mustRead {ok : (K -> V) -> O -> Prop}
    {t : Tree K V O} (sound : Sound ok t) (d : K -> V) (k : K)
    (w : Witness ok d (play t d).output k) : Membership.mem (play t d).keys k := by
  cases w with
  | intro f p =>
    by_cases seen : Membership.mem (play t d).keys k
    . exact seen
    . have agree : forall j, Membership.mem (play t d).keys j -> d j = f j := by
        intro j paid
        apply Eq.symm
        apply p.1 j
        intro same
        subst j
        exact seen paid
      have eq := replay t d f agree
      have valid := sound f
      rw [<- eq] at valid
      exact False.elim (p.2 valid)

private theorem countSubset [DecidableEq K] (wanted paid : List K)
    (nd : wanted.Nodup) (sub : forall k, Membership.mem wanted k -> Membership.mem paid k) :
    wanted.length <= paid.length := by
  induction wanted generalizing paid with
  | nil => simp
  | cons k xs ih =>
    have seen := sub k (List.Mem.head _)
    have remaining (j : K) (hj : Membership.mem xs j) : Membership.mem (paid.erase k) j := by
      have diff : Ne j k := by
        intro equal
        subst j
        exact (List.nodup_cons.mp nd).1 hj
      exact (List.mem_erase_of_ne diff).mpr (sub j (List.Mem.tail _ hj))
    have tail := ih (paid.erase k) (List.nodup_cons.mp nd).2 remaining
    have nonzero : 0 < paid.length := List.length_pos_of_mem seen
    rw [List.length_erase_of_mem seen] at tail
    simp only [List.length_cons]
    omega

theorem countWitnesses [DecidableEq K] {ok : (K -> V) -> O -> Prop}
    {t : Tree K V O} (sound : Sound ok t) (d : K -> V) (ks : List K) (nd : ks.Nodup)
    (w : forall k, Membership.mem ks k -> Witness ok d (play t d).output k) :
    ks.length <= (play t d).transcript.length := by
  simpa [Run.keys] using countSubset ks (play t d).keys nd (fun k hk => mustRead sound d k (w k hk))

/-- An abstention is acceptable only if no key wins. -/
def Accept (win : (K -> V) -> K -> Prop) (d : K -> V) : Option K -> Prop
  | none => forall j, Not (win d j)
  | some k => win d k

/-- Reporting all tied winners requires pointwise equality of membership. -/
def Exact (win : (K -> V) -> K -> Prop) (d : K -> V) (out : K -> Prop) :=
  forall k, out k <-> win d k

theorem recommendation {win : (K -> V) -> K -> Prop}
    {t : Tree K V (Option K)} (sound : Sound (Accept win) t) (d f : K -> V) (i k : K)
    (got : (play t d).output = some i) (same : forall j, Ne j k -> f j = d j)
    (lose : Not (win f i)) : Membership.mem (play t d).keys k := by
  apply mustRead sound d k
  rw [got]
  exact Exists.intro f (And.intro same lose)

theorem abstention {win : (K -> V) -> K -> Prop}
    {t : Tree K V (Option K)} (sound : Sound (Accept win) t) (d f : K -> V) (k : K)
    (got : (play t d).output = none) (same : forall j, Ne j k -> f j = d j)
    (gain : exists j, win f j) : Membership.mem (play t d).keys k := by
  apply mustRead sound d k
  rw [got]
  cases gain with
  | intro j h => exact Exists.intro f (And.intro same (fun empty => empty j h))

theorem exactMembership {win : (K -> V) -> K -> Prop}
    {t : Tree K V (K -> Prop)} (sound : Sound (Exact win) t) (d f : K -> V) (i k : K)
    (same : forall j, Ne j k -> f j = d j) (changed : Not (win d i <-> win f i)) :
    Membership.mem (play t d).keys k := by
  apply mustRead sound d k
  refine Exists.intro f (And.intro same ?_)
  intro correct
  exact changed ((sound d i).symm.trans (correct i))

namespace Tie
open Connections.TwoSettings

/-- Equal work and size. Error zero is the only passing error here. -/
def card (e : Option Nat) := score 0 0 1 1 e

def winner (d : Bool -> Option Nat) (k : Bool) := Chosen (card (d k)) (card (d (!k)))

private theorem cardEq (e : Option Nat) :
    card e = if e = some 0 then some (Card.mk 0 1 1) else none := by
  cases e with
  | none => rfl
  | some n => cases n <;> rfl

theorem winnerIff (d : Bool -> Option Nat) (k : Bool) : winner d k <-> d k = some 0 := by
  unfold winner
  rw [cardEq,cardEq]
  by_cases h : d k = some 0 <;> by_cases r : d (!k) = some 0 <;>
    simp [h,r,Chosen,Preferred,worst,total,loss,Fallback]

/-- Ask A first. A pass ends the search; an unsuccessful A triggers B. -/
def choose : Tree Bool (Option Nat) (Option Bool) :=
  .ask false (fun a => if a = some 0 then .stop (some false)
    else .ask true (fun b => .stop (if b = some 0 then some true else none)))

theorem chooseSound : Sound (Accept winner) choose := by
  intro d
  by_cases a : d false = some 0
  . simpa [play,choose,a,Accept] using (winnerIff d false).mpr a
  . by_cases b : d true = some 0
    . simpa [play,choose,a,b,Accept] using (winnerIff d true).mpr b
    . simp [play,choose,a,b,Accept]
      exact And.intro (fun h => a ((winnerIff d false).mp h))
                      (fun h => b ((winnerIff d true).mp h))

def both (_ : Bool) : Option Nat := some 0

theorem oneCall : (play choose both).keys = [false] /\ (play choose both).output = some false :=
  And.intro rfl rfl

/-- Failure of either setting removes that tied identity, while its rival
    still passes. Their separate mustRead witnesses give the count below. -/
theorem allNeedTwo {t : Tree Bool (Option Nat) (Bool -> Prop)} (sound : Sound (Exact winner) t) :
    2 <= (play t both).transcript.length := by
  apply countWitnesses sound both [false,true] (by decide)
  intro k _
  let alt : Bool -> Option Nat := fun j => if j = k then none else both j
  refine Exists.intro alt (And.intro (fun j ne => if_neg ne) ?_)
  intro stable
  have actual := (sound both k).mpr ((winnerIff both k).mpr rfl)
  have passing := (winnerIff alt k).mp ((stable k).mp actual)
  simp [alt] at passing

def failed (_ : Bool) : Option Nat := none

theorem abstainNeedsTwo {t : Tree Bool (Option Nat) (Option Bool)} (sound : Sound (Accept winner) t) :
    2 <= (play t failed).transcript.length := by
  have out : (play t failed).output = none := by
    cases e : (play t failed).output with
    | none => rfl
    | some k =>
      have wins := sound failed
      rw [e] at wins
      have ok := (winnerIff failed k).mp wins
      contradiction
  apply countWitnesses sound failed [false,true] (by decide)
  intro k _
  let alt : Bool -> Option Nat := fun j => if j = k then some 0 else none
  rw [out]
  refine Exists.intro alt (And.intro (fun j ne => if_neg ne) ?_)
  intro empty
  exact empty k ((winnerIff alt k).mpr (if_pos rfl))

end Tie

namespace Interaction
open Connections.TwoSettings
open Connections.TwoSettings.Three

/-- A has already passed at the floor. B and C have fixed costs and size
    from TwoSettings.Three. A zero result passes at the floor for either
    rival; failure or positive error is rejected by a zero cap. -/
def KeepsA (d : Bool -> Option Nat) : Prop :=
  if d false = some 0 then
    if d true = some 0 then
      largest a b c <= largest b a c /\ largest a b c <= largest c a b
    else Preferred a b
  else if d true = some 0 then Preferred a c else True

/-- Here the three-way worst-loss minimum is strict, so remaining tie
    breaks never apply. On this menu A loses only when both rivals pass. -/
theorem keepsIff (d : Bool -> Option Nat) :
    KeepsA d <-> Not (d false = some 0 /\ d true = some 0) := by
  have winsB := switch.1
  have winsC := switch.2.2.1
  have loses : Not (largest a b c <= largest b a c) := by decide +kernel
  by_cases left : d false = some 0 <;> by_cases right : d true = some 0 <;>
    simp [KeepsA,left,right,winsB,winsC,loses]

inductive Setting where
  | first | middle | last

/-- The middle and last arms stipulate the outcomes of Three.switch.
    The first arm uses the score comparisons directly via KeepsA. -/
def balanced (d : Bool -> Option Nat) : Setting -> Prop
  | .first => KeepsA d
  | .middle => d false = some 0 /\ d true = some 0
  | .last => False

/-- On two failures, no unilateral replacement invalidates returning A. -/
theorem noSingleton (k : Bool) : Not (Witness balanced Tie.failed Setting.first k) := by
  intro w
  cases w with
  | intro f hw =>
    apply hw.2
    apply (keepsIff f).mpr
    intro pass
    cases k with
    | false => have same := hw.1 true (by decide)
               simp [same,Tie.failed] at pass
    | true => have same := hw.1 false (by decide)
              simp [same,Tie.failed] at pass

/-- Even one acceptable output needs an additional query when both rivals
    actually fail. A must win there, while B wins if both pass. -/
theorem nonempty {t : Tree Bool (Option Nat) Setting} (sound : Sound balanced t) :
    Ne (play t Tie.failed).keys [] := by
  intro nil
  have other := replay t Tie.failed Tie.both (by simp [nil])
  have before := sound Tie.failed
  have after := sound Tie.both
  rw [<- other] at after
  cases h : (play t Tie.failed).output <;> rw [h] at before after
  . exact (keepsIff _).mp after (And.intro rfl rfl)
  . exact (by decide : Not (Tie.failed false = some 0)) before.1
  . exact before

/-- Check B first. A is safe after a failed B; if B passes, consult C. -/
def probe : Tree Bool (Option Nat) Setting :=
  .ask false (fun b => if b = some 0 then
    .ask true (fun c => .stop (if c = some 0 then .middle else .first))
    else .stop .first)

theorem probeSound : Sound balanced probe := by
  intro d
  by_cases b : d false = some 0
  . by_cases c : d true = some 0
    . simp [play, probe, b, c, balanced]
    . simp [play, probe, b, c, balanced, keepsIff]
  . simp [play, probe, b, balanced, keepsIff]

theorem probeOne : (play probe Tie.failed).keys = [false] := rfl

end Interaction

namespace Tie

/-- Read the two replies and report membership for each key. -/
def exactChooser : Tree Bool (Option Nat) (Bool -> Prop) :=
  .ask false (fun a => .ask true (fun b =>
    .stop (fun k => (if k then b else a) = some 0)))

theorem exactChooserSound : Sound (Exact winner) exactChooser := by
  intro d k
  cases k <;> exact (winnerIff d _).symm

theorem exactChooserKeys (d : Bool -> Option Nat) :
    (play exactChooser d).keys = [false,true] := rfl

end Tie
end Connections.ChoiceQueries
