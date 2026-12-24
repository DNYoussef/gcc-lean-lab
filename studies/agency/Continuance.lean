import Carse.Cooperation
import Carse.Channel
import Carse.Reading

set_option autoImplicit false
namespace Sol.Continuance
open Carse

-- A wrong response allows n more ticks, then no further move.
-- Correct response permits an actual infinite play. No probability law.
def play (n : Nat) (chosen needed : Bool) :=
  if chosen = needed then Tick else Until n

theorem survives (n : Nat) (a b : Bool) :
    Viable (play n a b) 0 <-> a = b := by
  unfold play
  split
  . rename_i h
    exact iff_of_true (invariantPlay (step := Tick) (s := 0) (live := fun _ => True)
      (fun s _ => Exists.intro (s+1) (And.intro rfl trivial)) trivial) h
  . rename_i h
    exact iff_of_false (anyPrefixCanMislead n).2.2 h

variable {W R Q S : Type}
-- Archive fixed first. The question is revealed before
-- the decision. The world is hidden. Answers may use all of the archive.
def Ready (record : W -> R) (question : Q -> W -> Bool) :=
  forall q : Q, exists answer : R -> Bool, forall w n,
    Viable (play n (answer (record w)) (question q w)) 0

theorem readyIff (record : W -> R) (question : Q -> W -> Bool) :
    Ready record question <-> forall q, Determines record (question q) := by
  constructor
  . intro ok q x y same
    cases ok q with
    | intro answer h =>
      rw [<- (survives _ _ _).mp (h x 0), <- (survives _ _ _).mp (h y 0), same]
  . intro sufficient q
    have get : Channel.Recovers (fun w r => record w = r) (question q) := by
      apply (Channel.unique_iff _ _).mpr
      intro r w v hw hv
      exact sufficient q w v (hw.trans hv.symm)
    cases get with
    | intro read h =>
      exact Exists.intro read (fun w n => (survives n _ _).mpr (h w _ rfl))

-- A potentially useful source need only preserve distinctions relevant
-- to the family of questions, not every microscopic difference.
theorem independentSource (record : W -> R) (live : W -> S)
    (question : Q -> W -> Bool) :
    Ready (fun w => (record w,live w)) question <->
    forall q x y, record x = record y -> Ne (question q x) (question q y) ->
      Ne (live x) (live y) := by
  rw [readyIff]
  exact forall_congr' (fun q => recordCriterion record (question q) live)

-- Any computation on the old record alone, including an entire
-- simulated ensemble, adds no new distinction. No resource bound.
theorem simulation (record : W -> R) (sim : R -> S) (question : Q -> W -> Bool) :
    Ready (fun w => (record w,sim (record w))) question <-> Ready record question := by
  rw [readyIff, readyIff]
  constructor
  . exact fun h q x y eq => h q x y (Prod.ext eq (congrArg sim eq))
  . exact fun h q => addContext (h q)

-- Worst case over ALL later binary questions. This quantifier is strong.
theorem allQuestions (record : W -> R) :
    Ready record (fun q : W -> Bool => q) <-> Function.Injective record := by
  classical
  rw [readyIff]
  constructor
  . intro h x y same
    have eq := h (fun z => decide (x = z)) x y same
    simpa using eq
  . exact fun inj q x y same => congrArg q (inj same)

-- Either single observation still misses
-- an interaction. Keeping both observations or a faithful archive works.
def joint (_ : Unit) (w : Nat -> Bool) := xor (w 0) (w 1)

theorem complementarity :
    Not (Ready (fun w : Nat -> Bool => w 0) joint) /\
    Not (Ready (fun w : Nat -> Bool => w 1) joint) /\
    Ready (fun w : Nat -> Bool => (w 0,w 1)) joint := by
  simp only [readyIff]
  refine And.intro (fun h => ?_) (And.intro (fun h => ?_) ?_)
  . exact Bool.false_ne_true (h () (fun _ => false) (fun n => decide (n = 1)) rfl)
  . exact Bool.false_ne_true (h () (fun _ => false) (fun n => decide (n = 0)) rfl)
  . intro q x y same
    exact congrArg (fun z : Prod Bool Bool => xor z.1 z.2) same

-- A fully observed internal coordinate need not reveal an external one.
theorem exactInterior {Body : Type} (b : Body) (sim : Body -> S) :
    Not (Ready (fun w : Prod Body Bool => (w.1,sim w.1))
      (fun _ : Unit => Prod.snd)) := by
  intro h
  exact Bool.false_ne_true (((readyIff _ _).mp h) () (b,false) (b,true) rfl)

-- A perfect history of arbitrary finite length. This uncertainty comes
-- from the admissible streams, not from a theorem about all dynamics.
def past (n : Nat) (w : Nat -> Bool) := fun i : Fin n => w i.val

theorem openFuture (n k : Nat) (late : n <= k) (sim : (Fin n -> Bool) -> S) :
    Not (Ready (fun w => (past n w,sim (past n w))) (fun _ : Unit => fun w => w k)) /\
    Ready (fun w => (past n w,w k)) (fun _ : Unit => fun w => w k) := by
  rw [simulation, readyIff, readyIff]
  constructor
  . intro h
    have eq : past n (fun _ => false) = past n (fun i => decide (i = k)) := by
      funext i
      have ne := Nat.ne_of_lt (lt_of_lt_of_le i.isLt late)
      simp [past, ne]
    have contra := h () _ _ eq
    simp at contra
  . exact fun _ _ _ same => congrArg Prod.snd same

-- Continuation takes priority. Ordinary payoffs only rank two viable
-- options. If both fail, this partial order makes no recommendation.
def Better (a b : Prop) (u v : Int) := a /\ (Not b \/ v < u)

theorem preserveFirst (record : W -> R) (live : W -> S)
    (ask : Q -> W -> Bool) (q : Q) (x y : W)
    (same : record x = record y) (clash : Ne (ask q x) (ask q y))
    (repairs : forall i a b, record a = record b -> Ne (ask i a) (ask i b) ->
       Ne (live a) (live b)) (sim : R -> S) (u v : Int) :
    Better (Ready (fun w => (record w,live w)) ask)
      (Ready (fun w => (record w,sim (record w))) ask) u v := by
  refine And.intro ((independentSource _ _ _).mpr repairs) (Or.inl ?_)
  intro h
  exact clash (((readyIff _ _).mp ((simulation _ _ _).mp h)) q x y same)

-- The deadline can be arbitrarily far beyond the archival cutoff.
-- Old context (bit zero) interacts with a new observation at the deadline.
-- This theorem quantifies over every positive date. In the late case,
-- even the full stream of observations strictly BEFORE that date is given.
def covers (t : Nat) (signal : (Nat -> Bool) -> S) :=
  Ready signal
    (fun _ : Unit => fun w => xor (w 0) (w (t+1)))

theorem unknownDeadline (t : Nat) (sim : (Fin (t+1) -> Bool) -> S) (u v : Int) :
    Better (covers t (fun w => (w 0,w (t+1))))
      (covers t (fun w => (past (t+1) w,sim (past (t+1) w)))) u v := by
  unfold covers
  rw [simulation]
  constructor
  . apply (readyIff _ _).mpr
    exact fun _ _ _ eq => congrArg (fun z : Prod Bool Bool => xor z.1 z.2) eq
  . left
    intro old
    have fail := (readyIff _ _).mp old
    have same : past (t+1) (fun _ => false) = past (t+1) (fun i => decide (i = t+1)) := by
      funext i
      have ne := Nat.ne_of_lt i.isLt
      simp [past, ne]
    have h := fail () _ _ same
    simp at h

end Sol.Continuance
