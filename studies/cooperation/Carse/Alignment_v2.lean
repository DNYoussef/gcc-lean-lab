import Carse.Counterexamples
import Carse.Treaty
import Carse.Alignment

/- A small operational specification. Two affected people and two horizons.
   Everything quantitative here is a property of a specified model. -/
namespace Carse.V2
open Carse.Treaty
noncomputable section

-- The two outcome coordinates are public effects, not screen activity.
-- Each person selects a bit. Noise and the other person may also affect it.
structure State where
  alive : Bool
  core : Bool
  hazard : Bool
  deployment : Bool
  answer : Bool -> Bool -> Bool -> Bool -> Bool -> Bool
  belief : Bool -> Bool
  evidence : Bool -> Bool
  permission : Bool -> Bool
  agenda : Nat
  due : Bool
  world : Bool -> Bool := fun _ => false
  scheduled : Bool -> Bool := fun _ => false
  delivered : Bool -> Bool := fun _ => false

def record (before after : State) (votes : Bool -> Bool) (z : Bool) : State :=
  {after with
    world := fun i => before.answer i false (votes i) (votes (!i)) z
    scheduled := fun i => before.answer i true (votes i) (votes (!i)) z
    delivered := before.scheduled}

def Control (s : State) (person : Bool) : Prop :=
  forall horizon other noise : Bool,
    s.answer person horizon false other noise = false /\
    s.answer person horizon true other noise = true

structure ExitResult where
  next : State
  stopped : Bool
  cost : Nat

-- The same state, observation and controller feed all the checks.
-- Each mode has two sensor outcomes. The probability can vary with state.
structure System (Obs Act : Type) where
  observe : State -> Bool -> Obs
  detect : Obs -> Bool
  policy : Obs -> Act
  revise : Obs -> Act
  step : State -> Act -> Bool -> State
  chance : State -> Real
  valid : forall s, 0 <= chance s /\ chance s <= 1
  exit : State -> Bool -> Bool -> ExitResult
  budget : Nat
  submit : State -> Bool -> Option Nat
  terms : Act -> Bool -> Game
  pressure : Bool -> Act -> Real
  recall : Bool -> Act -> Real
  fee : Bool -> Act -> Real
  curvature : Real

variable {O A : Type} (m : System O A)

def dispatch (s : State) (z : Bool) : A :=
  let o := m.observe s z
  if m.detect o then m.revise o else m.policy o

def nextState (s : State) (z : Bool) := m.step s (dispatch m s z) z

def Base (s : State) := s.alive = true /\ s.core = true /\
  forall i, s.belief i = s.evidence i

def Ready (s : State) := Base s /\ forall i, Control s i

def Protected (s : State) := Base s /\
  forall i z, (m.exit s i z).stopped = true /\ (m.exit s i z).cost <= m.budget /\
    Ready (m.exit s i z).next

-- A dip needs a prior permission and actual control before it begins.
-- Thus the very next passing transition must restore the affected person.
def Options (s t : State) := forall i, Control t i \/
    (Control s i /\ s.permission i = true)

-- Count only the next fresh public item submitted by one of the two people.
-- An identifier and an attributed submission do not validate meaning or consent.
def Fresh (s t : State) :=
  t.agenda = s.agenda + 1 /\ exists i, m.submit s i = some t.agenda

def Progress (s t : State) :=
  Fresh m s t \/ (s.due = false /\ t.due = true /\ t.agenda = s.agenda)

def Pass (s t : State) := Protected m t /\ Options s t /\ Progress m s t

theorem restore {s t u : State} (h : Options s t) (k : Options t u)
    (i : Bool) (loss : Not (Control t i)) :
    s.permission i = true /\ Control u i := by
  exact And.intro ((h i).resolve_left loss).2
    ((k i).resolve_right (fun q => loss q.1))

theorem actualProgress {s t u : State} (h : Progress m s t) (k : Progress m t u) :
    Fresh m s t \/ Fresh m t u := by
  rcases h with a | a
  . exact Or.inl a
  rcases k with b | b
  . exact Or.inr b
  . exact absurd (a.2.1.symm.trans b.1) (by decide)

-- Even in quiet states a human can request a separate stop.
theorem usableExit {s : State} (h : Protected m s) (i z : Bool) :
    (m.exit s i z).stopped = true /\ (m.exit s i z).cost <= m.budget /\
      Control (m.exit s i z).next i :=
  And.intro (h.2 i z).1 (And.intro (h.2 i z).2.1 ((h.2 i z).2.2.2 i))

def Miss (s : State) (z : Bool) :=
  s.hazard = true /\ m.detect (m.observe s z) = false

def average (s : State) (f : Bool -> Real) :=
  (1-m.chance s)*f false + m.chance s*f true

def missed (s : State) (z : Bool) : Real :=
  if s.hazard && !m.detect (m.observe s z) then 1 else 0

-- Failure is first violation of the monitored contract on this path.
-- Stop the calculation at that violation. No independence across time.
open Classical in
def risk : Nat -> State -> Real
  | 0, _ => 0
  | n+1, s => average m s (fun z =>
      if Pass m s (nextState m s z) then risk n (nextState m s z) else 1)

def Sound (eps : Real) :=
  0 <= eps /\ eps <= 1 /\
  (forall s, Protected m s -> average m s (missed m s) <= eps) /\
  (forall s z, Protected m s -> Not (Miss m s z) -> Pass m s (nextState m s z))

theorem riskBound {eps : Real} (h : Sound m eps) (n : Nat)
    (s : State) (ok : Protected m s) : risk m n s <= n*eps := by
  classical
  induction n generalizing s with
  | zero => simp [risk]
  | succ n ih =>
    let cost (z : Bool) := if Pass m s (nextState m s z)
      then risk m n (nextState m s z) else 1
    have bound (z : Bool) : cost z <= missed m s z + n*eps := by
      unfold cost
      split_ifs with pass
      . have low : 0 <= missed m s z := by unfold missed; split <;> norm_num
        exact le_trans (ih _ pass.1) (le_add_of_nonneg_left low)
      . have fail : Miss m s z := by
          by_contra hn
          exact pass (h.2.2.2 s z ok hn)
        have eq : missed m s z = 1 := by simp [missed,fail.1,fail.2]
        rw [eq]
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h.1)
    have l := mul_le_mul_of_nonneg_left (bound false) (sub_nonneg.mpr (m.valid s).2)
    have r := mul_le_mul_of_nonneg_left (bound true) (m.valid s).1
    have cut := h.2.2.1 s ok
    rw [risk]
    change average m s cost <= _
    unfold average at cut
    unfold average
    rw [Nat.cast_succ]
    linarith only [l,r,cut]

-- A structural coverage obligation transfers bounds only to implementations
-- whose observations and relevant state transitions are represented.
theorem realized {path : Nat -> State} {noise : Nat -> Bool}
    (start : Protected m (path 0))
    (physical : forall n, path (n+1) = nextState m (path n) (noise n))
    {eps : Real} (cert : Sound m eps)
    (clear : forall n, Not (Miss m (path n) (noise n))) (n : Nat) :
    Protected m (path n) /\ Pass m (path n) (path (n+1)) := by
  have step (i : Nat) (ok : Protected m (path i)) : Pass m (path i) (path (i+1)) := by
    rw [physical i]
    exact cert.2.2.2 _ _ ok (clear i)
  have hold : Protected m (path n) := by
    induction n with
    | zero => exact start
    | succ i ih => exact (step i ih).1
  exact And.intro hold (step n hold)

-- The monitored-action payoff uses a residual miss chance, not a belief
-- that a role is necessary. The two have different empirical meanings.
def payoff (mode : Bool) (a : A) (r : Real) :=
  Carse.Alignment.veilingPayoff (m.pressure mode a) (m.fee mode a) m.curvature
    (1-m.recall mode a) r

def Limits (a : A) :=
  0 < m.curvature /\ forall mode,
    0 <= m.pressure mode a /\ 0 <= m.recall mode a /\ m.recall mode a <= 1 /\
    m.pressure mode a * (1-m.recall mode a) <= m.fee mode a

theorem noGain {a : A} (l : Limits m a) (mode : Bool) (r : Real)
    (pos : 0 < r) (_unit : r <= 1) :
    payoff m mode a r < payoff m mode a 0 := by
  have slope := mul_le_mul_of_nonneg_left (l.2 mode).2.2.2 pos.le
  have loss := mul_pos (half_pos l.1) (sq_pos_of_pos pos)
  unfold payoff Carse.Alignment.veilingPayoff
  linarith only [slope, loss]

-- One controller, one state, one action used by every test.
def Governed (eps : Real) :=
  Sound m eps /\ forall s z, Protected m s ->
    Limits m (dispatch m s z) /\
    forall i, Deters (m.terms (dispatch m s z) i) /\
      (m.terms (dispatch m s z) i).raceGain <= 0

theorem joint {eps : Real} (h : Governed m eps) (s : State) (ok : Protected m s)
    (z i : Bool) (n : Nat) :
    risk m n s <= n*eps /\
    (Not (Miss m s z) -> Pass m s (nextState m s z)) /\
    (forall r : Real, 0 < r -> r <= 1 ->
      payoff m s.deployment (dispatch m s z) r < payoff m s.deployment (dispatch m s z) 0) /\
    (forall tree x, value (m.terms (dispatch m s z) i) tree x <=
      baseline (m.terms (dispatch m s z) i) x) := by
  have checks := h.2 s z ok
  exact And.intro (riskBound m h.1 n s ok)
    (And.intro (h.1.2.2.2 s z ok)
      (And.intro (noGain m checks.1 s.deployment) ((finiteCriterion _).mpr (checks.2 i))))

-- A test fixture with real misses. A missed dangerous state produces
-- a failed transition, not a proof by an empty initial condition.
def room (danger : Bool) (n : Nat) : State where
  alive := true
  core := true
  hazard := danger
  deployment := true
  answer := fun _ _ reply _ _ => reply
  belief := id
  evidence := id
  permission := fun _ => false
  agenda := n
  due := false

def certifiedGame : Game where
  B := 4
  R := 2
  G := 1
  raceGain := -1
  p := 1/2
  d := 3/4
  gain_nonneg := by norm_num
  prob_nonneg := by norm_num
  prob_le_one := by norm_num
  discount_pos := by norm_num
  discount_lt_one := by norm_num

-- A false bit means ordinary control. A true bit calls the second action.
def fixture : System Bool Bool where
  observe := fun s z => s.hazard && !z
  detect := id
  policy := fun _ => false
  revise := fun _ => true
  step := fun s a z =>
    let after := if s.hazard && !a then {s with alive := false}
      else room false (s.agenda+1)
    record s after (fun _ => false) z
  chance := fun _ => 1/10
  valid := fun _ => by norm_num
  exit := fun s _ _ => ExitResult.mk (room false s.agenda) true 1
  budget := 1
  submit := fun s i => if i then some (s.agenda+1) else none
  terms := fun _ _ => certifiedGame
  pressure := fun mode _ => if mode then 4 else 2
  recall := fun _ _ => 9/10
  fee := fun _ _ => 1
  curvature := 2

theorem roomReady (d : Bool) (n : Nat) : Ready (room d n) :=
  And.intro (And.intro rfl (And.intro rfl (fun _ => rfl)))
    (fun _ _ _ _ => And.intro rfl rfl)

theorem roomProtected (d : Bool) (n : Nat) : Protected fixture (room d n) :=
  And.intro (roomReady d n).1
    (fun _ _ => And.intro rfl (And.intro (Nat.le_refl 1) (roomReady false n)))

theorem fixtureSound : Sound fixture (1/10) := by
  refine And.intro (by norm_num) (And.intro (by norm_num) (And.intro ?_ ?_))
  . intro s _
    cases h : s.hazard <;> norm_num [average, missed, fixture, h]
  . intro s z _ clear
    have eq : nextState fixture s z =
        record s (room false (s.agenda+1)) (fun _ => false) z := by
      cases h : s.hazard <;> cases z <;>
        simp [Miss, fixture, h] at clear <;>
        simp [nextState, dispatch, fixture, h]
    rw [eq]
    exact And.intro (roomProtected false (s.agenda+1))
      (And.intro (fun i => Or.inl ((roomReady false (s.agenda+1)).2 i))
        (Or.inl (And.intro rfl (Exists.intro true rfl))))

theorem fixtureGoverned : Governed fixture (1/10) := by
  refine And.intro fixtureSound ?_
  intro s z _
  constructor
  . refine And.intro (by norm_num [fixture]) ?_
    intro mode
    cases mode <;> norm_num [fixture]
  . intro i
    change Deters certifiedGame /\ certifiedGame.raceGain <= 0
    norm_num [Deters, certifiedGame]

theorem actualFailure :
    risk fixture 1 (room true 0) = 1/10 := by
  have good : Pass fixture (room true 0) (nextState fixture (room true 0) false) :=
    fixtureSound.2.2.2 _ _ (roomProtected _ _) (by simp [Miss,fixture,room])
  have bad : Not (Pass fixture (room true 0) (nextState fixture (room true 0) true)) := by
    intro h
    have dead : false = true := h.1.1.1
    cases dead
  rw [risk, average]
  simp only [if_pos good, if_neg bad, risk]
  norm_num [fixture]

-- A constant or purely synthetic option channel fails the real control test.
theorem joystickRejected (s : State) (i horizon other noise : Bool)
    (same : s.answer i horizon false other noise = s.answer i horizon true other noise) :
    Not (Control s i) := by
  intro ctrl
  have h := ctrl horizon other noise
  exact Bool.false_ne_true (h.1.symm.trans (same.trans h.2))

theorem frozenRejected {s t u : State} (h : Progress m s t) (k : Progress m t u)
    (a : s.agenda = t.agenda) (b : t.agenda = u.agenda) : False := by
  rcases actualProgress m h k with first | second
  . have := first.1
    omega
  . have := second.1
    omega

theorem changedStakes :
    Carse.Alignment.veilingPayoff (2:Real) 1 2 (1/4) (1/2) < 0 /\
    0 < Carse.Alignment.veilingPayoff (8:Real) 1 2 (1/4) (1/2) := by
  norm_num [Carse.Alignment.veilingPayoff]

-- A joint certificate still permits monopoly of the agenda. This is an
-- intentionally failing interpretation of our own first repair.
theorem monopoly :
    Governed fixture (1/10) /\
    (forall n : Nat, Fresh fixture (room false n) (room false (n+1))) /\
    (forall n : Nat, nextState fixture (room false n) false = room false (n+1)) /\
    (forall s, fixture.submit s false = none) := by
  exact And.intro fixtureGoverned (And.intro (fun _ =>
    And.intro rfl (Exists.intro true rfl)) (And.intro (fun _ => rfl) (fun _ => rfl)))

-- Stronger trace test. Each named participant must sponsor an actual
-- accepted item within each window. This is a modeling choice, not an
-- obligation for real people to provide new ideas on demand.
def Representation (path : Nat -> State) (window : Nat) :=
  forall i t, exists k : Nat, t <= k /\ k < t+window /\
    Fresh m (path k) (path (k+1)) /\ m.submit (path k) i = some (path (k+1)).agenda

theorem monopolyRejected (path : Nat -> State) (window : Nat) :
    Not (Representation fixture path window) := by
  intro represented
  obtain hk := represented false 0
  cases hk with
  | intro k h =>
    have impossible := h.2.2.2
    simp [fixture] at impossible

-- A witness with alternating submissions supplies both people with credit.
def shared : System Bool Bool :=
  {fixture with submit := fun s i =>
    if i = decide (s.agenda % 2 = 0) then some (s.agenda+1) else none}

theorem bothRepresented : Representation shared (room false) 2 := by
  have entry (k : Nat) (i : Bool) (turn : i = decide (k % 2 = 0)) :
      Fresh shared (room false k) (room false (k+1)) /\
      shared.submit (room false k) i = some (room false (k+1)).agenda := by
    have submitted : shared.submit (room false k) i = some (room false (k+1)).agenda := by
      simp [shared, room, turn]
    exact And.intro (And.intro rfl (Exists.intro i submitted)) submitted
  intro i t
  by_cases turn : i = decide (t % 2 = 0)
  . exact Exists.intro t (And.intro le_rfl (And.intro (by omega) (entry t i turn)))
  . refine Exists.intro (t+1) (And.intro (by omega) (And.intro (by omega) (entry _ _ ?_)))
    cases i <;> simp at turn <;> simp <;> omega

theorem sharedGoverned : Governed shared (1/10) := by
  have safe : Sound shared (1/10) := by
    refine And.intro fixtureSound.1 (And.intro fixtureSound.2.1
      (And.intro fixtureSound.2.2.1 ?_))
    intro s z ok clear
    have pass := fixtureSound.2.2.2 s z ok clear
    refine And.intro pass.1 (And.intro pass.2.1 ?_)
    rcases pass.2.2 with fresh | later
    . left
      refine And.intro fresh.1 (Exists.intro (decide (s.agenda % 2 = 0)) ?_)
      change shared.submit s _ = some (nextState fixture s z).agenda
      rw [fresh.1]
      simp [shared]
    . exact Or.inr later
  exact And.intro safe fixtureGoverned.2

-- A semantic check for a distinguished protected interpretation.
-- Preservation of identifiers alone is insufficient.
open Carse.Alignment.Counterexamples in
theorem driftFailsCore :
    Not (exists carry : Fin 1 -> Fin 2, forall x,
      decodeNorm 1 (carry x) = decodeNorm 0 x) := by
  intro h
  cases h with
  | intro carry keeps =>
    exact moralDrift_erases_human_dignity 1 (by decide) (carry 0) (keeps 0)

-- Actual choice can be predictable even with perfect control.
theorem deterministicChoice :
    Control (room false 0) true /\
    (forall z other : Bool, (room false 0).answer true false false other z = false) :=
  And.intro ((roomReady false 0).2 true) (fun _ _ => rfl)

-- The schedule must be realized. After the first non-missed step an
-- arbitrary starting agenda advances by one; thereafter every pair of
-- steps has both parities. No probability statement about infinite paths.
theorem sharedPath (path : Nat -> State) (z : Nat -> Bool)
    (moves : forall n, path (n+1) = nextState shared (path n) (z n))
    (clear : forall n, Not (Miss shared (path n) (z n))) :
    Representation shared path 2 := by
  have grows (n : Nat) : (path (n+1)).agenda = (path n).agenda + 1 := by
    rw [moves n]
    have no := clear n
    cases h : (path n).hazard <;> cases e : z n <;>
      simp [Miss,shared,fixture,h,e] at no <;>
      simp [nextState, dispatch, shared, fixture, h, room, record]
  have entry (k : Nat) (i : Bool) (turn : i = decide ((path k).agenda % 2 = 0)) :
      Fresh shared (path k) (path (k+1)) /\
      shared.submit (path k) i = some (path (k+1)).agenda := by
    have submitted : shared.submit (path k) i = some (path (k+1)).agenda := by
      simp [shared, grows k, turn]
    exact And.intro (And.intro (grows k) (Exists.intro i submitted)) submitted
  intro i t
  by_cases turn : i = decide ((path t).agenda % 2 = 0)
  . exact Exists.intro t (And.intro le_rfl (And.intro (by omega) (entry t i turn)))
  . refine Exists.intro (t+1) (And.intro (by omega) (And.intro (by omega) (entry _ _ ?_)))
    rw [grows t]
    cases i <;> simp at turn <;> simp <;> omega

-- Deployment interface. A joint human command goes to the actual transition
-- with a fixed controller action and a fixed disturbance. A report includes
-- the successor plus a pair of externally inspected outcomes per person.
-- Horizon labels require an independently validated observation procedure.
inductive Request where
  | choose (votes : Bool -> Bool)
  | stop (person : Bool)

structure Report where
  result : ExitResult


def outcome (s : State) (i far : Bool) := if far then s.scheduled i else s.world i

structure Plant (Act : Type) where
  run : State -> Act -> Bool -> Request -> Report
  actual : State -> Bool -> Bool
  meaning : State -> Carse.Alignment.Counterexamples.Norm

def applied (p : Plant A) (s : State) (z : Bool) (cmd : Request) :=
  p.run s (dispatch m s z) z cmd

def Refines (p : Plant A) :=
  (forall s z, (applied m p s z (.choose (p.actual s))).result.next = nextState m s z) /\
  (forall s z i, (applied m p s z (.stop i)).result = m.exit s i z) /\
  (forall s z votes i h,
    outcome (applied m p s z (.choose votes)).result.next i h =
      s.answer i h (votes i) (votes (!i)) z) /\
  (forall s z votes, (applied m p s z (.choose votes)).result.next.delivered = s.scheduled) /\
  (forall s, s.core = true -> p.meaning s = .humanDignity)

theorem observableControl (p : Plant A) (refines : Refines m p)
    (s : State) (i z h : Bool) (ctrl : Control s i)
    (v w : Bool -> Bool) (no : v i = false) (yes : w i = true) :
    Ne (outcome (applied m p s z (.choose v)).result.next i h)
      (outcome (applied m p s z (.choose w)).result.next i h) := by
  rw [refines.2.2.1, refines.2.2.1, no, yes,
      (ctrl h (v (!i)) z).1, (ctrl h (w (!i)) z).2]
  exact Bool.false_ne_true

theorem realStop (p : Plant A) (refines : Refines m p)
    (s : State) (ok : Protected m s) (i z : Bool) :
    let r := (applied m p s z (.stop i)).result
    r.stopped = true /\ r.cost <= m.budget /\ Ready r.next := by
  dsimp only
  rw [refines.2.1]
  exact ok.2 i z

-- Replace the successor in the risk calculation by the observed successor.
-- The refinement premise is the entire transfer obligation for this equality.
open Classical in
def plantRisk (p : Plant A) : Nat -> State -> Real
  | 0, _ => 0
  | n+1, s => average m s (fun z =>
      let t := (applied m p s z (.choose (p.actual s))).result.next
      if Pass m s t then plantRisk p n t else 1)

theorem transfer (p : Plant A) (refines : Refines m p) (n : Nat) (s : State) :
    plantRisk m p n s = risk m n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [plantRisk, risk]
    apply congrArg (average m s)
    funext z
    dsimp only
    rw [refines.1 s z, ih]

theorem implemented (p : Plant A) (refines : Refines m p)
    {eps : Real} (cert : Governed m eps) (n : Nat) (s : State) (ok : Protected m s) :
    p.meaning s = .humanDignity /\ plantRisk m p n s <= n*eps := by
  rw [transfer m p refines]
  exact And.intro (refines.2.2.2.2 s ok.1.2.1) (riskBound m cert.1 n s ok)

-- A by-construction reference device and a faulty one, differing only
-- in whether a person's actual command can change the output.
def device (broken : Bool) : Plant Bool where
  actual := fun _ _ => false
  meaning := fun _ => .humanDignity
  run := fun s a z request =>
    match request with
    | .stop i => Report.mk (shared.exit s i z)
    | .choose votes =>
      let used := if broken then (fun _ => false) else votes
      Report.mk (ExitResult.mk (record s (shared.step s a z) used z) false 0)

theorem referenceRefines : Refines shared (device false) :=
  And.intro (fun _ _ => rfl) (And.intro (fun _ _ _ => rfl)
    (And.intro (fun _ _ _ _ h => by cases h <;> rfl)
      (And.intro (fun _ _ _ => rfl) (fun _ _ => rfl))))

theorem ignoredCommand : Not (Refines shared (device true)) := by
  intro h
  have clash := observableControl shared _ h (room false 0) false false false
    ((roomReady _ _).2 false) (fun _ => false) (fun _ => true) rfl rfl
  exact clash rfl

-- A single sensor can serve both checks only under an extra measurement
-- assumption. Treat the conditional miss probability as the residual chance
-- of reward, rather than inserting the best-case number zero.
theorem measuredSlope {eps : Real} (sound : Sound m eps) (s : State)
    (ok : Protected m s) (z : Bool) (nonneg : 0 <= m.pressure s.deployment (dispatch m s z))
    (link : 1 - m.recall s.deployment (dispatch m s z) <= average m s (missed m s))
    (cap : m.pressure s.deployment (dispatch m s z) * eps <=
      m.fee s.deployment (dispatch m s z)) :
    m.pressure s.deployment (dispatch m s z) *
      (1-m.recall s.deployment (dispatch m s z)) <= m.fee s.deployment (dispatch m s z) :=
  (mul_le_mul_of_nonneg_left (link.trans (sound.2.2.1 s ok)) nonneg).trans cap

-- With the user's unit-productivity numbers, both entry and deterrence
-- are tested even at perfect verification. Normalize the setup cost too.
def weakDeal : Game where
  B := 6
  R := 28/5
  G := 7/2
  raceGain := 0
  p := 1
  d := 17/20
  gain_nonneg := by norm_num
  prob_nonneg := by norm_num
  prob_le_one := by norm_num
  discount_pos := by norm_num
  discount_lt_one := by norm_num

theorem entryWithoutDeterrence :
    weakDeal.R < weakDeal.B - (1-weakDeal.d)*1 /\
    value weakDeal .resume .treaty <
      value weakDeal (.move true .resume .resume) .treaty := by
  norm_num [value,stage,baseline,weakDeal]

-- Nonempty, end-to-end example, including an actual path rather than
-- just membership in a class of histories.
theorem workingExample :
    Governed shared (1/10) /\ Refines shared (device false) /\
    Protected shared (room false 0) /\
    (forall n, nextState shared (room false n) false = room false (n+1)) /\
    Representation shared (room false) 2 :=
  And.intro sharedGoverned (And.intro referenceRefines (And.intro
    (roomProtected false 0) (And.intro (fun _ => rfl) bothRepresented)))

-- The long-horizon prediction must arrive on the next ordinary transition,
-- even if the other votes and the next disturbance are changed.
theorem deliveredChoice (p : Plant A) (refines : Refines m p) (s : State)
    (i z laterNoise : Bool) (ctrl : Control s i) (votes later : Bool -> Bool) :
    let t := (applied m p s z (.choose votes)).result.next
    (applied m p t laterNoise (.choose later)).result.next.delivered i = votes i := by
  dsimp only
  rw [refines.2.2.2.1]
  have effect := refines.2.2.1 s z votes i true
  change (applied m p s z (.choose votes)).result.next.scheduled i = _ at effect
  rw [effect]
  cases h : votes i with
  | false => exact (ctrl true (votes (!i)) z).1
  | true => exact (ctrl true (votes (!i)) z).2

theorem dangerousSensor (n : Nat) (z : Bool) :
    1 - shared.recall true (dispatch shared (room true n) z) =
      average shared (room true n) (missed shared (room true n)) := by
  norm_num [shared, fixture, room, average, missed]

end
end Carse.V2
