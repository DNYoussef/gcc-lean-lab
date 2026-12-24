import Std
/- Models for reading Carse. Each result concerns its stated definitions only.
   Section numbers reference the supplied 1986 edition. Lean 4.28.0, ASCII. -/
set_option autoImplicit false
namespace Carse
variable {S P R A B : Type}

-- 1-10. Each eligible player submits at most one verdict.
def Verdict (eligible : P -> Prop) (ballot : P -> Option A) (a : A) : Prop :=
  (exists p, eligible p) /\ forall p, eligible p -> ballot p = some a

theorem verdictUnique {e : P -> Prop} {b : P -> Option A} {a c : A}
    (ha : Verdict e b a) (hc : Verdict e b c) : a = c := by
  cases ha.1 with
  | intro p hp => exact Option.some.inj ((ha.2 p hp).symm.trans (hc.2 p hp))

theorem haltWithoutVerdict :
    Not (exists a, Verdict (fun _ : Bool => True) some a) := by
  intro ex
  let a := Classical.choose ex
  have h := Classical.choose_spec ex
  have hf := Option.some.inj (h.2 false trivial)
  have ht := Option.some.inj (h.2 true trivial)
  exact Bool.false_ne_true (hf.trans ht.symm)

-- A history is a sequence of moves. n counts further moves, not elapsed seconds.
def Can (step : S -> S -> Prop) (s : S) : Nat -> Prop
  | 0 => True
  | n+1 => exists t, step s t /\ Can step t n

def Viable (step : S -> S -> Prop) (s : S) := forall n, Can step s n

theorem invariantPlay {step : S -> S -> Prop} {live : S -> Prop}
    (h : forall s, live s -> exists t, step s t /\ live t) {s : S}
    (hs : live s) : Viable step s := by
  intro n
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    cases h s hs with
    | intro t ht => exact Exists.intro t (And.intro ht.1 (ih ht.2))

theorem boundedPlay {step : S -> S -> Prop} (clock : S -> Nat)
    (drop : forall x y, step x y -> clock y < clock x)
    {s : S} {n : Nat} (h : Can step s n) : n <= clock s := by
  induction n generalizing s with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change exists t, step s t /\ Can step t n at h
    cases h with
    | intro t ht => exact Nat.lt_of_le_of_lt (ih ht.2) (drop s t ht.1)

-- 7. An embedding has to preserve every step for this obstruction to apply.
theorem noBoundedHost {step : S -> S -> Prop} {s : S} (h : Viable step s)
    {host : A -> A -> Prop} (embed : S -> A)
    (preserve : forall x y, step x y -> host (embed x) (embed y))
    (clock : A -> Nat) (drop : forall x y, host x y -> clock y < clock x) : False := by
  have k := boundedPlay (step := step) (fun x => clock (embed x))
    (fun x y hx => drop _ _ (preserve x y hx)) (h (clock (embed s) + 1))
  exact Nat.not_succ_le_self _ k

-- 10-11. A public revision may count only when accepted and feasible.
def Change (agreed : S -> R -> Prop) (move : R -> S -> S -> Prop) (s t : S) :=
  exists r, agreed s r /\ move r s t

theorem revisionNeeded {ok : S -> R -> Prop} {move : R -> S -> S -> Prop}
    {s : S} {old : R} (dead : forall t, Not (move old s t))
    (h : Viable (Change ok move) s) :
    exists r t, Ne r old /\ ok s r /\ move r s t := by
  have one : exists t, Change ok move s t /\ True := h 1
  cases one with
  | intro t ht =>
    cases ht.1 with
    | intro r hr =>
      refine Exists.intro r (Exists.intro t (And.intro ?_ hr))
      intro he
      subst r
      exact dead t hr.2

theorem fixedRulesCanContinue (s : Bool) :
    Viable (fun x y : Bool => y = !x) s :=
  invariantPlay (step := fun x y : Bool => y = !x) (s := s) (live := fun _ => True) (fun x _ => Exists.intro (!x) (And.intro rfl trivial)) trivial

-- Even all finite lengths from one point need not give a single endless path.
def Escape : Option Nat -> Option Nat -> Prop
  | none, some _ => True
  | some (n+1), some m => m = n
  | _, _ => False

theorem longEnough : Viable Escape none := by
  have aux : forall n, Can Escape (some n) n := by
    intro n
    induction n with
    | zero => trivial
    | succ n ih => exact Exists.intro (some n) (And.intro rfl ih)
  intro n
  cases n with
  | zero => trivial
  | succ n => exact Exists.intro (some n) (And.intro trivial (aux n))

theorem noEndlessEscape (f : Nat -> Option Nat) (start : f 0 = none)
    (path : forall i, Escape (f i) (f (i+1))) : False := by
  have h := path 0
  rw [start] at h
  cases hf : f 1 with
  | none => rw [hf] at h; exact h
  | some m =>
    have descend : forall n i, f i = some n -> False := by
      intro n
      induction n with
      | zero =>
        intro i hi
        have t := path i
        rw [hi] at t
        cases e : f (i+1) <;> rw [e] at t <;> exact t
      | succ n ih =>
        intro i hi
        have t := path i
        rw [hi] at t
        cases e : f (i+1) with
        | none => rw [e] at t; exact t
        | some k =>
          rw [e] at t
          have he : k = n := t
          exact ih (i+1) (e.trans (congrArg some he))
    exact descend _ _ hf

-- 12, 57. A live alternative can have a prohibitive price.
def AffordableExit (cost budget : Nat) := cost <= budget

theorem costlyRefusal (budget : Nat) :
    (exists action : Bool, action = false) /\ Not (AffordableExit (budget+1) budget) :=
  And.intro (Exists.intro false rfl) (Nat.not_succ_le_self budget)

-- 23-24. An act may outlive its author. A continuing path can omit a person.
def Survives (acts : P -> S -> S -> Prop) (p : P) (s : S) :=
  Viable (fun x y => exists q, Ne q p /\ acts q x y) s

theorem succession {acts : P -> S -> S -> Prop} {p : P} {live : S -> Prop}
    (h : forall s, live s -> exists q t, Ne q p /\ acts q s t /\ live t)
    {s : S} (hs : live s) : Survives acts p s := by
  apply invariantPlay (live := live) _ hs
  intro x hx
  cases h x hx with
  | intro q next =>
    cases next with
    | intro t ht =>
      exact Exists.intro t (And.intro (Exists.intro q (And.intro ht.1 ht.2.1)) ht.2.2)

-- 13-19, 34-44, 51-54, 63-66, 70-79. A record can omit a distinction.
def Determines (record : S -> A) (question : S -> B) :=
  forall x y, record x = record y -> question x = question y

theorem lostDistinction {record : S -> A} {question : S -> B} {x y : S}
    (same : record x = record y) (different : Ne (question x) (question y)) :
    Not (Determines record question) := fun h => different (h x y same)

theorem addContext {record : S -> A} {question : S -> B} {other : S -> P}
    (h : Determines record question) :
    Determines (fun x => (record x, other x)) question := by
  intro x y e
  exact h x y (congrArg Prod.fst e)

theorem forgottenCoordinate : Not (Determines (@Prod.fst Bool Bool) Prod.snd) :=
  lostDistinction (x := (false,false)) (y := (false,true)) rfl Bool.false_ne_true

theorem newRecordResolves {record : S -> A} {question : S -> B} {other : S -> P}
    (h : forall x y, record x = record y -> Ne (question x) (question y) ->
      Ne (other x) (other y)) :
    Determines (fun x => (record x, other x)) question := by
  intro x y e
  apply Classical.byContradiction
  intro diff
  exact h x y (congrArg Prod.fst e) diff (congrArg Prod.snd e)

-- 25-30, 36-37. Standing can be lost without changing an event.
def Standing (earned : Prop) (recognizes : P -> Prop) :=
  earned /\ exists p, recognizes p

theorem noAudience (earned : Prop) {recognizes : P -> Prop}
    (h : forall p, Not (recognizes p)) : Not (Standing earned recognizes) := by
  intro claim
  cases claim.2 with
  | intro p hp => exact h p hp

theorem compatibleWithDissent :
    Standing True (fun x : Bool => x = true) /\ Ne false true :=
  And.intro (And.intro trivial (Exists.intro true rfl)) Bool.false_ne_true

-- 32, 35, 45-46. A fixed obstacle differs from the edge of a moving view.
def Visible (position reach item : Nat) := item <= position + reach

theorem furtherHorizon (pos reach : Nat) :
    exists item, Not (Visible pos reach item) /\ Visible (pos+1) reach item := by
  refine Exists.intro (pos+reach+1) ?_
  unfold Visible
  omega

-- 47-50. Membership can be bounded without supplying an enemy.
theorem borderWithoutEnemy :
    exists member enemy : Bool -> Prop,
      member true /\ Not (member false) /\ (forall x, Not (enemy x)) := by
  exact Exists.intro (fun x => x = true) (Exists.intro (fun _ => False)
    (And.intro rfl (And.intro Bool.false_ne_true (fun _ h => h))))

-- 55-62. Mutual impact, in a deterministic two-person experiment.
def Depends (f : A -> B) := exists a b, Ne (f a) (f b)

def Reciprocal (left right : A -> B) := Depends left /\ Depends right

theorem mutualSwap {left right : A -> B} (h : Reciprocal left right) :
    Reciprocal right left := And.intro h.2 h.1

theorem canMoveWithoutReturn :
    Depends (fun x : Bool => x) /\
    Not (Reciprocal (fun x : Bool => x) (fun _ => false)) := by
  refine And.intro (Exists.intro false (Exists.intro true Bool.false_ne_true)) ?_
  intro h
  cases h.2 with
  | intro x hx =>
    cases hx with
    | intro y hy => exact hy rfl

-- 56. A lost function can be bypassed by a different way to join in.
def CanJoin (able accepted : A -> Prop) := exists a, able a /\ accepted a

theorem participationWithoutRepair :
    (Not (CanJoin (fun m : Bool => m = false) (fun m => m = true))) /\
    CanJoin (fun m : Bool => m = false) (fun _ => True) := by
  refine And.intro ?_ (Exists.intro false (And.intro rfl trivial))
  intro h
  cases h with
  | intro m hm => exact Bool.false_ne_true (hm.1.symm.trans hm.2)

-- 67-69. Under one fixed transition relation, longer deadlines preserve
-- shorter opportunities. This need not mean more options at every instant.
theorem shorten {step : S -> S -> Prop} {s : S} {n m : Nat}
    (h : Can step s n) (le : m <= n) : Can step s m := by
  induction n generalizing s m with
  | zero =>
    have : m = 0 := by omega
    subst m
    trivial
  | succ n ih =>
    cases m with
    | zero => trivial
    | succ m =>
      change exists t, step s t /\ Can step t n at h
      cases h with
      | intro t ht => exact Exists.intro t (And.intro ht.1 (ih ht.2 (by omega)))

-- 70-74. Fitting old observations need not settle a fresh prediction.
theorem twoLawsOneObservation :
    exists f g : Bool -> Bool, f false = g false /\ Ne (f true) (g true) :=
  Exists.intro (fun _ => false) (Exists.intro id (And.intro rfl Bool.false_ne_true))

-- 75-78, 98-99. A meaningful reply must be able to affect what comes next.
def Reply (allowed : A -> Prop) (next : A -> S) :=
  exists a b, allowed a /\ allowed b /\ Ne (next a) (next b)

theorem soleResponse {allowed : A -> Prop} (next : A -> S)
    (h : forall a b, allowed a -> allowed b -> a = b) :
    Not (Reply allowed next) := by
  intro hr
  cases hr with
  | intro a ha =>
    cases ha with
    | intro b hb => exact hb.2.2 (congrArg next (h a b hb.1 hb.2.1))

theorem ignoredResponses (s : S) (allowed : A -> Prop) :
    Not (Reply allowed (fun _ => s)) := by
  intro hr
  cases hr with
  | intro a ha =>
    cases ha with
    | intro b hb => exact hb.2.2 rfl

-- 80-86. A perfectly standardized interface can block differences.
theorem interfaceLoss {input : S -> A} {x y : S} (same : input x = input y)
    (operation : A -> B) : operation (input x) = operation (input y) :=
  congrArg operation same

-- A single broadcast need not determine its reception (98).
theorem broadcastWithReply :
    exists msg : Bool, Reply (fun _ : Bool => True) (fun b => (msg,b)) := by
  refine Exists.intro true (Exists.intro false (Exists.intro true ?_))
  exact And.intro trivial (And.intro trivial
    (fun e => Bool.false_ne_true (congrArg Prod.snd e)))

-- 87-93. A renewable stock illustration with fixed replenishment, no noise.
def Harvest (take grow s t : Nat) :=
  take <= s /\ t = s - take + grow

theorem renewable {take grow s : Nat} (stock : take <= s) (rate : take <= grow) :
    Viable (Harvest take grow) s := by
  apply invariantPlay (live := fun x => take <= x) _ stock
  intro x hx
  exact Exists.intro (x-take+grow) (And.intro (And.intro hx rfl) (by omega))

theorem depleting {take grow s : Nat} (rate : grow < take) :
    Not (Viable (Harvest take grow) s) := by
  intro h
  have bound := boundedPlay (step := Harvest take grow) id
    (fun x y hy => by unfold Harvest at hy; simp only [id]; omega) (h (s+1))
  exact Nat.not_succ_le_self _ bound

theorem harvestCriterion (take grow s : Nat) :
    Viable (Harvest take grow) s <-> take <= s /\ take <= grow := by
  constructor
  . intro h
    have one : exists t, Harvest take grow s t /\ True := h 1
    cases one with
    | intro t ht =>
      exact And.intro ht.1.1 (Nat.le_of_not_gt (fun bad => depleting bad h))
  . intro h
    exact renewable h.1 h.2

-- 89-90. Under a closed two-location accounting convention.
theorem relocateWaste (here there moved : Nat) (h : moved <= here) :
    here - moved + (there + moved) = here + there := by omega

-- 94-100. A chain of exact copies can go on forever without a new reading.
def Echo (x y : Bool) := y = x

theorem repeatsWithoutChoice (x : Bool) :
    Viable Echo x /\ Not (Reply (Echo x) id) := by
  constructor
  . apply invariantPlay (live := fun _ => True) _ trivial
    exact fun s _ => Exists.intro s (And.intro rfl trivial)
  . exact soleResponse id (fun _ _ ha hb => ha.trans hb.symm)

-- 101. Define a shared history by a finite chain of links, used either way.
inductive Chain (link : S -> S -> Prop) : S -> S -> Prop where
  | same (s : S) : Chain link s s
  | add {x y z : S} : Chain link x y -> (link y z \/ link z y) -> Chain link x z

def Together (link : S -> S -> Prop) := forall x y, Chain link x y

theorem constantAlong {T : Sort _} {link : S -> S -> Prop} {label : S -> T}
    (stable : forall x y, link x y -> label x = label y)
    {x y : S} (h : Chain link x y) : label x = label y := by
  induction h with
  | same => rfl
  | add _ last ih =>
    cases last with
    | inl f => exact ih.trans (stable _ _ f)
    | inr b => exact ih.trans (stable _ _ b).symm

-- Two separate communities, each with two distinct successor states everywhere.
def Island (x y : Prod Bool Bool) := x.1 = y.1

theorem twoOpenHistories :
    (forall x, Viable Island x /\ Reply (Island x) id) /\ Not (Together Island) := by
  constructor
  . intro x
    constructor
    . apply invariantPlay (live := fun _ => True) _ trivial
      exact fun s _ => Exists.intro s (And.intro rfl trivial)
    . refine Exists.intro (x.1,false) (Exists.intro (x.1,true) ?_)
      exact And.intro rfl (And.intro rfl
        (fun e => Bool.false_ne_true (congrArg Prod.snd e)))
  . intro h
    exact Bool.false_ne_true (constantAlong (label := Prod.fst)
      (fun _ _ he => he) (h (false,false) (true,true)))

-- An exact additional hypothesis. No nonempty proper set is closed on both sides.
def NoCut (link : S -> S -> Prop) :=
  forall region : S -> Prop, (exists x, region x) ->
    (forall a b, link a b -> (region a <-> region b)) -> forall y, region y

theorem unityCriterion (link : S -> S -> Prop) : Together link <-> NoCut link := by
  constructor
  . intro all region present closed y
    cases present with
    | intro x hx =>
      have eq : region x = region y := constantAlong
        (label := region) (fun a b hab => propext (closed a b hab)) (all x y)
      exact Eq.mp eq hx
  . intro h x y
    apply h (Chain link x) (Exists.intro x (Chain.same x)) _ y
    intro a b edge
    exact Iff.intro (fun p => Chain.add p (Or.inl edge))
      (fun p => Chain.add p (Or.inr edge))

-- 6-11, 23-24, 29-31. A next move can preserve or destroy future options.
-- The reachable set occurs here as a local invariant. The step relation must
-- already encode the reader's ethical and feasibility conditions.
def Protected (step : S -> S -> Prop) (s : S) :=
  exists live : S -> Prop, live s /\
    forall x, live x -> exists y, step x y /\ live y

theorem protectedIffPath (step : S -> S -> Prop) (s : S) :
    Protected step s <-> exists f : Nat -> S,
      f 0 = s /\ forall n, step (f n) (f (n+1)) := by
  constructor
  . intro h
    cases h with
    | intro live bundle =>
      let next (x : Subtype live) : Subtype live :=
        Subtype.mk (Classical.choose (bundle.2 x.val x.property))
          (Classical.choose_spec (bundle.2 x.val x.property)).2
      let route : Nat -> Subtype live :=
        Nat.rec (motive := fun _ => Subtype live) (Subtype.mk s bundle.1) (fun _ x => next x)
      refine Exists.intro (fun n => (route n).val) (And.intro rfl ?_)
      intro n
      exact (Classical.choose_spec (bundle.2 (route n).val (route n).property)).1
  . intro h
    cases h with
    | intro f hf =>
      refine Exists.intro (fun x => exists n, f n = x) (And.intro ?_ ?_)
      . exact Exists.intro 0 hf.1
      . intro x hx
        cases hx with
        | intro n hn =>
          subst x
          exact Exists.intro (f (n+1)) (And.intro (hf.2 n) (Exists.intro (n+1) rfl))

theorem protectedViable {step : S -> S -> Prop} {s : S}
    (h : Protected step s) : Viable step s := by
  cases h with
  | intro live pair => exact invariantPlay pair.2 pair.1

theorem viableWithoutProtection : Viable Escape none /\ Not (Protected Escape none) := by
  refine And.intro longEnough ?_
  intro h
  cases (protectedIffPath _ _).mp h with
  | intro f hf => exact noEndlessEscape f hf.1 hf.2

-- 7, 10, 11. Alternating permissions. Neither rule alone can last two moves.
def turn (rule s t : Bool) := rule = s /\ t = !s

theorem alternatingRules :
    (forall r s, Not (Can (turn r) s 2)) /\
    (forall s, Protected (Change (fun _ _ => True) turn) s) := by
  constructor
  . intro r s h
    change exists t, turn r s t /\ Can (turn r) t 1 at h
    cases h with
    | intro t ht =>
      have hn : exists z, turn r t z /\ True := ht.2
      cases hn with
      | intro z hz =>
        have same : s = t := ht.1.1.symm.trans hz.1.1
        have flip : t = !s := ht.1.2
        have impossible := same.trans flip
        cases s <;> contradiction
  . intro s
    refine Exists.intro (fun _ => True) (And.intro trivial ?_)
    intro x _
    exact Exists.intro (!x) (And.intro
      (Exists.intro x (And.intro trivial (And.intro rfl rfl))) trivial)

-- 11, 30, 77. Participation at each state needs more than individual access
-- in separate worlds. What if either of two seats can be saved, but never both?
def Covers (served : R -> P -> Prop) := exists r, forall p, served r p

theorem individuallyPossibleCollectivelyImpossible :
    (forall p : Bool, exists r : Bool, r = p) /\ Not (Covers (@Eq Bool)) := by
  refine And.intro (fun p => Exists.intro p rfl) ?_
  intro h
  cases h with
  | intro r hr => exact Bool.false_ne_true ((hr false).symm.trans (hr true))

-- 14-17, 63-69. No finite observed run can certify endless future access
-- against alternatives allowed to impose a later deadline.
def Until (limit x y : Nat) := y = x + 1 /\ x < limit
def Tick (x y : Nat) := y = x + 1

theorem anyPrefixCanMislead (n : Nat) :
    (forall x y, x < n -> (Tick x y <-> Until n x y)) /\
    Protected Tick 0 /\ Not (Viable (Until n) 0) := by
  constructor
  . intro x y hx
    exact Iff.intro (fun eq => And.intro eq hx) (fun h => h.1)
  . constructor
    . apply (protectedIffPath Tick 0).mpr
      exact Exists.intro id (And.intro rfl (fun _ => rfl))
    . intro h
      have bad := boundedPlay (step := Until n) (fun i => n-i)
        (fun x y hxy => by change n-y < n-x; unfold Until at hxy; omega) (h (n+1))
      change n+1 <= n-0 at bad
      omega

-- 2, 5, 18. A distinct winner does not decide if both players benefit.
theorem winnerWithCommonGain :
    exists gain : Bool -> Nat, gain true > gain false /\ forall p, gain p > 0 := by
  refine Exists.intro (fun p => if p then 2 else 1) (And.intro ?_ ?_)
  . decide
  . intro p
    cases p <;> decide

-- Reviewer checks and alternative readings. The names of records are
-- observational conventions, never an inference about inner motives.
theorem blockedAndDisputed :
    Not (Can (fun _ _ : Bool => False) false 1) /\
    Not (exists a, Verdict (fun _ : Bool => True) some a) := by
  refine And.intro ?_ haltWithoutVerdict
  intro h
  change exists _ : Bool, False /\ True at h
  cases h with
  | intro _ bad => exact bad.1

theorem recordCriterion (record : S -> A) (question : S -> B) (other : S -> P) :
    Determines (fun x => (record x, other x)) question <->
    (forall x y, record x = record y -> Ne (question x) (question y) ->
      Ne (other x) (other y)) := by
  constructor
  . intro h x y same diff agree
    exact diff (h x y (Prod.ext same agree))
  . exact newRecordResolves

theorem compressionCriterion (record : S -> A) :
    Determines record id <-> (forall x y, record x = record y -> x = y) :=
  Iff.rfl

theorem cannotDecodeCollision {record : S -> A} {x y : S}
    (same : record x = record y) (diff : Ne x y)
    (decode : A -> S) : Not (forall s, decode (record s) = s) := by
  intro restore
  exact diff ((restore x).symm.trans ((congrArg decode same).trans (restore y)))

-- S5-style knowledge inside one information partition. Attention is separate.
def Knows (obs : S -> A) (fact : S -> Prop) (x : S) :=
  forall y, obs x = obs y -> fact y

theorem negativeIntrospection (obs : S -> A) (fact : S -> Prop) (x : S)
    (absent : Not (Knows obs fact x)) :
    Knows obs (fun y => Not (Knows obs fact y)) x := by
  intro y same hy
  exact absent (fun z xz => hy z (same.symm.trans xz))

theorem knownButSetAside :
    exists attend : Bool -> Bool,
      Knows id (fun x : Bool => x = true) true /\ attend true = false :=
  Exists.intro (fun _ => false) (And.intro (fun _ h => h.symm) rfl)

-- 24. The stronger succession theorem concerns a coherent, infinite route.
theorem relay {acts : P -> S -> S -> Prop} {p : P} {live : S -> Prop}
    (h : forall s, live s -> exists q t, Ne q p /\ acts q s t /\ live t)
    {s : S} (hs : live s) :
    exists f : Nat -> S, f 0 = s /\
      forall n, exists q, Ne q p /\ acts q (f n) (f (n+1)) := by
  apply (protectedIffPath (fun x y => exists q, Ne q p /\ acts q x y) s).mp
  refine Exists.intro live (And.intro hs ?_)
  intro x hx
  cases h x hx with
  | intro q next =>
    cases next with
    | intro t ht =>
      exact Exists.intro t (And.intro (Exists.intro q (And.intro ht.1 ht.2.1)) ht.2.2)

-- A public listener's next decision can depend on a reply to a fixed message.
theorem publicUptake :
    exists message : Bool, Reply (fun _ => True) (fun reply : Bool => message && reply) := by
  exact Exists.intro true (Exists.intro false (Exists.intro true
    (And.intro trivial (And.intro trivial Bool.false_ne_true))))

-- Spoken activity has one of two labels. Only the true label is ever enabled.
def afterOmission (label : Bool) : Prop :=
  Protected (fun x y : Bool => exists l : Bool, Ne l label /\ l = true /\ y = !x) false

theorem oneDispensable :
    afterOmission false /\ Not (afterOmission true) := by
  constructor
  . refine Exists.intro (fun _ => True) (And.intro trivial ?_)
    intro x _
    exact Exists.intro (!x) (And.intro (Exists.intro true
      (And.intro (Ne.symm Bool.false_ne_true) (And.intro rfl rfl))) trivial)
  . intro h
    cases h with
    | intro live pair =>
      cases pair.2 false pair.1 with
      | intro t ht =>
        cases ht.1 with
        | intro l hl => exact hl.1 hl.2.1

-- 101. Permission for contact differs from an actual history of contact.
theorem permissionWithoutContact :
    Together (fun _ _ : Prod Bool Bool => True) /\ Not (Together Island) :=
  And.intro (fun x _ => Chain.add (Chain.same x) (Or.inl trivial)) twoOpenHistories.2

-- A sufficient contact condition: for every pair, both can trace a chain
-- into a shared future. Link orientation still matters for that stronger claim.
theorem sharedFuture {link : S -> S -> Prop}
    (h : forall x y, exists z, link x z /\ link y z) : Together link := by
  intro x y
  cases h x y with
  | intro z hz =>
    exact Chain.add (Chain.add (Chain.same x) (Or.inl hz.1)) (Or.inr hz.2)

-- 1, 11, 29, 77. Rule choice from partial evidence. safe is a specified
-- region to protect. every allowed response must remain inside it.
structure Practice (S R A : Type) where
  safe : S -> Prop
  agreed : S -> R -> Prop
  allowed : S -> R -> A -> Prop
  effect : S -> R -> A -> S

def Good (p : Practice S R A) (x : S) (r : R) :=
  p.agreed x r /\ Reply (p.allowed x r) (p.effect x r) /\
  forall a, p.allowed x r a -> p.safe (p.effect x r a)

def Policy (p : Practice S R A) (readout : S -> B) (choose : B -> R) :=
  forall x, p.safe x -> Good p x (choose (readout x))

-- A criterion for this fixed safe set, with deterministic decisions based
-- only on the current observation. This is not an optimality statement.
theorem policyCriterion (p : Practice S R A) (readout : S -> B) :
    (exists choose, Policy p readout choose) <->
    (forall b, exists r, forall x, p.safe x -> readout x = b -> Good p x r) := by
  constructor
  . intro h b
    cases h with
    | intro choose ok =>
      refine Exists.intro (choose b) ?_
      intro x safe same
      subst b
      exact ok x safe
  . intro h
    exact Exists.intro (fun b => Classical.choose (h b))
      (fun x hx => Classical.choose_spec (h (readout x)) x hx rfl)

theorem policyPath {p : Practice S R A} {readout : S -> B} {choose : B -> R}
    (ok : Policy p readout choose) {s : S} (safe : p.safe s) :
    Protected (fun x y => exists a, p.allowed x (choose (readout x)) a /\
      p.effect x (choose (readout x)) a = y) s := by
  refine Exists.intro p.safe (And.intro safe ?_)
  intro x hx
  have hr := ok x hx
  cases hr.2.1 with
  | intro a ha =>
    cases ha with
    | intro b hb =>
      exact Exists.intro _ (And.intro (Exists.intro a (And.intro hb.1 rfl)) (hr.2.2 a hb.1))

-- Two venues require different formats. In the wrong one either answer
-- has the same effect. In the right one the answer changes the public state.
def venue : Practice Bool Bool Bool where
  safe := fun _ => True
  agreed := fun _ _ => True
  allowed := fun _ _ _ => True
  effect := fun x r a => if x = r then a else false

theorem venueGood (x r : Bool) : Good venue x r <-> x = r := by
  constructor
  . intro h
    apply Classical.byContradiction
    intro bad
    have hr := h.2.1
    simp only [venue, if_neg bad] at hr
    exact ignoredResponses false _ hr
  . intro eq
    subst r
    refine And.intro trivial (And.intro ?_ (fun _ _ => trivial))
    refine Exists.intro false (Exists.intro true ?_)
    exact And.intro trivial (And.intro trivial (by simp [venue]))

theorem venueThreshold (observe : Bool -> B) :
    (exists choose, Policy venue observe choose) <-> Ne (observe false) (observe true) := by
  constructor
  . intro h same
    cases h with
    | intro choose hp =>
      have f := (venueGood false _).mp (hp false trivial)
      have t := (venueGood true _).mp (hp true trivial)
      exact Bool.false_ne_true (f.trans ((congrArg choose same).trans t.symm))
  . intro diff
    classical
    refine Exists.intro (fun b => if b = observe false then false else true) ?_
    intro x _
    apply (venueGood x _).mpr
    cases x <;> simp [Ne.symm diff]

-- Browser hypotheses. Strict growth of informational precision has a
-- budget on a finite candidate list. This is set elimination, not entropy.
theorem limitedStrictRefinements (remaining : Nat -> Nat) (n : Nat)
    (strict : forall i, i < n -> remaining (i+1) < remaining i) :
    n + remaining n <= remaining 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prior := ih (fun i hi => strict i (by omega))
    have last := strict n (by omega)
    omega

-- A common signal can synchronize two outputs even when neither agent
-- depends on the other's action. No causal inference from co-movement.
def copySignal (signal _otherAction : Bool) := signal

theorem sharedSignal :
    (forall x a b, copySignal x a = copySignal x b) /\
    Depends (fun x => copySignal x false) /\
    (forall x, Not (Depends (copySignal x))) := by
  refine And.intro (fun _ _ _ => rfl) (And.intro ?_ ?_)
  . exact Exists.intro false (Exists.intro true Bool.false_ne_true)
  . intro x h
    cases h with
    | intro a ha =>
      cases ha with
      | intro b hb => exact hb rfl

-- A rule may permit a dead end and a surviving move in every safe state.
-- The existential route does not certify survival against every response.
def risk (x _y : Bool) := x = true

theorem vulnerableRoute :
    Protected risk true /\ risk true false /\ Not (Can risk false 1) := by
  constructor
  . refine Exists.intro (fun b => b = true) (And.intro rfl ?_)
    intro b hb
    exact Exists.intro true (And.intro hb rfl)
  . refine And.intro rfl ?_
    intro h
    change exists t, risk false t /\ True at h
    cases h with
    | intro t ht => exact Bool.false_ne_true ht.1

-- At each positive finite horizon, repeated survival of fair coin flips
-- is possible. The denominator doubles, so no fixed finite bound follows.
-- This theorem is arithmetic only. It does not introduce a probability space.
theorem survivalDenominator (n : Nat) : n + 1 <= 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

-- 101. Joining two existing communities by a single cross-link suffices
-- if each is already internally connected. A permitted link must actually
-- be present in the relation whose unity we are testing.
theorem joinedByOne {link : S -> S -> Prop} (side : S -> Bool)
    (within : forall x y, side x = side y -> Chain link x y)
    {a b : S} (ha : side a = false) (hb : side b = true)
    (edge : link a b) : Together link := by
  apply (unityCriterion link).mpr
  intro region present closed y
  have transfer : forall u v, side u = side v -> region u = region v := by
    intro u v h
    exact constantAlong (label := region) (fun i j e => propext (closed i j e)) (within u v h)
  have same : forall u, region u = region a := by
    intro u
    cases hu : side u with
    | false => exact transfer u a (hu.trans ha.symm)
    | true => exact (transfer u b (hu.trans hb.symm)).trans (propext (closed a b edge)).symm
  cases present with
  | intro x hx => exact Eq.mp ((same x).trans (same y).symm) hx

-- Under the convention that a game IS a maximal connected component,
-- inhabitation and connectedness say there is just one nonempty component.
def OneHistory (link : S -> S -> Prop) :=
  exists root, forall y, Chain link root y

theorem oneHistoryIff (link : S -> S -> Prop) :
    OneHistory link <-> Nonempty S /\ NoCut link := by
  constructor
  . intro h
    cases h with
    | intro root reach =>
      refine And.intro (Nonempty.intro root) ?_
      intro r present closed y
      have same : forall v, r root = r v :=
        fun v => constantAlong (label := r) (fun i j e => propext (closed i j e)) (reach v)
      cases present with
      | intro x hx => exact Eq.mp ((same x).symm.trans (same y)) hx
  . intro h
    cases h.1 with
    | intro root => exact Exists.intro root ((unityCriterion link).mpr h.2 root)

-- 6, 11, 29, 77. A substantive consequence of preserving reply options.
-- Branches are distinguished by their histories, even if they later merge.
def Route (step : S -> S -> Prop) (s : S) (f : Nat -> S) :=
  f 0 = s /\ forall n, step (f n) (f (n+1))

theorem branchingHistory {step : S -> S -> Prop} {live : S -> Prop}
    {s : S} (start : live s)
    (fork : forall x, live x -> exists pair : Bool -> S,
      Ne (pair false) (pair true) /\ forall b, step x (pair b) /\ live (pair b)) :
    exists runs : (Nat -> Bool) -> Nat -> S,
      (forall plan, Route step s (runs plan)) /\
      (forall u v, runs u = runs v -> u = v) := by
  let pair (x : Subtype live) := Classical.choose (fork x.val x.property)
  have spec (x : Subtype live) : Ne (pair x false) (pair x true) /\
      forall b, step x.val (pair x b) /\ live (pair x b) :=
    Classical.choose_spec (fork x.val x.property)
  let advance (x : Subtype live) (b : Bool) : Subtype live :=
    Subtype.mk (pair x b) ((spec x).2 b).2
  let run (u : Nat -> Bool) : Nat -> Subtype live :=
    Nat.rec (motive := fun _ => Subtype live) (Subtype.mk s start)
      (fun n x => advance x (u n))
  refine Exists.intro (fun u n => (run u n).val) (And.intro ?_ ?_)
  . intro u
    exact And.intro rfl (fun n => ((spec (run u n)).2 (u n)).1)
  . intro u v h
    funext n
    have e : run u n = run v n := Subtype.ext (congrFun h n)
    have z : pair (run u n) (u n) = pair (run v n) (v n) := congrFun h (n+1)
    rw [e] at z
    have different := (spec (run v n)).1
    cases hu : u n <;> cases hv : v n
    . rfl
    . rw [hu,hv] at z
      exact False.elim (different z)
    . rw [hu,hv] at z
      exact False.elim (different z.symm)
    . rfl

def Under (p : Practice S R A) (readout : S -> B) (choose : B -> R) (x y : S) :=
  exists a, p.allowed x (choose (readout x)) a /\ p.effect x (choose (readout x)) a = y

theorem policyHistories {p : Practice S R A} {readout : S -> B} {choose : B -> R}
    (ok : Policy p readout choose) {s : S} (safe : p.safe s) :
    exists runs : (Nat -> Bool) -> Nat -> S,
      (forall plan, Route (Under p readout choose) s (runs plan)) /\
      (forall u v, runs u = runs v -> u = v) := by
  apply branchingHistory safe
  intro x hx
  have hr := ok x hx
  cases hr.2.1 with
  | intro a ha =>
    cases ha with
    | intro b hb =>
      let out := p.effect x (choose (readout x))
      refine Exists.intro (fun bit => if bit then out b else out a) (And.intro hb.2.2 ?_)
      intro bit
      cases bit with
      | false => exact And.intro (Exists.intro a (And.intro hb.1 rfl)) (hr.2.2 a hb.1)
      | true => exact And.intro (Exists.intro b (And.intro hb.2.1 rfl)) (hr.2.2 b hb.2.1)

-- 24, 29, 30. Many histories can coexist with one silenced participant.
-- The named person's answer is irrelevant when the other answer is fixed.
def council (chair _guest : Bool) := chair

def CouncilStep (_current next : Bool) :=
  exists chair guest, council chair guest = next

theorem persistentExclusion (s : Bool) :
    (exists runs : (Nat -> Bool) -> Nat -> Bool,
      (forall plan, Route CouncilStep s (runs plan)) /\
      (forall u v, runs u = runs v -> u = v)) /\
    (forall c, Not (Depends (council c))) := by
  constructor
  . apply branchingHistory (live := fun _ => True) trivial
    intro x _
    refine Exists.intro id (And.intro Bool.false_ne_true ?_)
    intro b
    exact And.intro (Exists.intro b (Exists.intro false rfl)) trivial
  . intro c h
    cases h with
    | intro a ha =>
      cases ha with
      | intro b hb => exact hb rfl

-- The effect of a particular vote in two rival descriptions of the council.
def tally (chairDecides chair guest : Bool) := if chairDecides then chair else guest

theorem diagnosticVote (chair guest : Bool) :
    Determines (fun rule => tally rule chair guest) id <-> Ne chair guest := by
  cases chair <;> cases guest <;> simp [Determines,tally] <;> decide

namespace Society
-- 33-41. Recognition rent, enforcement cost and use are separate terms.
def owner (useValue weight : Rat) (rent cost : Nat -> Rat)
    (yes no : Nat) := useValue + weight * rent yes - cost no

theorem solitaryUse (v w : Rat) (rent cost : Nat -> Rat)
    (rz : rent 0 = 0) (cz : cost 0 = 0) :
    owner v w rent cost 0 0 = v := by
  unfold owner
  rw [rz,cz]
  grind

theorem recognitionGain (v w : Rat) (rent cost : Nat -> Rat)
    (yes no : Nat) (hw : 0 < w) (hr : rent yes < rent (yes+1))
    (hc : cost no < cost (no+1)) :
    owner v w rent cost yes (no+1) < owner v w rent cost (yes+1) no := by
  have key := Rat.mul_lt_mul_of_pos_left hr hw
  unfold owner
  grind

-- 34,45,48. Timing convention: recognition this period sees the current
-- state. The ruler's action changes next period's threat. Peace is absorbing.
def stay (share tax : Rat) := share - tax
def leave (outside loss : Rat) := outside - loss

theorem citizenSwitch (share outside tax loss : Rat)
    (peace : share < outside) :
    stay share 0 < leave outside 0 /\
    (leave outside loss < stay share tax <-> outside - share + tax < loss) := by
  unfold stay leave
  grind

theorem peacefulMembership (share outside benefit : Rat) :
    leave outside 0 < stay (share+benefit) 0 <-> outside - share < benefit := by
  unfold stay leave
  grind

def keep (v cost d : Rat) := (v - cost) / (1 - d)
def endNow (v once : Rat) := v - once

theorem rulerCondition (v cost once d : Rat) (hd : d < 1) :
    endNow v once < keep v cost d <-> cost - once < d * (v - once) := by
  unfold endNow keep
  rw [Rat.lt_div_iff (by grind : 0 < 1 - d)]
  grind

theorem positiveThreshold (v cost once d : Rat) (hd : d < 1) (h : once < v) :
    endNow v once < keep v cost d <-> (cost - once) / (v - once) < d := by
  rw [rulerCondition v cost once d hd, Rat.div_lt_iff (by grind : 0 < v-once)]

theorem reverseThreshold (v cost once d : Rat) (hd : d < 1) (h : v < once) :
    endNow v once < keep v cost d <-> d < (once - cost) / (once - v) := by
  rw [rulerCondition v cost once d hd, Rat.lt_div_iff (by grind : 0 < once-v)]
  grind

theorem zeroDenominator (v cost d : Rat) (hd : d < 1) :
    endNow v v < keep v cost d <-> cost < v := by
  rw [rulerCondition v cost v d hd]
  grind

-- A deterministic active-state policy without other shocks is a stopping date
-- or perpetual containment. The recurrence includes current-period recognition.
def delay (v cost once d : Rat) : Nat -> Rat
  | 0 => endNow v once
  | n+1 => v - cost + d * delay v cost once d n

theorem keepFixed (v cost d : Rat) (hd : d < 1) :
    v - cost + d * keep v cost d = keep v cost d := by
  have e : keep v cost d * (1-d) = v-cost :=
    Rat.div_mul_cancel (by grind : Ne (1-d) 0)
  grind

theorem prefersKeep (v cost once d : Rat) (hd : d < 1) (pos : 0 < d)
    (better : endNow v once < keep v cost d) (n : Nat) :
    delay v cost once d n < keep v cost d := by
  induction n with
  | zero => exact better
  | succ n ih =>
    rw [delay]
    have next := Rat.mul_lt_mul_of_pos_left ih pos
    have fixed := keepFixed v cost d hd
    grind

theorem prefersPeace (v cost once d : Rat) (hd : d < 1) (pos : 0 < d)
    (better : keep v cost d < endNow v once) (n : Nat) :
    delay v cost once d (n+1) < endNow v once := by
  have key := Rat.mul_lt_mul_of_pos_left better (by grind : 0 < 1-d)
  have fixed := keepFixed v cost d hd
  have first : v - cost + d * endNow v once < endNow v once := by grind
  induction n with
  | zero => exact first
  | succ n ih =>
    rw [delay]
    have next := Rat.mul_lt_mul_of_pos_left ih pos
    grind

theorem indifferent (v cost once d : Rat) (hd : d < 1)
    (equal : keep v cost d = endNow v once) (n : Nat) :
    delay v cost once d n = endNow v once := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [delay,ih]
    have fixed := keepFixed v cost d hd
    rw [equal] at fixed
    exact fixed

theorem exampleNumbers :
    stay 2 1 = 1 /\ leave 4 5 = -1 /\ leave 4 0 = 4 /\ stay 2 0 = 2 /\
    keep 8 2 (1/2) = 12 /\ endNow 8 1 = 7 /\ keep 8 2 (1/7) = endNow 8 1 /\
    keep 8 2 (1/10) < endNow 8 1 := by decide +kernel

theorem patientReversal :
    keep 2 3 (1/4) > endNow 2 4 /\ keep 2 3 (3/4) < endNow 2 4 := by decide +kernel

-- The cost of maintaining a threat is no longer needed for recognition if
-- the citizen voluntarily remains in peace. Repeated peace gains matter.
def settle (v once d : Rat) := v / (1-d) - once
theorem peaceContinues (v cost once d : Rat) (hd : d < 1) :
    keep v cost d < settle v once d <-> once * (1-d) < cost := by
  have eq : keep v cost d * (1-d) = v-cost :=
    Rat.div_mul_cancel (by grind : Ne (1-d) 0)
  unfold settle
  have aux : keep v cost d < v / (1-d) - once <->
      keep v cost d + once < v / (1-d) := by grind
  rw [aux, Rat.lt_div_iff (by grind : 0 < 1-d)]
  grind

-- 42-47. Removing finitely many names from an unbounded fixed set of
-- numerical artifact IDs. This is independent of the generating dynamics.
theorem finiteRemoval (possible : Nat -> Prop)
    (unbounded : forall n, exists m, n < m /\ possible m)
    (ban : List Nat) (n : Nat) :
    exists m, n < m /\ possible m /\ Not (List.Mem m ban) := by
  cases unbounded (max n (ban.foldr max 0)) with
  | intro m hm =>
    refine Exists.intro m (And.intro (by omega) (And.intro hm.2 ?_))
    intro member
    have bound : forall l : List Nat, List.Mem m l -> m <= l.foldr max 0 := by
      intro l mem
      induction mem with
      | head => simp only [List.foldr]; omega
      | tail _ ih => simp only [List.foldr]; omega
    have bad := bound ban member
    omega

-- A first production step is a prerequisite for every later one.
def produces (ban : Nat -> Prop) (i j : Nat) := j = i+1 /\ Not (ban i)
theorem prerequisite :
    Protected (produces (fun _ => False)) 0 /\
    Not (Can (produces (fun i => i = 0)) 0 1) := by
  constructor
  . apply (protectedIffPath _ _).mpr
    exact Exists.intro id (And.intro rfl (fun _ => And.intro rfl (fun h => h)))
  . intro h
    change exists j, produces (fun i => i = 0) 0 j /\ True at h
    cases h with
    | intro j hj => exact hj.1.2 rfl

-- Two observed states of danger, with possible disagreement at each boundary.
-- gain is the advantage of staying. Positive means stay, negative means leave.
def advantage (share outside tax loss : Rat) := stay share tax - leave outside loss

theorem shift (share outside tax loss : Rat) :
    advantage share outside tax loss =
      advantage share outside 0 0 + (loss-tax) := by
  unfold advantage stay leave
  grind

theorem reverseBand (share outside tax loss : Rat) :
    (0 < advantage share outside 0 0 /\ advantage share outside tax loss < 0) <->
    (share + loss - tax < outside /\ outside < share) := by
  unfold advantage stay leave
  grind

theorem reverseExample :
    advantage 4 3 3 1 = 0-1 /\ advantage 4 3 0 0 = 1 := by decide +kernel

-- Generic comparison for all citizen responses. Current active payoff is
-- received even if the threat ends today. Subsequent peace pays peaceRent.
def endWithPeace (active peaceRent once d : Rat) :=
  active - once + (d*peaceRent)/(1-d)

theorem allRegimes (active peaceRent cost once d : Rat) (hd : d < 1) :
    endWithPeace active peaceRent once d < keep active cost d <->
      cost - once < d * (active - once - peaceRent) := by
  have eq : (d*peaceRent)/(1-d)*(1-d) = d*peaceRent :=
    Rat.div_mul_cancel (by grind : Ne (1-d) 0)
  unfold keep endWithPeace
  rw [Rat.lt_div_iff (by grind : 0 < 1 - d)]
  grind

-- 13, 54, 66. Two possible circumstances. The necessity case always
-- gives silence. In the optional case silence occurs at the specified rate.
def mass (prior hide : Rat) := prior + (1-prior)*hide
def posterior (prior hide : Rat) := prior / mass prior hide

theorem massPositive {p r : Rat} (hp : 0 < p) (top : p < 1) (hr : 0 <= r) :
    0 < mass p r := by
  have nonneg := Rat.mul_nonneg (by grind : 0 <= 1-p) hr
  unfold mass
  grind

theorem posteriorFalls {p r t : Rat} (hp : 0 < p) (top : p < 1)
    (hr : 0 <= r) (ht : r < t) (_unit : t <= 1) :
    posterior p t < posterior p r := by
  have diff : mass p r < mass p t := by
    have inc := Rat.mul_lt_mul_of_pos_left ht (by grind : 0 < 1-p)
    unfold mass
    grind
  have a := massPositive hp top hr
  have b : 0 < mass p t := by grind
  have positive : 0 < p / mass p r := (Rat.lt_div_iff a).mpr (by grind)
  have product := Rat.mul_lt_mul_of_pos_left diff positive
  have eq : p / mass p r * mass p r = p := Rat.div_mul_cancel (by grind)
  rw [eq] at product
  exact (Rat.div_lt_iff b).mpr product

theorem beliefFloor {p r : Rat} (hp : 0 < p) (top : p < 1)
    (hr : 0 <= r) (unit : r <= 1) :
    p <= posterior p r /\ posterior p r <= 1 := by
  have a := massPositive hp top hr
  have b := Rat.mul_le_mul_of_nonneg_left unit (by grind : 0 <= 1-p)
  have c := Rat.mul_nonneg (by grind : 0 <= 1-p) hr
  have d : mass p r <= 1 := by unfold mass; grind
  have e := Rat.mul_le_mul_of_nonneg_left d (by grind : 0 <= p)
  have f : p <= mass p r := by unfold mass; grind
  constructor
  . apply Classical.byContradiction
    intro bad
    have lt : p / mass p r < p := by unfold posterior at bad; grind
    have := (Rat.div_lt_iff a).mp lt
    grind
  . apply Classical.byContradiction
    intro bad
    have lt : 1 < p / mass p r := by unfold posterior at bad; grind
    have := (Rat.lt_div_iff a).mp lt
    grind

theorem silenceExample :
    posterior (1/4) 0 = 1 /\ posterior (1/4) (1/3) = 1/2 /\
      posterior (1/4) 1 = 1/4 := by decide +kernel

-- 42-44. A one-period upper bound is not a repeated-game equilibrium.
theorem costlyMeasure (gain cap cost : Rat) (bounded : gain <= cap)
    (expensive : cap < cost) : gain - cost < 0 := by grind

theorem recurringBenefit :
    (2 : Rat) < 3 /\ (2 : Rat) + (3/4)*2 > 3 := by decide +kernel

-- Models of cumulative counts require initial stock and actual additions.
-- Strictly more entries can coexist with no observable distinction.
theorem manyItemsOneReading :
    (forall n : Nat, exists a : Nat, n < a) /\
    Not (Depends (fun _ : Nat => false)) := by
  refine And.intro (fun n => Exists.intro (n+1) (by omega)) ?_
  intro h
  cases h with
  | intro x hx =>
    cases hx with
    | intro y hy => exact hy rfl


-- Chapter 3. The optional self chooses a hidden probability. A deviation
-- changes the chance of silence, holding the listener's response fixed.
def striving (belief effort : Rat) := belief * (10 * effort - 6) - 5 * effort * effort
def veilPay (effort rate : Rat) := 8 * effort * rate - 2 * rate * rate

theorem effortGap (b e : Rat) :
    striving b b - striving b e = 5 * (e-b) * (e-b) := by
  unfold striving
  grind

theorem hidingGap (e r : Rat) :
    veilPay e (2*e) - veilPay e r = 2 * (r-2*e) * (r-2*e) := by
  unfold veilPay
  grind

theorem veilExample :
    posterior (1/4) (2/3) = 1/3 /\ (2:Rat)*(1/3) = 2/3 /\
    (8:Rat)*(1/3)*(2/3) = 16/9 /\ (2:Rat)*(2/3)*(2/3) = 8/9 /\
    veilPay (1/3) (2/3) = 8/9 := by decide +kernel

-- The best response to silence is clamped at one. Compare that map
-- with the diagonal by strict decline of the posterior.
theorem uniqueVeil {r : Rat} (lo : 0 <= r) (hi : r <= 1)
    (fixed : r = (if 2 * posterior (1/4) r <= 1 then 2 * posterior (1/4) r else 1)) : r = 2/3 := by
  have lemmaBound (x y f g : Rat) (bound : y <= 1) (eq : y = 2*g)
      (fix : x = if 2*f <= 1 then 2*f else 1)
      (fall : x < y -> g < f) (rise : y < x -> f < g) : x = y := by
    split at fix <;> grind
  apply lemmaBound r (2/3) (posterior (1/4) r) (posterior (1/4) (2/3))
    (by decide +kernel) (by decide +kernel) fixed
  . intro lt
    exact posteriorFalls (by decide +kernel) (by decide +kernel) lo lt (by decide +kernel)
  . intro gt
    exact posteriorFalls (by decide +kernel) (by decide +kernel) (by decide +kernel) gt hi

-- Exit is compared to expected utility, including the defeat loss.
theorem freeExit {b e play : Rat} (lo : 0 <= b) (hi : b <= 1)
    (outside : 0 < play) : striving b e < play := by
  have sq := Rat.mul_nonneg (show 0 <= b by exact lo) (show 0 <= 1-b by grind)
  have loss : 0 <= (e-b)*(e-b) := by
    by_cases h : b <= e
    . exact Rat.mul_nonneg (by grind) (by grind)
    . have := Rat.mul_nonneg (by grind : 0 <= b-e) (by grind : 0 <= b-e)
      grind
  unfold striving
  grind

theorem thresholdRepair :
    posterior (1/4) (1/2) = 2/5 /\ (2:Rat)*(5/8)*(2/5) = 1/2 /\
    striving (2/5) (2/5) = 0-8/5 /\
    striving (2/5) (2/5) = 4/5 - 6*(2/5) := by decide +kernel

-- Three comparisons for a menu of committed plans, not a dynamic game.
-- The two peace plans pay their per-period expenses starting today.
theorem reformMenu (v reform police cost once d : Rat) (hd : d < 1) :
    (settle (v-police) once d < settle (v-reform) once d /\
      keep v cost d < settle (v-reform) once d /\
      endNow v once < settle (v-reform) once d) <->
    (reform < police /\ (1-d)*once < cost-reform /\ reform < d*v) := by
  have h : 0 < 1-d := by grind
  have cancel (a : Rat) : a/(1-d)*(1-d) = a := Rat.div_mul_cancel (by grind)
  have compare (a b : Rat) : a < b <-> a*(1-d) < b*(1-d) := by
    constructor
    . exact fun lt => Rat.mul_lt_mul_of_pos_right lt h
    . intro lt
      have := (Rat.lt_div_iff h).mpr lt
      rw [Rat.mul_div_cancel (by grind)] at this
      exact this
  unfold settle keep endNow
  rw [compare (_ - _) (_ - _), compare (_ / _) (_ - _), compare (v-once) (_ - _)]
  have := cancel (v-police)
  have := cancel (v-reform)
  have := cancel (v-cost)
  grind

theorem reformRows :
    keep 8 2 (3/4) = 24 /\ endNow 8 1 = 7 /\
    settle (8-2/(8/5)) 1 (3/4) = 26 /\ settle (8-2) 1 (3/4) = 23 /\
    settle (8-2/(4/5)) 1 (3/4) = 21 /\ settle (8-1-2) 1 (3/4) = 19 /\
    settle (8-1/2-2/3) 1 (3/4) = 79/3 := by decide +kernel

-- Chapter 6. For fixed regulation, distinguishable disturbances leave
-- distinguishable effects. Exact control then forces informative action.
theorem requisiteVariety {D R E : Type} (effect : D -> R -> E) (act : D -> R)
    (separate : forall r x y, effect x r = effect y r -> x = y)
    (target : E) (safe : forall x, effect x (act x) = target) :
    Function.Injective act := by
  intro x y eq
  apply separate (act y)
  rw [safe y, <- eq, safe x]

-- How much must a reading reveal? A remedy exists for every disturbance.
-- The default fills unreachable readings. No probability model is needed.
theorem exactControl {D R E B : Type} (effect : D -> R -> E) (readout : D -> B)
    (separate : forall r x y, effect x r = effect y r -> x = y)
    (target : E) (possible : forall x, exists r, effect x r = target)
    (defaultAct : R) :
    (exists choose : B -> R, forall x, effect x (choose (readout x)) = target) <->
      Function.Injective readout := by
  constructor
  . intro h
    let choose := Classical.choose h
    have ok := Classical.choose_spec h
    intro x y same
    exact requisiteVariety effect (fun z => choose (readout z)) separate target ok
      (congrArg choose same)
  . intro unique
    have available (b : B) : exists r, forall x, readout x = b -> effect x r = target := by
      by_cases reached : exists y, readout y = b
      . let y := Classical.choose reached
        have hy := Classical.choose_spec reached
        let r := Classical.choose (possible y)
        have hr := Classical.choose_spec (possible y)
        refine Exists.intro r ?_
        intro x hx
        rw [unique (hx.trans hy.symm), hr]
      . exact Exists.intro defaultAct (fun x hx => False.elim (reached (Exists.intro x hx)))
    exact Exists.intro (fun b => Classical.choose (available b))
      (fun x => Classical.choose_spec (available (readout x)) x rfl)

theorem buffer :
    (forall d : Bool, (fun _ _ : Bool => true) d false = true) /\
    Not (Function.Injective (fun _ : Bool => false)) := by
  exact And.intro (fun _ => rfl) (fun inj => Bool.false_ne_true (@inj false true rfl))

end Society

end Carse
