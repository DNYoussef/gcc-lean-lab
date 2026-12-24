import Std

/-! Measuring which future options an objection makes available. -/
namespace Connections.FutureOptions

/-- At one fixed agenda stage, optional action a is available after reply b.
    Renewal is always possible and is omitted from this table. -/
abbrev Menu (A : Type) := Bool -> A -> Bool

/-- The objection adds at least one option. Other options may disappear. -/
def Gains {A : Type} (p : Menu A) : Prop :=
  exists a, p false a = false /\ p true a = true

/-- A fixed measurement plan selects availability cells from the two menus. -/
def SameRead {A : Type} (watch p q : Menu A) : Prop :=
  forall b a, watch b a = true -> p b a = q b a

def Identifies {A : Type} (watch : Menu A) : Prop :=
  forall p q, SameRead watch p q -> (Gains p <-> Gains q)

def closed {A : Type} : Menu A := fun _ _ => false

def onObjection {A : Type} [DecidableEq A] (a : A) : Menu A :=
  fun reply item => if item = a then reply else false

def standing {A : Type} [DecidableEq A] (a : A) : Menu A :=
  fun _ item => decide (item = a)

theorem gainsOnObjection {A : Type} [DecidableEq A] (a : A) : Gains (onObjection a) :=
  Exists.intro a (by simp [onObjection])

theorem noStandingGain {A : Type} (menu : A -> Bool) : Not (Gains (fun _ => menu)) := by
  intro h
  cases h with
  | intro a flags => exact Bool.false_ne_true (flags.1.symm.trans flags.2)

/-- An unread post-objection cell can hide a genuinely new option. -/
theorem missAfter {A : Type} [DecidableEq A] (watch : Menu A) (a : A)
    (miss : watch true a = false) : SameRead watch (onObjection a) closed := by
  intro b item seen
  by_cases same : item = a
  . subst item
    cases b with
    | false => simp [onObjection, closed]
    | true => simp [miss] at seen
  . simp [onObjection, closed, same]

/-- An unread pre-objection cell can hide that the option already existed. -/
theorem missBefore {A : Type} [DecidableEq A] (watch : Menu A) (a : A)
    (miss : watch false a = false) : SameRead watch (onObjection a) (standing a) := by
  intro b item seen
  by_cases same : item = a
  . subst item
    cases b with
    | false => simp [miss] at seen
    | true => simp [onObjection, standing]
  . simp [onObjection, standing, same]

private theorem carry {A : Type} {watch p q : Menu A}
    (all : forall b a, watch b a = true) (h : SameRead watch p q)
    (gain : Gains p) : Gains q := by
  cases gain with
  | intro a flags =>
      exact Exists.intro a (And.intro ((h false a (all false a)).symm.trans flags.1)
                                      ((h true a (all true a)).symm.trans flags.2))

/-- For unrestricted paired menus, every cell of both replies is necessary
    and sufficient for a fixed availability-probe plan to determine Gains. -/
theorem identifiesIff {A : Type} [DecidableEq A] (watch : Menu A) :
    Identifies watch <-> forall b a, watch b a = true := by
  constructor
  . intro valid b a
    cases b with
    | false =>
      cases hit : watch false a with
      | true => rfl
      | false =>
        have gain := (valid _ _ (missBefore watch a hit)).mp (gainsOnObjection a)
        exact False.elim (noStandingGain _ gain)
    | true =>
      cases hit : watch true a with
      | true => rfl
      | false =>
        have gain := (valid _ _ (missAfter watch a hit)).mp (gainsOnObjection a)
        exact False.elim (noStandingGain _ gain)
  . intro all p q h
    exact Iff.intro (carry all h) (carry all (fun b a seen => (h b a seen).symm))

/-- An independently known empty optional baseline removes one branch of probes. -/
theorem knownBaseline {A : Type} (p : Menu A) (base : forall a, p false a = false) :
    Gains p <-> exists a, p true a = true := by
  constructor
  . intro h
    cases h with
    | intro a pair => exact Exists.intro a pair.2
  . intro h
    cases h with
    | intro a enabled => exact Exists.intro a (And.intro (base a) enabled)

/-- Verdict and reply are published now; next-stage permissions are separate. -/
def minutes {A : Type} (_p : Menu A) (reply : Bool) : Prod Bool Bool := (true, reply)

/-- In this example Unit indexes just the optional appeal. By construction the minutes record
    the reply but omit the menu, so equal minutes coexist with different gains. -/
theorem sameMinutes :
    (forall b, minutes (onObjection ()) b = minutes (closed : Menu Unit) b) /\
    Ne (minutes (onObjection ()) false) (minutes (onObjection ()) true) /\
    Gains (onObjection ()) /\ Not (Gains (closed : Menu Unit)) := by
  exact And.intro (fun _ => rfl) (And.intro (by decide)
    (And.intro (gainsOnObjection ()) (noStandingGain _)))

/-- With one optional appeal, inspecting only after an objection can fail.
    Recording its availability under each reply answers the comparison. -/
theorem appealTest :
    Not (Identifies (fun (b : Bool) (_ : Unit) => b)) /\
    Identifies (fun (_ : Bool) (_ : Unit) => true) := by
  constructor
  . intro post
    exact Bool.false_ne_true ((identifiesIff _).mp post false ())
  . exact (identifiesIff _).mpr (fun _ _ => rfl)

/-- Count enabled entries in a supplied finite list. -/
def tally {A : Type} (permission : A -> Bool) : List A -> Nat
  | [] => 0
  | a :: rest => (if permission a then 1 else 0) + tally permission rest

private theorem countChange {A : Type} (p : Menu A)
    (keep : forall a, p false a = true -> p true a = true) (items : List A) :
    tally (p false) items <= tally (p true) items /\
    (tally (p false) items < tally (p true) items <->
       exists a, Membership.mem items a /\ p false a = false /\ p true a = true) := by
  induction items with
  | nil => simp [tally]
  | cons a rest ih =>
    cases before : p false a <;> cases after : p true a
    all_goals simp only [tally, before, after, Bool.false_eq_true, if_false,
      if_true, Nat.zero_add, List.mem_cons]
    case false.true =>
      constructor
      . omega
      . constructor
        . exact fun _ => Exists.intro a (And.intro (Or.inl rfl) (And.intro before after))
        . intro _
          omega
    case true.false =>
      exact False.elim (Bool.false_ne_true (after.symm.trans (keep a before)))
    all_goals
      constructor
      . omega
      . constructor
        . intro h
          have gain := ih.2.mp (by omega)
          cases gain with
          | intro b v => exact Exists.intro b (And.intro (Or.inr v.1) v.2)
        . intro h
          cases h with
          | intro b v =>
            rcases v.1 with equal | member
            . subst b
              simp_all
            . have inc := ih.2.mpr (Exists.intro b (And.intro member v.2))
              omega

/-- If all old options persist, a strict increase in the two menu counts
    detects any gain. A covering list suffices; duplicates are harmless. -/
theorem detectsByCount {A : Type} (p : Menu A) (items : List A)
    (covers : forall a, Membership.mem items a)
    (keep : forall a, p false a = true -> p true a = true) :
    Gains p <-> tally (p false) items < tally (p true) items := by
  have test := (countChange p keep items).2
  constructor
  . intro h
    cases h with
    | intro a v => exact test.mpr (Exists.intro a (And.intro (covers a) v))
  . intro h
    cases test.mp h with
    | intro a v => exact Exists.intro a v.2

/-- Equal totals can conceal a replacement when the retention promise fails. -/
theorem swapped :
    let p : Menu Bool := fun b a => decide (a = b)
    Gains p /\ tally (p false) [false,true] = tally (p true) [false,true] := by
  exact And.intro (Exists.intro true (by decide)) rfl
end Connections.FutureOptions
