import Connections.Forecast

/-! On each table, every certificate correct on all consistent completions must include every key queried by the ordered scan for the full passing frontier. -/
namespace Connections.OrderedSearch
open Connections.Forecast
open scoped Classical

variable {X : Type} (m : Menu X) (d : X -> Row)

/-- Offline description only. No row anywhere blocks this key at the error floor. -/
def Required (x : X) : Prop := Not (Witness m (fun _ => True) d x)

/-- Before a query, a key is covered if paid or blocked by a paid result. -/
def Covered (s : X -> Prop) (x : X) := s x \/ Witness m s d x

/-- The decision uses only outcomes in the current observation set. -/
theorem observable (s : X -> Prop) (f : X -> Row) (agree : forall x, s x -> f x = d x)
    (x : X) : Covered m d s x <-> Covered m f s x := by
  have forward (a b : X -> Row) (h : forall y, s y -> a y = b y)
      (w : Witness m s a x) : Witness m s b x := by
    have r := w.choose_spec
    refine Exists.intro w.choose (And.intro r.1 ?_)
    rw [<- h _ r.1]
    exact r.2
  exact or_congr Iff.rfl (Iff.intro (forward d f (fun y hy => (agree y hy).symm))
    (forward f d agree))

/-- Fold left over the menu. Store distinct queries in reverse order. -/
noncomputable def step (paid : List X) (x : X) : List X :=
  if Covered m d (fun y => Membership.mem paid y) x then paid else x :: paid

noncomputable def scan (menu : List X) := menu.foldl (step m d) []

/-- Sorting by work, then size, then any key order suffices. -/
def Ordered (xs : List X) :=
  xs.Pairwise fun a b => m.work a < m.work b \/
    (m.work a = m.work b /\ m.size a <= m.size b)

private theorem advance (s : X -> Prop) (x : X) (xs : List X)
    (ord : Ordered m (x :: xs))
    (past : forall z, Not (Membership.mem (x :: xs) z) -> Covered m d s z)
    (ask : Not (Covered m d s x)) : Required m d x := by
  intro witness
  let y := witness.choose
  have properties := witness.choose_spec.2
  have earlier : Not (Membership.mem (x :: xs) y) := by
    intro h
    cases List.mem_cons.mp h with
    | inl eq =>
      change witness.choose = x at eq
      rw [eq] at properties
      omega
    | inr tail =>
      have sorted := (List.pairwise_cons.mp ord).1 y tail
      unfold y at sorted
      omega
  apply ask
  right
  cases past y earlier with
  | inl known => exact Exists.intro y (And.intro known properties)
  | inr blocked =>
    have h := blocked.choose_spec
    unfold y at h
    refine Exists.intro blocked.choose (And.intro h.1 (And.intro h.2.1 ?_))
    omega

private theorem run (xs paid : List X) (ord : Ordered m xs)
    (nd : paid.Nodup) (clean : forall y, Membership.mem paid y -> Required m d y)
    (past : forall z, Not (Membership.mem xs z) -> Covered m d (fun y => Membership.mem paid y) z) :
    let out := xs.foldl (step m d) paid
    out.Nodup /\ (forall y, Membership.mem out y -> Required m d y) /\
      forall z, Covered m d (fun y => Membership.mem out y) z := by
  induction xs generalizing paid with
  | nil => exact And.intro nd (And.intro clean (fun z => past z (by simp)))
  | cons x xs ih =>
    rw [List.foldl_cons]
    have sorted := (List.pairwise_cons.mp ord).2
    unfold step
    split
    next skip =>
      refine ih paid sorted nd clean ?_
      intro z hz
      by_cases eq : z = x
      . rwa [eq]
      exact past z (by simp [eq, hz])
    next ask =>
      have must := advance m d _ x xs ord past ask
      refine ih (x :: paid) sorted (List.nodup_cons.mpr
        (And.intro (fun h => ask (Or.inl h)) nd)) ?_ ?_
      . intro y hy
        cases List.mem_cons.mp hy with
        | inl eq => rwa [eq]
        | inr h => exact clean y h
      . intro z hz
        by_cases eq : z = x
        . exact Or.inl (List.mem_cons.mpr (Or.inl eq))
        cases past z (by simp [eq, hz]) with
        | inl h => exact Or.inl (List.Mem.tail _ h)
        | inr w => exact Or.inr (Exists.intro w.choose
            (And.intro (List.Mem.tail _ w.choose_spec.1) w.choose_spec.2))

/-- A complete ordered list gives a safe final cut and asks only necessary keys. -/
theorem orderedScan (menu : List X) (ord : Ordered m menu)
    (full : forall x, Membership.mem menu x) :
    let out := scan m d menu
    out.Nodup /\ (forall y, Membership.mem out y -> Required m d y) /\
      Safe m (fun x => Membership.mem out x) (fun x => Membership.mem out x) d := by
  have h := run m d menu [] ord (by simp) (by simp)
    (fun z absent => False.elim (absent (full z)))
  refine And.intro h.1 (And.intro h.2.1 ?_)
  apply (criterion _ _ _ _ (fun _ hx => hx)).mpr
  intro z miss
  exact (h.2.2 z).resolve_left miss

/-- No complete certificate may omit a required identity. -/
theorem necessary (s : X -> Prop) (cert : Safe m s s d) (x : X)
    (need : Required m d x) : s x := by
  apply Classical.byContradiction
  intro out
  have w := (criterion _ _ _ _ (fun _ h => h)).mp cert x out
  exact need (Exists.intro w.choose (And.intro trivial w.choose_spec.2))

/-- Even a proposed answer allowed to name unseen identities must give
a safe cut if it is correct on every completion of the observations. -/
theorem inferred (s answer : X -> Prop)
    (cert : forall f : X -> Row, (forall y, s y -> f y = d y) ->
      forall x, Front m (fun _ => True) f x <-> answer x) :
    Safe m s s d := by
  intro f agree x
  let g := fun y => if s y then f y else Row.mk false 0
  have paid : forall y, s y -> g y = f y := fun _ h => if_pos h
  have agrees : forall y, s y -> g y = d y :=
    fun y h => (paid y h).trans (agree y h)
  have valid : forall y, Eligible m g y -> s y := by
    intro y ok
    by_cases hy : s y
    . exact hy
    simp [Eligible, g, hy] at ok
  rw [cert f agree x, <- cert g agrees x]
  constructor
  . intro h
    have hx := valid x h.2.1
    refine And.intro hx (And.intro ?_ ?_)
    . simpa only [Eligible, paid x hx] using h.2.1
    . intro y hy ey b
      apply h.2.2 y trivial
      . simpa only [Eligible, paid y hy] using ey
      . simpa only [Beats, paid y hy, paid x hx] using b
  . intro h
    refine And.intro trivial (And.intro ?_ ?_)
    . simpa only [Eligible, paid x h.1] using h.2.1
    . intro y _ ey b
      have hy := valid y ey
      apply h.2.2 y hy
      . simpa only [Eligible, paid y hy] using ey
      . simpa only [Beats, paid y hy, paid x h.1] using b

/-- Characterization independent of which complete sorted list was used. -/
theorem exactKeys (menu : List X) (ord : Ordered m menu) (full : forall x, Membership.mem menu x)
    (x : X) : Membership.mem (scan m d menu) x <-> Required m d x := by
  have h := orderedScan m d menu ord full
  exact Iff.intro (h.2.1 x) (necessary m d _ h.2.2 x)

/-- Every universally correct transcript contains the ordered scan's paid set. -/
theorem minimum (menu : List X) (ord : Ordered m menu)
    (full : forall x, Membership.mem menu x) (s answer : X -> Prop)
    (cert : forall f : X -> Row, (forall y, s y -> f y = d y) ->
      forall x, Front m (fun _ => True) f x <-> answer x) :
    forall x, Membership.mem (scan m d menu) x -> s x := by
  intro x hx
  exact necessary m d s (inferred m d s answer cert) x
    ((exactKeys m d menu ord full x).mp hx)

/-- Additive scheduled cost. Repeated calls are charged repeatedly. -/
def charge (price : X -> Nat) : List X -> Nat
  | [] => 0
  | x :: xs => price x + charge price xs

private theorem eraseCharge [DecidableEq X] (p : X -> Nat) (x : X)
    (xs : List X) (mem : Membership.mem xs x) :
    p x + charge p (xs.erase x) = charge p xs := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    by_cases eq : y = x
    . subst y
      simp [charge]
    . have old := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
      rw [List.erase_cons_tail (by simpa using eq : Not ((y == x) = true))]
      simp only [charge]
      omega

/-- The same set inclusion minimizes every fixed natural-number charge per key. -/
theorem cheapest (menu : List X) (ord : Ordered m menu)
    (full : forall x, Membership.mem menu x) (calls : List X) (answer : X -> Prop)
    (cert : forall f : X -> Row, (forall y, Membership.mem calls y -> f y = d y) ->
      forall x, Front m (fun _ => True) f x <-> answer x) (price : X -> Nat) :
    charge price (scan m d menu) <= charge price calls := by
  classical
  have incl := minimum m d menu ord full (fun x => Membership.mem calls x) answer cert
  suffices bound : forall as bs : List X, as.Nodup ->
      (forall x, Membership.mem as x -> Membership.mem bs x) ->
      charge price as <= charge price bs from
    bound _ _ (orderedScan m d menu ord full).1 incl
  intro as
  induction as with
  | nil => exact fun _ _ _ => Nat.zero_le _
  | cons a tail ih =>
    intro bs nd sub
    have head := sub a (List.Mem.head _)
    rw [<- eraseCharge price a bs head, charge]
    apply Nat.add_le_add_left
    apply ih _ (List.nodup_cons.mp nd).2
    intro z hz
    have diff : Not (z = a) := by
      intro eq
      exact (List.nodup_cons.mp nd).1 (by rwa [<- eq])
    exact (List.mem_erase_of_ne diff).mpr (sub z (List.Mem.tail _ hz))

/-- Unit prices specialize the result to number of calls, including repeats. -/
theorem shortest (menu : List X) (ord : Ordered m menu)
    (full : forall x, Membership.mem menu x) (calls : List X) (answer : X -> Prop)
    (cert : forall f : X -> Row, (forall y, Membership.mem calls y -> f y = d y) ->
      forall x, Front m (fun _ => True) f x <-> answer x) :
    (scan m d menu).length <= calls.length := by
  have unit (xs : List X) : charge (fun _ => 1) xs = xs.length := by
    induction xs with
    | nil => rfl
    | cons a tail ih => rw [charge, ih, List.length_cons, Nat.add_comm]
  simpa only [unit] using cheapest m d menu ord full calls answer cert (fun _ => 1)

namespace Certificate

  /-- Safety on the paid set makes its measured frontier a fixed answer. -/
  theorem ofSafe (s : X -> Prop) (safe : Safe m s s d)
      (f : X -> Row) (agree : forall y, s y -> f y = d y) (x : X) :
      Front m (fun _ => True) f x <-> Front m s d x := by
    rw [safe f agree x]
    have transfer (a b : X -> Row) (eq : forall y, s y -> a y = b y)
        (h : Front m s a x) : Front m s b x := by
      refine And.intro h.1 (And.intro ?_ ?_)
      . simpa only [Eligible, eq x h.1] using h.2.1
      . intro y hy ey beats
        apply h.2.2 y hy
        . simpa only [Eligible, eq y hy] using ey
        . simpa only [Beats, eq y hy, eq x h.1] using beats
    exact Iff.intro (transfer f d agree) (transfer d f (fun y h => (agree y h).symm))

  /-- The scan attains the bound with the answer computed on its own paid rows. -/
  theorem attained (menu : List X) (ord : Ordered m menu)
      (full : forall x, Membership.mem menu x) :
      forall f : X -> Row, (forall y, Membership.mem (scan m d menu) y -> f y = d y) ->
        forall x, Front m (fun _ => True) f x <->
          Front m (fun y => Membership.mem (scan m d menu) y) d x :=
    ofSafe m d _ (orderedScan m d menu ord full).2.2

end Certificate

namespace FourKeys

  /-- Keys 0 through 3 stand for A through D in the worked example. -/
  def costs : Menu (Fin 4) where
    work i := if i.val < 2 then 4 else 5
    size i := if i.val = 2 then 2 else 3
    floor := 1
    limit := 10
    fits := by decide

  def results (i : Fin 4) : Row :=
    if i.val = 2 then Row.mk false 0 else Row.mk true (if i.val = 0 then 1 else 0)

  /-- Pay for A, B and C. Return both A and B, even if D has zero error. -/
  theorem paidAndReturned :
      forall i : Fin 4,
        (Membership.mem (scan costs results [0,1,2,3]) i <-> i.val < 3) /\
        (Front costs (fun y => Membership.mem (scan costs results [0,1,2,3]) y)
          results i <-> i.val < 2) := by
    have ord : Ordered costs [0,1,2,3] := by
      unfold Ordered
      decide
    have full : forall i : Fin 4, Membership.mem [0,1,2,3] i := by decide
    have check : forall i : Fin 4,
        (Required costs results i <-> i.val < 3) /\
        (Front costs (fun _ => True) results i <-> i.val < 2) := by
      unfold Required Witness Front Eligible Beats
      decide
    intro i
    rw [exactKeys costs results _ ord full i,
      <- Certificate.attained costs results _ ord full results (fun _ _ => rfl) i]
    exact check i

end FourKeys

end Connections.OrderedSearch
