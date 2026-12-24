import Mathlib.Order.Basic

/-! Exact stopping for all tied minima of fixed per-key scores. -/
namespace Connections.FixedScore

variable {K S : Type} [LinearOrder S]

/-- A failed key has no score. Tied identities remain distinct. -/
def Wins (pool : K -> Prop) (f : K -> Option S) (x : K) : Prop :=
  pool x /\ exists a, f x = some a /\
    forall y b, pool y -> f y = some b -> a <= b

/-- Every excluded success is strictly beaten by a retained key. -/
def Covered (keep : K -> Prop) (f : K -> Option S) : Prop :=
  forall x a, Not (keep x) -> f x = some a ->
    exists y b, keep y /\ f y = some b /\ b < a

theorem restrict (keep : K -> Prop) (f : K -> Option S) (h : Covered keep f) (x : K) :
    Wins (fun _ => True) f x <-> Wins keep f x := by
  constructor
  . intro win
    let a := win.2.choose
    have hx := win.2.choose_spec.1
    have best := win.2.choose_spec.2
    have kept : keep x := by
      by_contra no
      have w := h x a no hx
      let y := w.choose
      let b := w.choose_spec.choose
      have hy := w.choose_spec.choose_spec.2.1
      have lt := w.choose_spec.choose_spec.2.2
      exact (not_lt_of_ge (best y b trivial hy)) lt
    exact (And.intro kept (Exists.intro a (And.intro hx (fun y b _ => best y b trivial))))
  . intro win
    let a := win.2.choose
    have hx := win.2.choose_spec.1
    have best := win.2.choose_spec.2
    refine (And.intro trivial (Exists.intro a (And.intro hx ?_)))
    intro y b _ hy
    by_cases inside : keep y
    . exact best y b inside hy
    . have w := h y b inside hy
      let z := w.choose
      let c := w.choose_spec.choose
      have hz := w.choose_spec.choose_spec.1
      have fz := w.choose_spec.choose_spec.2.1
      have lt := w.choose_spec.choose_spec.2.2
      exact le_trans (best z c hz fz) (le_of_lt lt)

/-- Delete a strictly beaten success or a failure. Scores stay fixed. -/
theorem deleteLoser (f : K -> Option S) (k : K)
    (loses : forall a, f k = some a -> exists y b, f y = some b /\ b < a)
    (x : K) : Wins (fun _ => True) f x <-> Wins (fun y => Not (y = k)) f x := by
  apply restrict
  intro y a outside hy
  have eq : y = k := not_not.mp outside
  subst y
  have w := loses a hy
  let z := w.choose
  let b := w.choose_spec.choose
  have hz := w.choose_spec.choose_spec.1
  have lt := w.choose_spec.choose_spec.2
  refine (Exists.intro z (Exists.intro b (And.intro ?_ (And.intro (hz) (lt)))))
  intro same
  change f z = some b at hz
  rw [same,hy] at hz
  exact (ne_of_lt lt) (Option.some.inj hz).symm

/-- A transcript consists of finitely many reads. The key type itself
may be infinite. Only membership in the list matters. -/
def Stop (q : List K) (d : K -> Option S) (lo : K -> S) : Prop :=
  forall x, Not (Membership.mem q x) ->
    exists y b, Membership.mem q y /\ d y = some b /\ b < lo x

/-- Sound even with loose bounds, unavailable failures or correlated rows. -/
theorem stopSound (q : List K) (d f : K -> Option S) (lo : K -> S)
    (stop : Stop q d lo)
    (agree : forall k, Membership.mem q k -> f k = d k)
    (bound : forall k a, f k = some a -> lo k <= a)
    (x : K) : Wins (fun _ => True) f x <-> Wins (Membership.mem q) d x := by
  have cov : Covered (Membership.mem q) f := by
    intro k a outside hk
    have w := stop k outside
    let y := w.choose
    let b := w.choose_spec.choose
    have seen := w.choose_spec.choose_spec.1
    have hy := w.choose_spec.choose_spec.2.1
    have lt := w.choose_spec.choose_spec.2.2
    exact Exists.intro y (Exists.intro b (And.intro seen
      (And.intro ((agree y seen).trans hy) (lt_of_lt_of_le lt (bound k a hk)))))
  rw [restrict _ _ cov]
  constructor
  . intro win
    let a := win.2.choose
    have hx := win.2.choose_spec.1
    have best := win.2.choose_spec.2
    exact (And.intro win.1 (Exists.intro a (And.intro ((agree x win.1).symm.trans hx) (
      fun y b sy hy => best y b sy ((agree y sy).trans hy)))))
  . intro win
    let a := win.2.choose
    have hx := win.2.choose_spec.1
    have best := win.2.choose_spec.2
    exact (And.intro win.1 (Exists.intro a (And.intro ((agree x win.1).trans hx) (
      fun y b sy hy => best y b sy ((agree y sy).symm.trans hy)))))

/-- Each key has its own allowed outcomes. All combinations are admitted. -/
def Determines (q : List K) (d : K -> Option S) (allowed : K -> Option S -> Prop) : Prop :=
  forall f : K -> Option S, (forall k, allowed k (f k)) ->
    (forall k, Membership.mem q k -> f k = d k) ->
    forall x, Wins (fun _ => True) f x <-> Wins (fun _ => True) d x

/-- With failure and the optimistic score attainable independently,
a correct complete list requires strict protection against every unread key. -/
theorem exactStop (q : List K) (d : K -> Option S) (lo : K -> S)
    (allowed : K -> Option S -> Prop)
    (actual : forall k, allowed k (d k))
    (fail : forall k, allowed k none)
    (attain : forall k, allowed k (some (lo k)))
    (bound : forall k a, allowed k (some a) -> lo k <= a) :
    Determines q d allowed <-> Stop q d lo := by
  classical
  constructor
  . intro knows x missed
    by_contra no
    let blank := fun k => if Membership.mem q k then d k else none
    let hit := fun k => if k = x then some (lo x) else blank k
    have blankOk (k : K) : allowed k (blank k) := by
      unfold blank
      split
      . exact actual k
      . exact fail k
    have blankEq (k : K) (hk : Membership.mem q k) : blank k = d k := if_pos hk
    have hitOk (k : K) : allowed k (hit k) := by
      by_cases eq : k = x
      . subst k
        simpa [hit] using attain x
      . simpa [hit,eq] using blankOk k
    have hitEq (k : K) (hk : Membership.mem q k) : hit k = d k := by
      have ne : Not (k = x) := fun e => missed (by rw [<- e]; exact hk)
      exact (if_neg ne).trans (blankEq k hk)
    have win : Wins (fun _ => True) hit x := by
      refine (And.intro trivial (Exists.intro (lo x) (And.intro (if_pos rfl) (?_))))
      intro y b _ hy
      by_cases eq : y = x
      . subst y
        exact le_of_eq (Option.some.inj ((if_pos rfl : hit x = _).symm.trans hy))
      . rw [show hit y = blank y from if_neg eq] at hy
        by_cases seen : Membership.mem q y
        . rw [blankEq y seen] at hy
          exact le_of_not_gt (fun lt => no (Exists.intro y (Exists.intro b (And.intro seen (And.intro (hy) (lt))))))
        . simp [blank,seen] at hy
    have other := (knows blank blankOk blankEq x).mpr ((knows hit hitOk hitEq x).mp win)
    have ha := other.2.choose_spec.1
    simp [blank,missed] at ha
  . intro stop f valid agree x
    have lower (g : K -> Option S) (ok : forall k, allowed k (g k)) (k : K) (a : S)
        (h : g k = some a) : lo k <= a := bound k a (by rw [<- h]; exact ok k)
    exact (stopSound q d f lo stop agree (lower f valid) x).trans
      (stopSound q d d lo stop (fun _ _ => rfl) (lower d actual) x).symm

end Connections.FixedScore
