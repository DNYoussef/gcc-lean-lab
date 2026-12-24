import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

/-! Highest layers for strict comparisons and disjunctive weak demands. -/
namespace Connections.ScalePeeling

variable {X S : Type} [LinearOrder S]

structure Rules (X : Type) where
  strict : X -> X -> Prop
  demand : X -> Finset X -> Prop

variable (p : Rules X)

/-- Each demand needs one witness. Empty demands are impossible. -/
def Fits (f : X -> S) : Prop :=
  (forall x y, p.strict x y -> f x < f y) /\
  (forall x s, p.demand x s -> exists y, Membership.mem s y /\ f x <= f y)

/-- Outside u the levels have already been assigned higher values. -/
def Layer (u t : Finset X) : Prop :=
  t.Nonempty /\ t <= u /\
  (forall x, Membership.mem t x -> forall y, Membership.mem u y -> Not (p.strict x y)) /\
  (forall x, Membership.mem t x -> forall s, p.demand x s ->
    exists y, Membership.mem s y /\ (Membership.mem u y -> Membership.mem t y))

/-- The highest points of every nonempty subset form a legal layer. -/
theorem highest {f : X -> S} (fit : Fits p f) (u : Finset X) (hu : u.Nonempty) :
    exists t, Layer p u t := by
  classical
  have h := u.exists_max_image f hu
  let k := h.choose
  have hk : Membership.mem u k := h.choose_spec.1
  have top := h.choose_spec.2
  let t := u.filter (fun x => f k <= f x)
  refine Exists.intro t (And.intro (Exists.intro k (Finset.mem_filter.mpr
    (And.intro hk (le_refl _)))) (And.intro (Finset.filter_subset _ _) (And.intro ?_ ?_)))
  . intro x hx y hy edge
    have ge : f k <= f x := (Finset.mem_filter.mp hx).2
    exact (not_lt_of_ge (le_trans (top y hy) ge)) (fit.1 x y edge)
  . intro x hx s demand
    have ge : f k <= f x := (Finset.mem_filter.mp hx).2
    have w := fit.2 x s demand
    exact Exists.intro w.choose (And.intro w.choose_spec.1 (fun hy =>
      Finset.mem_filter.mpr (And.intro hy (le_trans ge w.choose_spec.2))))

/-- A partial ranking below all already assigned levels. -/
def Inside (u : Finset X) (f : X -> Nat) : Prop :=
  (forall x, Membership.mem u x -> forall y, Membership.mem u y -> p.strict x y -> f x < f y) /\
  (forall x, Membership.mem u x -> forall s, p.demand x s ->
    exists y, Membership.mem s y /\ (Membership.mem u y -> f x <= f y))

/-- Put a whole layer one unit above the remaining ranking. -/
theorem extend [DecidableEq X] {u t : Finset X} (layer : Layer p u t)
    {f : X -> Nat} (rest : Inside p (u \ t) f) :
    Inside p u (fun x => if Membership.mem t x then u.sup f + 1 else f x) := by
  have below (x : X) (hx : Membership.mem u x) : f x < u.sup f + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := f) hx)
  constructor
  . intro x hx y hy edge
    have out : Not (Membership.mem t x) := fun tx => layer.2.2.1 x tx y hy edge
    dsimp only
    rw [if_neg out]
    by_cases ty : Membership.mem t y
    . rw [if_pos ty]
      exact below x hx
    . rw [if_neg ty]
      exact rest.1 x (Finset.mem_sdiff.mpr (And.intro hx out))
        y (Finset.mem_sdiff.mpr (And.intro hy ty)) edge
  . intro x hx s demand
    by_cases tx : Membership.mem t x
    . have w := layer.2.2.2 x tx s demand
      refine Exists.intro w.choose (And.intro w.choose_spec.1 ?_)
      intro hy
      dsimp only
      rw [if_pos tx,if_pos (w.choose_spec.2 hy)]
    . have w := rest.2 x (Finset.mem_sdiff.mpr (And.intro hx tx)) s demand
      refine Exists.intro w.choose (And.intro w.choose_spec.1 ?_)
      intro hy
      dsimp only
      rw [if_neg tx]
      by_cases ty : Membership.mem t w.choose
      . rw [if_pos ty]
        exact le_of_lt (below x hx)
      . rw [if_neg ty]
        exact w.choose_spec.2 (Finset.mem_sdiff.mpr (And.intro hy ty))

/-- Any nonempty stuck subset rules out a ranking. Conversely, if there
is no such subset, natural levels suffice. -/
theorem realizable [Fintype X] :
    (exists f : X -> Nat, Fits p f) <->
      forall u : Finset X, u.Nonempty -> exists t, Layer p u t := by
  classical
  constructor
  . intro sol
    exact highest p sol.choose_spec
  . intro peel
    have solve (u : Finset X) : exists f, Inside p u f := by
      induction u using Finset.strongInductionOn with
      | _ u ih =>
        by_cases hu : u.Nonempty
        . have found := peel u hu
          let t := found.choose
          have layer : Layer p u t := found.choose_spec
          have smaller : u \ t < u := by
            apply lt_of_le_not_ge Finset.sdiff_subset
            intro rev
            have hx := layer.1.choose_spec
            exact (Finset.mem_sdiff.mp (rev (layer.2.1 hx))).2 hx
          have sub := ih (u \ t) smaller
          exact Exists.intro _ (extend p layer sub.choose_spec)
        . refine Exists.intro (fun _ => 0) (And.intro ?_ ?_)
          . intro x hx
            exact False.elim (hu (Exists.intro x hx))
          . intro x hx
            exact False.elim (hu (Exists.intro x hx))
    have full := solve Finset.univ
    refine Exists.intro full.choose (And.intro ?_ ?_)
    . intro x y
      exact full.choose_spec.1 x (Finset.mem_univ x) y (Finset.mem_univ y)
    . intro x s demand
      have w := full.choose_spec.2 x (Finset.mem_univ x) s demand
      exact Exists.intro w.choose (And.intro w.choose_spec.1 (w.choose_spec.2 (Finset.mem_univ _)))

/-- A top has no strict successor in the current subset. -/
def Top (u : Finset X) (x : X) : Prop :=
  forall y, Membership.mem u y -> Not (p.strict x y)

/-- Each top has one demand confined to u. Any top in that demand
was blocked strictly earlier. Other members cannot be in a layer. -/
def Blocked (u : Finset X) (order : X -> Nat) : Prop :=
  forall x, Membership.mem u x -> Top p u x ->
    exists s, p.demand x s /\ forall y, Membership.mem s y ->
      Membership.mem u y /\ (Top p u y -> order y < order x)

/-- A purported layer cannot justify its earliest blocked member. -/
theorem impossible {u : Finset X} (hu : u.Nonempty) {order : X -> Nat}
    (bad : Blocked p u order) (f : X -> S) : Not (Fits p f) := by
  intro fit
  have found := highest p fit u hu
  let t := found.choose
  have layer : Layer p u t := found.choose_spec
  have first := t.exists_min_image order layer.1
  let x := first.choose
  have hx : Membership.mem t x := first.choose_spec.1
  have block := bad x (layer.2.1 hx) (layer.2.2.1 x hx)
  have wit := layer.2.2.2 x hx block.choose block.choose_spec.1
  have b := block.choose_spec.2 wit.choose wit.choose_spec.1
  have hy := wit.choose_spec.2 b.1
  exact (not_lt_of_ge (first.choose_spec.2 wit.choose hy)) (b.2 (layer.2.2.1 wit.choose hy))

/-- If no legal layer exists inside u, eliminate the candidate tops one
by one. A candidate's unmet demand supplies its blocking certificate. -/
theorem recordBlocks (u : Finset X) (stuck : Not (exists t, Layer p u t)) :
    exists order, Blocked p u order := by
  classical
  have go (t : Finset X) (sub : t <= u)
      (tops : forall x, Membership.mem t x -> Top p u x) :
      exists order : X -> Nat, forall x, Membership.mem t x ->
        exists s, p.demand x s /\ forall y, Membership.mem s y ->
          Membership.mem u y /\ (Membership.mem t y -> order y < order x) := by
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      by_cases h : t.Nonempty
      case neg =>
        refine Exists.intro (fun _ => 0) ?_
        intro x hx
        exact False.elim (h (Exists.intro x hx))
      have fail : exists x, Membership.mem t x /\ exists s, p.demand x s /\
          forall y, Membership.mem s y -> Membership.mem u y /\ Not (Membership.mem t y) := by
        by_contra none
        apply stuck
        refine Exists.intro t (And.intro h (And.intro sub (And.intro tops ?_)))
        intro x hx s want
        by_contra missing
        apply none
        refine Exists.intro x (And.intro hx (Exists.intro s (And.intro want ?_)))
        intro y hy
        have no : Not (Membership.mem u y -> Membership.mem t y) :=
          fun f => missing (Exists.intro y (And.intro hy f))
        exact And.intro (of_not_not (fun out => no (fun inside => False.elim (out inside))))
          (fun inside => no (fun _ => inside))
      let z := fail.choose
      have hz : Membership.mem t z := fail.choose_spec.1
      have head := fail.choose_spec.2
      have tail := ih (t.erase z) (Finset.erase_ssubset hz)
        (le_trans (Finset.erase_subset _ _) sub)
        (fun x hx => tops x (Finset.mem_of_mem_erase hx))
      let f := tail.choose
      refine Exists.intro (fun x => if x = z then 0 else f x + 1) ?_
      intro x hx
      by_cases eq : x = z
      . subst x
        refine Exists.intro head.choose (And.intro head.choose_spec.1 ?_)
        intro y hy
        have b := head.choose_spec.2 y hy
        exact And.intro b.1 (fun ty => False.elim (b.2 ty))
      . have row := tail.choose_spec x (Finset.mem_erase.mpr (And.intro eq hx))
        refine Exists.intro row.choose (And.intro row.choose_spec.1 ?_)
        intro y hy
        have b := row.choose_spec.2 y hy
        refine And.intro b.1 ?_
        intro ty
        dsimp only
        rw [if_neg eq]
        by_cases yz : y = z
        . rw [if_pos yz]
          exact Nat.zero_lt_succ _
        . rw [if_neg yz]
          exact Nat.succ_lt_succ (b.2 (Finset.mem_erase.mpr (And.intro yz ty)))
  have all := go (u.filter (Top p u)) (Finset.filter_subset _ _)
    (fun _ hx => (Finset.mem_filter.mp hx).2)
  refine Exists.intro all.choose ?_
  intro x hx top
  have row := all.choose_spec x (Finset.mem_filter.mpr (And.intro hx top))
  refine Exists.intro row.choose (And.intro row.choose_spec.1 ?_)
  intro y hy
  have b := row.choose_spec.2 y hy
  exact And.intro b.1 (fun topY => b.2 (Finset.mem_filter.mpr (And.intro b.1 topY)))

/-- On a finite system, every impossibility has a blocked-subset certificate. -/
theorem certificate [Fintype X] :
    Not (exists f : X -> Nat, Fits p f) <->
      exists u : Finset X, u.Nonempty /\ exists order, Blocked p u order := by
  classical
  constructor
  . intro no
    by_contra missing
    apply no
    apply (realizable p).mpr
    intro u hu
    by_contra stuck
    exact missing (Exists.intro u (And.intro hu (recordBlocks p u stuck)))
  . intro cert sol
    have blocked := cert.choose_spec.2
    exact impossible p cert.choose_spec.1 blocked.choose_spec sol.choose sol.choose_spec

/-- One comparison between two nonempty collections of observed levels. -/
structure Comparison (X : Type) where
  chosen : Finset X
  rival : Finset X
  left : chosen.Nonempty
  right : rival.Nonempty

variable {I : Type} (edge : X -> X -> Prop) (menu : I -> Comparison X)

def belowMax (c : Comparison X) (f : X -> S) : Prop :=
  (c.chosen.image f).max' (c.left.image f) <= (c.rival.image f).max' (c.right.image f)

/-- Retain complete comparisons selected by their indices. -/
def problem (use : I -> Prop) : Rules X where
  strict := edge
  demand x s := exists i, use i /\ Membership.mem (menu i).chosen x /\ (menu i).rival = s

def Answers (use : I -> Prop) (f : X -> S) : Prop :=
  (forall x y, edge x y -> f x < f y) /\
  (forall i, use i -> belowMax (menu i) f)

/-- The per-level witness demands exactly encode weak comparisons of maxima. -/
theorem encode (use : I -> Prop) (f : X -> S) :
    Answers edge menu use f <-> Fits (problem edge menu use) f := by
  constructor
  . intro ok
    refine And.intro ok.1 ?_
    intro x s demand
    let i := demand.choose
    have h := demand.choose_spec
    have hx := Finset.mem_image_of_mem f h.2.1
    have bound := le_trans ((menu i).chosen.image f |>.le_max' (f x) hx) (ok.2 i h.1)
    have hit := Finset.mem_image.mp ((menu i).rival.image f |>.max'_mem ((menu i).right.image f))
    refine Exists.intro hit.choose (And.intro ?_ ?_)
    . rw [<- h.2.2]
      exact hit.choose_spec.1
    . exact le_trans bound (le_of_eq hit.choose_spec.2.symm)
  . intro fit
    refine And.intro fit.1 ?_
    intro i hi
    have hit := Finset.mem_image.mp ((menu i).chosen.image f |>.max'_mem ((menu i).left.image f))
    have witness := fit.2 hit.choose (menu i).rival
      (Exists.intro i (And.intro hi (And.intro hit.choose_spec.1 rfl)))
    exact le_trans (le_of_eq hit.choose_spec.2.symm) (le_trans witness.choose_spec.2
      (((menu i).rival.image f).le_max' _ (Finset.mem_image_of_mem f witness.choose_spec.1)))

/-- Any two distinct nodes of the same axis must be strictly comparable.
The same finite level universe and strict requirements are retained.
At most three whole comparisons then suffice to refute feasibility. -/
theorem threeComparisons [Fintype X] (axis : X -> Fin 3)
    (chain : forall x y, axis x = axis y -> x = y \/ edge x y \/ edge y x)
    (no : Not (exists f : X -> Nat, Answers edge menu (fun _ => True) f)) :
    exists keep : Finset I, keep.card <= 3 /\
      forall (T : Type) [LinearOrder T] (g : X -> T),
        Not (Answers edge menu (Membership.mem keep) g) := by
  classical
  let base := problem edge menu (fun _ => True)
  have denied : Not (exists f : X -> Nat, Fits base f) := by
    intro h
    exact no (Exists.intro h.choose ((encode edge menu _ _).mpr h.choose_spec))
  have cert := (certificate base).mp denied
  let u := cert.choose
  have bad := cert.choose_spec.2.choose_spec
  let tops := u.filter (Top base u)
  have size : tops.card <= 3 := by
    have small : tops.card <= (Finset.univ : Finset (Fin 3)).card := by
      apply Finset.card_le_card_of_injOn axis
      . exact fun x _ => Finset.mem_univ (axis x)
      . intro x hx y hy same
        have a := Finset.mem_filter.mp hx
        have b := Finset.mem_filter.mp hy
        exact (chain x y same).elim id (fun rel => rel.elim
          (fun lt => False.elim (a.2 y b.1 lt)) (fun gt => False.elim (b.2 x a.1 gt)))
    exact le_trans small (by decide)
  have block (x : {x // Membership.mem tops x}) :=
    bad x.val (Finset.mem_filter.mp x.property).1 (Finset.mem_filter.mp x.property).2
  let pick := fun x => (block x).choose_spec.1.choose
  let keep := tops.attach.image pick
  refine Exists.intro keep (And.intro (le_trans Finset.card_image_le ?_) ?_)
  . rw [Finset.card_attach]
    exact size
  intro T inst g ans
  let sub := problem edge menu (Membership.mem keep)
  have sameBlock : Blocked sub u cert.choose_spec.2.choose := by
    intro x hx top
    let z := Subtype.mk x (show Membership.mem tops x from
      Finset.mem_filter.mpr (And.intro hx top))
    have c := (block z).choose_spec
    refine Exists.intro (block z).choose (And.intro ?_ c.2)
    exact Exists.intro (pick z) (And.intro
      (Finset.mem_image_of_mem pick (Finset.mem_attach tops z)) c.1.choose_spec.2)
  exact impossible sub cert.choose_spec.1 sameBlock g ((encode edge menu _ g).mp ans)

end Connections.ScalePeeling
