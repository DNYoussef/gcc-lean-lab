import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum

/-! Safe cuts and balanced selection for three scores on finite menus. -/

namespace Connections.Atlas

structure Score where
  err : Real
  work : Real
  size : Real

def Below (a b : Score) :=
  a.err <= b.err /\ a.work <= b.work /\ a.size <= b.size

def Beats (a b : Score) :=
  Below a b /\ (a.err < b.err \/ a.work < b.work \/ a.size < b.size)

theorem extend {a b c : Score} (h : Beats a b) (g : Below b c) : Beats a c := by
  refine And.intro (And.intro (h.1.1.trans g.1)
    (And.intro (h.1.2.1.trans g.2.1) (h.1.2.2.trans g.2.2))) ?_
  rcases h.2 with e | w | s
  . exact Or.inl (e.trans_le g.1)
  . exact Or.inr (Or.inl (w.trans_le g.2.1))
  . exact Or.inr (Or.inr (s.trans_le g.2.2))

variable {X : Type} (f : X -> Score)

noncomputable def gate (menu : Finset X) (valid : X -> Prop) (limit : Real) : Finset X := by
  classical
  exact menu.filter (fun x => valid x /\ (f x).err <= limit)

def Front (s : Finset X) (x : X) :=
  Membership.mem s x /\ forall y, Membership.mem s y -> Not (Beats (f y) (f x))

-- s is the eligible menu. k contains the eligible settings kept.
/-- A retained witness strictly beating a common lower bound preserves every frontier identity. -/
theorem preserve {s k : Finset X} (sub : forall x, Membership.mem k x -> Membership.mem s x)
    (w : X) (kept : Membership.mem k w) (bound : Score) (strict : Beats (f w) bound)
    (cert : forall x, Membership.mem s x -> Not (Membership.mem k x) -> Below bound (f x))
    (x : X) : Front f s x <-> Front f k x := by
  have hit := fun z hz out => extend strict (cert z hz out)
  constructor
  . intro h
    exact And.intro (by by_contra out; exact h.2 w (sub w kept) (hit x h.1 out))
      (fun y hy => h.2 y (sub y hy))
  . intro h
    refine And.intro (sub x h.1) ?_
    intro y hy beats
    by_cases mem : Membership.mem k y
    . exact h.2 y mem beats
    . exact h.2 w kept (extend (hit y hy mem) beats.1)

structure Scale where
  e : Real -> Real
  w : Real -> Real
  s : Real -> Real
  he : StrictMono e
  hw : StrictMono w
  hs : StrictMono s

variable (p : Scale)
noncomputable def worst (x : X) :=
  max (p.e (f x).err) (max (p.w (f x).work) (p.s (f x).size))
noncomputable def total (x : X) :=
  p.e (f x).err + p.w (f x).work + p.s (f x).size

def Pick (s : Finset X) (x : X) :=
  Membership.mem s x /\ forall y, Membership.mem s y ->
    worst f p x <= worst f p y /\
    (worst f p y = worst f p x -> total f p x <= total f p y)

/-- First minimize the largest scaled score, then the sum among its minimizers. -/
theorem existsPick {s : Finset X} (h : s.Nonempty) : exists x, Pick f p s x := by
  classical
  have a := s.exists_min_image (worst f p) h
  let t := s.filter (fun x => worst f p x = worst f p a.choose)
  have ha : t.Nonempty :=
    Exists.intro a.choose (Finset.mem_filter.mpr (And.intro a.choose_spec.1 rfl))
  have b := t.exists_min_image (total f p) ha
  have hb := Finset.mem_filter.mp b.choose_spec.1
  refine Exists.intro b.choose (And.intro hb.1 ?_)
  intro y hy
  refine And.intro (hb.2.trans_le (a.choose_spec.2 y hy)) ?_
  intro eq
  exact b.choose_spec.2 y (Finset.mem_filter.mpr (And.intro hy (eq.trans hb.2)))

/-- A strict improvement lowers the sum without increasing the maximum. -/
theorem efficient {s : Finset X} {x : X} (h : Pick f p s x) : Front f s x := by
  refine And.intro h.1 ?_
  intro y hy g
  have e := p.he.monotone g.1.1
  have w := p.hw.monotone g.1.2.1
  have z := p.hs.monotone g.1.2.2
  have le : worst f p y <= worst f p x := max_le_max e (max_le_max w z)
  have k := h.2 y hy
  apply not_lt_of_ge (k.2 (le_antisymm le k.1))
  unfold total
  rcases g.2 with he | hw | hs
  . exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (p.he he) w) z
  . exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt e (p.hw hw)) z
  . exact add_lt_add_of_le_of_lt (add_le_add e w) (p.hs hs)

/-- Every nonempty validity and error gate admits an efficient balanced choice. -/
theorem recommend (menu : Finset X) (valid : X -> Prop) (limit : Real)
    (h : (gate f menu valid limit).Nonempty) :
    exists x, valid x /\ (f x).err <= limit /\ Pick f p (gate f menu valid limit) x /\
      Front f (gate f menu valid limit) x := by
  classical
  have a := existsPick f p h
  have ok := a.choose_spec.1
  unfold gate at ok
  have pass := (Finset.mem_filter.mp ok).2
  exact Exists.intro a.choose (And.intro pass.1 (And.intro pass.2
    (And.intro a.choose_spec (efficient f p a.choose_spec))))

/-- Improving work alone suffices when both other coordinates match. -/
theorem sample : Beats (Score.mk 1 4 3) (Score.mk 1 5 3) := by
  norm_num [Beats, Below]

end Connections.Atlas
