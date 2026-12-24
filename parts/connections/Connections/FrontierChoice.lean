import Connections.ChoiceBounds

/-! The passing frontier, finite witnesses and the limits of worst-score selection. -/
namespace Connections.FrontierChoice
open Atlas

/-- Apply to the raw data only after testing validity and the raw error limit. -/
noncomputable def scored (floor : Real) (a : Score) : Score :=
  Score.mk (max floor a.err) a.work a.size

/-- Each strict improvement by b over a must cost a different coordinate. -/
def Trade (a b : Score) :=
  (b.err < a.err -> a.work < b.work \/ a.size < b.size) /\
  (b.work < a.work -> a.err < b.err \/ a.size < b.size) /\
  (b.size < a.size -> a.err < b.err \/ a.work < b.work)

theorem tradeIff (a b : Score) : Trade a b <-> Not (Beats b a) := by
  constructor
  . intro t h
    have e := not_lt_of_ge h.1.1
    have w := not_lt_of_ge h.1.2.1
    have s := not_lt_of_ge h.1.2.2
    rcases h.2 with he | hw | hs
    . exact (t.1 he).elim w s
    . exact (t.2.1 hw).elim e s
    . exact (t.2.2 hs).elim e w
  intro h
  unfold Trade
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro e
    by_cases w : a.work < b.work
    . exact Or.inl w
    apply Or.inr
    apply lt_of_not_ge
    intro s
    exact h (And.intro (And.intro e.le (And.intro (le_of_not_gt w) s)) (Or.inl e))
  . intro w
    by_cases e : a.err < b.err
    . exact Or.inl e
    apply Or.inr
    apply lt_of_not_ge
    intro s
    exact h (And.intro (And.intro (le_of_not_gt e) (And.intro w.le s)) (Or.inr (Or.inl w)))
  . intro s
    by_cases e : a.err < b.err
    . exact Or.inl e
    apply Or.inr
    apply lt_of_not_ge
    intro w
    exact h (And.intro (And.intro (le_of_not_gt e) (And.intro w s.le)) (Or.inr (Or.inr s)))

variable {X : Type} (f : X -> Score)

/-- This statement is independent of how the final choice is made on the frontier. -/
theorem passing (menu : Finset X) (valid : X -> Prop) (limit floor : Real) (x : X) :
    Front (fun i => scored floor (f i)) (gate f menu valid limit) x <->
    Membership.mem menu x /\ valid x /\ (f x).err <= limit /\
    forall y, Membership.mem menu y -> valid y -> (f y).err <= limit ->
      Trade (scored floor (f x)) (scored floor (f y)) := by
  classical
  simp only [Front, gate, Finset.mem_filter, tradeIff, and_assoc, and_imp]

/-- An eligible nonfrontier card has a strictly dominating *frontier* witness.
Choose efficiently from its strict dominators, then use transitivity. -/
theorem witness (s : Finset X) (x : X) (hx : Membership.mem s x)
    (out : Not (Front f s x)) :
    exists y, Front f s y /\ Beats (f y) (f x) := by
  classical
  let t := s.filter (fun j => Beats (f j) (f x))
  have ne : t.Nonempty := by
    by_contra empty
    apply out
    refine And.intro hx ?_
    intro j hj hit
    exact empty (Exists.intro j (Finset.mem_filter.mpr (And.intro hj hit)))
  let p := Scale.mk id id id strictMono_id strictMono_id strictMono_id
  have pick := existsPick f p ne
  have good := efficient f p pick.choose_spec
  have h := Finset.mem_filter.mp good.1
  refine Exists.intro pick.choose (And.intro (And.intro h.1 ?_) h.2)
  intro j hj beats
  have jt : Membership.mem t j :=
    Finset.mem_filter.mpr (And.intro hj (extend beats h.2.1))
  exact good.2 j jt beats

/-- The first two tie-break entries may be any functions of the recognized
triple. The last three entries distinguish every pair of different triples. -/
def key (worst sum : Score -> Real) (a : Score) :=
  (worst a, sum a, a.work, a.size, a.err)

theorem fullTie (worst sum : Score -> Real) (a b : Score) :
    key worst sum a = key worst sum b <-> a = b := by
  constructor
  . intro h
    simp only [key, Prod.mk.injEq] at h
    cases a
    cases b
    simp only at h
    rw [h.2.2.1, h.2.2.2.1, h.2.2.2.2]
  . intro h
    rw [h]

/-- Reducing raw error inside the floor can leave the full triple unchanged. -/
theorem floorTie (a b : Score) (d : Real) (ha : a.err <= d) (hb : b.err <= d)
    (hw : a.work = b.work) (hs : a.size = b.size) :
    scored d a = scored d b := by
  simp only [scored, max_eq_left ha, max_eq_left hb, hw, hs]

/-- Three already-normalized triples. All have worst loss one,
although the first strictly dominates the second. -/
theorem worstAlone :
    let a := Score.mk 0 1 0
    let b := Score.mk (1/2) 1 0
    let c := Score.mk 1 0 0
    let loss := fun t : Score => max t.err (max t.work t.size)
    Beats a b /\ loss a = 1 /\ loss b = 1 /\ loss c = 1 := by
  norm_num [Beats,Below]

end Connections.FrontierChoice
