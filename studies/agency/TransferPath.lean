import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace TransferPath

structure Split where
  x : Real
  y : Real
  z : Real

structure Box where
  lo : Split
  hi : Split

structure Box.Holds (b : Box) (total : Real) (p : Split) : Prop where
  sum : p.x + p.y + p.z = total
  xlo : b.lo.x <= p.x
  xhi : p.x <= b.hi.x
  ylo : b.lo.y <= p.y
  yhi : p.y <= b.hi.y
  zlo : b.lo.z <= p.z
  zhi : p.z <= b.hi.z

structure Box.Consistent (b : Box) (total : Real) : Prop where
  x : b.lo.x <= b.hi.x
  y : b.lo.y <= b.hi.y
  z : b.lo.z <= b.hi.z
  lo : b.lo.x + b.lo.y + b.lo.z <= total
  hi : total <= b.hi.x + b.hi.y + b.hi.z

noncomputable def Box.tight (b : Box) (total : Real) : Box :=
  Box.mk
    (Split.mk (max b.lo.x (total - b.hi.y - b.hi.z))
      (max b.lo.y (total - b.hi.z - b.hi.x))
      (max b.lo.z (total - b.hi.x - b.hi.y)))
    (Split.mk (min b.hi.x (total - b.lo.y - b.lo.z))
      (min b.hi.y (total - b.lo.z - b.lo.x))
      (min b.hi.z (total - b.lo.x - b.lo.y)))

private theorem choose_first (b : Box) (total x : Real)
    (hy : b.lo.y <= b.hi.y) (hz : b.lo.z <= b.hi.z) :
    (exists p, b.Holds total p /\ p.x = x) <->
      (b.tight total).lo.x <= x /\ x <= (b.tight total).hi.x := by
  simp only [Box.tight, max_le_iff, le_min_iff]
  constructor
  . intro h
    cases h with
    | intro p hp =>
      have h := hp.1
      rw [<- hp.2]
      exact And.intro (And.intro h.xlo (by linarith [h.sum, h.yhi, h.zhi]))
        (And.intro h.xhi (by linarith [h.sum, h.ylo, h.zlo]))
  intro h
  let y := max b.lo.y (total - x - b.hi.z)
  have ylo : b.lo.y <= y := le_max_left _ _
  have yhi : y <= b.hi.y := max_le hy (by linarith [h.1.2])
  have zlo : b.lo.z <= total - x - y := by
    have bound : y <= total - x - b.lo.z :=
      max_le (by linarith [h.2.2]) (by linarith)
    linarith
  have zhi : total - x - y <= b.hi.z := by
    have bound : total - x - b.hi.z <= y := le_max_right _ _
    linarith
  refine Exists.intro (Split.mk x y (total - x - y)) (And.intro ?_ rfl)
  exact Box.Holds.mk (by change x + y + (total - x - y) = total; linarith) h.1.1 h.2.1
    ylo yhi zlo zhi

theorem box_feasible (b : Box) (total : Real) :
    (exists p, b.Holds total p) <-> b.Consistent total := by
  constructor
  . intro h
    cases h with
    | intro p hp =>
      exact Box.Consistent.mk (hp.xlo.trans hp.xhi) (hp.ylo.trans hp.yhi)
        (hp.zlo.trans hp.zhi) (by linarith [hp.sum, hp.xlo, hp.ylo, hp.zlo])
        (by linarith [hp.sum, hp.xhi, hp.yhi, hp.zhi])
  intro c
  have h : (b.tight total).lo.x <= (b.tight total).hi.x := by
    simp only [Box.tight, max_le_iff, le_min_iff]
    exact And.intro (And.intro c.x (by linarith [c.hi]))
      (And.intro (by linarith [c.lo]) (by linarith [c.y, c.z]))
  cases (choose_first b total (b.tight total).lo.x c.y c.z).mpr (And.intro le_rfl h) with
  | intro p hp => exact Exists.intro p hp.1

private def Split.cycle (p : Split) : Split := Split.mk p.y p.z p.x

private def Box.cycle (b : Box) : Box := Box.mk b.lo.cycle b.hi.cycle

private theorem holds_cycle (b : Box) (total : Real) (p : Split) :
    b.cycle.Holds total p.cycle <-> b.Holds total p := by
  constructor <;> intro h
  . have s : p.y + p.z + p.x = total := h.sum
    exact Box.Holds.mk (by linarith) h.zlo h.zhi h.xlo h.xhi h.ylo h.yhi
  . have s : p.y + p.z + p.x = total := by linarith [h.sum]
    exact Box.Holds.mk s h.ylo h.yhi h.zlo h.zhi h.xlo h.xhi

theorem coordinate_ranges (b : Box) (total t : Real) (c : b.Consistent total) :
    ((exists p, b.Holds total p /\ p.x = t) <->
      (b.tight total).lo.x <= t /\ t <= (b.tight total).hi.x) /\
    ((exists p, b.Holds total p /\ p.y = t) <->
      (b.tight total).lo.y <= t /\ t <= (b.tight total).hi.y) /\
    ((exists p, b.Holds total p /\ p.z = t) <->
      (b.tight total).lo.z <= t /\ t <= (b.tight total).hi.z) := by
  refine And.intro (choose_first b total t c.y c.z) (And.intro ?_ ?_)
  . change (exists p, b.Holds total p /\ p.y = t) <->
      (b.cycle.tight total).lo.x <= t /\ t <= (b.cycle.tight total).hi.x
    rw [<- choose_first b.cycle total t c.z c.x]
    constructor <;> intro h
    . cases h with
      | intro p hp =>
        exact Exists.intro p.cycle (And.intro ((holds_cycle b total p).mpr hp.1) hp.2)
    . cases h with
      | intro p hp =>
        exact Exists.intro p.cycle.cycle
          (And.intro ((holds_cycle b total p.cycle.cycle).mp hp.1) hp.2)
  . change (exists p, b.Holds total p /\ p.z = t) <->
      (b.cycle.cycle.tight total).lo.x <= t /\ t <= (b.cycle.cycle.tight total).hi.x
    rw [<- choose_first b.cycle.cycle total t c.x c.y]
    constructor <;> intro h
    . cases h with
      | intro p hp =>
        exact Exists.intro p.cycle.cycle (And.intro
          ((holds_cycle b.cycle total p.cycle).mpr ((holds_cycle b total p).mpr hp.1)) hp.2)
    . cases h with
      | intro p hp =>
        exact Exists.intro p.cycle (And.intro
          ((holds_cycle b total p.cycle).mp ((holds_cycle b.cycle total p.cycle.cycle).mp hp.1))
          hp.2)

-- A band contains all changes allowed by one common per-account cap.
noncomputable def band (p : Split) (cap : Real) : Box :=
  Box.mk (Split.mk (p.x - cap) (p.y - cap) (p.z - cap))
    (Split.mk (p.x + cap) (p.y + cap) (p.z + cap))

noncomputable def Box.expand (b : Box) (cap : Real) : Box :=
  Box.mk (band b.lo cap).lo (band b.hi cap).hi

noncomputable def Box.meet (a b : Box) : Box :=
  Box.mk (Split.mk (max a.lo.x b.lo.x) (max a.lo.y b.lo.y) (max a.lo.z b.lo.z))
    (Split.mk (min a.hi.x b.hi.x) (min a.hi.y b.hi.y) (min a.hi.z b.hi.z))

theorem holds_meet (a b : Box) (total : Real) (p : Split) :
    (a.meet b).Holds total p <-> a.Holds total p /\ b.Holds total p := by
  constructor
  . intro h
    exact And.intro
      (Box.Holds.mk h.sum (max_le_iff.mp h.xlo).1 (le_min_iff.mp h.xhi).1
        (max_le_iff.mp h.ylo).1 (le_min_iff.mp h.yhi).1
        (max_le_iff.mp h.zlo).1 (le_min_iff.mp h.zhi).1)
      (Box.Holds.mk h.sum (max_le_iff.mp h.xlo).2 (le_min_iff.mp h.xhi).2
        (max_le_iff.mp h.ylo).2 (le_min_iff.mp h.yhi).2
        (max_le_iff.mp h.zlo).2 (le_min_iff.mp h.zhi).2)
  intro h
  exact Box.Holds.mk h.1.sum (max_le h.1.xlo h.2.xlo) (le_min h.1.xhi h.2.xhi)
    (max_le h.1.ylo h.2.ylo) (le_min h.1.yhi h.2.yhi)
    (max_le h.1.zlo h.2.zlo) (le_min h.1.zhi h.2.zhi)

private theorem max_sum_le (a b c d e f v : Real)
    (abc : a + b + c <= v) (abf : a + b + f <= v)
    (aec : a + e + c <= v) (aef : a + e + f <= v)
    (dbc : d + b + c <= v) (dbf : d + b + f <= v)
    (dec : d + e + c <= v) (def' : d + e + f <= v) :
    max a d + max b e + max c f <= v := by
  simp only [max_def]
  split <;> split <;> split <;> assumption

private theorem le_min_sum (a b c d e f v : Real)
    (abc : v <= a + b + c) (abf : v <= a + b + f)
    (aec : v <= a + e + c) (aef : v <= a + e + f)
    (dbc : v <= d + b + c) (dbf : v <= d + b + f)
    (dec : v <= d + e + c) (def' : v <= d + e + f) :
    v <= min a d + min b e + min c f := by
  simp only [min_def]
  split <;> split <;> split <;> assumption

theorem edge_preimage (b : Box) (total cap : Real) (p : Split)
    (capOk : 0 <= cap) (psum : p.x + p.y + p.z = total) :
    (exists q, b.Holds total q /\ (band p cap).Holds total q) <->
    b.Consistent total /\ ((b.tight total).expand cap).Holds total p := by
  constructor
  . intro h
    cases h with
    | intro q hq =>
      have c := (box_feasible b total).mp (Exists.intro q hq.1)
      have x := (coordinate_ranges b total q.x c).1.mp (Exists.intro q (And.intro hq.1 rfl))
      have y := (coordinate_ranges b total q.y c).2.1.mp (Exists.intro q (And.intro hq.1 rfl))
      have z := (coordinate_ranges b total q.z c).2.2.mp (Exists.intro q (And.intro hq.1 rfl))
      refine And.intro c (Box.Holds.mk psum ?_ ?_ ?_ ?_ ?_ ?_)
      . exact sub_le_iff_le_add.mpr (x.1.trans hq.2.xhi)
      . exact sub_le_iff_le_add.mp (hq.2.xlo.trans x.2)
      . exact sub_le_iff_le_add.mpr (y.1.trans hq.2.yhi)
      . exact sub_le_iff_le_add.mp (hq.2.ylo.trans y.2)
      . exact sub_le_iff_le_add.mpr (z.1.trans hq.2.zhi)
      . exact sub_le_iff_le_add.mp (hq.2.zlo.trans z.2)
  intro h
  have c := h.1
  have xl : max b.lo.x (total - b.hi.y - b.hi.z) <= p.x + cap :=
    sub_le_iff_le_add.mp h.2.xlo
  have yl : max b.lo.y (total - b.hi.z - b.hi.x) <= p.y + cap :=
    sub_le_iff_le_add.mp h.2.ylo
  have zl : max b.lo.z (total - b.hi.x - b.hi.y) <= p.z + cap :=
    sub_le_iff_le_add.mp h.2.zlo
  have xu : p.x - cap <= min b.hi.x (total - b.lo.y - b.lo.z) :=
    sub_le_iff_le_add.mpr h.2.xhi
  have yu : p.y - cap <= min b.hi.y (total - b.lo.z - b.lo.x) :=
    sub_le_iff_le_add.mpr h.2.yhi
  have zu : p.z - cap <= min b.hi.z (total - b.lo.x - b.lo.y) :=
    sub_le_iff_le_add.mpr h.2.zhi
  rw [max_le_iff] at xl yl zl
  rw [le_min_iff] at xu yu zu
  have x : max b.lo.x (p.x - cap) <= min b.hi.x (p.x + cap) :=
    max_le (le_min c.x xl.1) (le_min xu.1 (by linarith))
  have y : max b.lo.y (p.y - cap) <= min b.hi.y (p.y + cap) :=
    max_le (le_min c.y yl.1) (le_min yu.1 (by linarith))
  have z : max b.lo.z (p.z - cap) <= min b.hi.z (p.z + cap) :=
    max_le (le_min c.z zl.1) (le_min zu.1 (by linarith))
  have lo := max_sum_le b.lo.x b.lo.y b.lo.z (p.x - cap) (p.y - cap) (p.z - cap)
    total c.lo (by linarith only [zu.2]) (by linarith only [yu.2])
    (by linarith only [xl.1, capOk, psum]) (by linarith only [xu.2])
    (by linarith only [yl.1, capOk, psum]) (by linarith only [zl.1, capOk, psum])
    (by linarith only [capOk, psum])
  have hi := le_min_sum b.hi.x b.hi.y b.hi.z (p.x + cap) (p.y + cap) (p.z + cap)
    total c.hi (by linarith only [zl.2]) (by linarith only [yl.2])
    (by linarith only [xu.1, capOk, psum]) (by linarith only [xl.2])
    (by linarith only [yu.1, capOk, psum]) (by linarith only [zu.1, capOk, psum])
    (by linarith only [capOk, psum])
  cases (box_feasible (b.meet (band p cap)) total).mpr (Box.Consistent.mk x y z lo hi) with
  | intro q hq => exact Exists.intro q ((holds_meet b (band p cap) total q).mp hq)

namespace OptionBox

def Holds (o : Option Box) (total : Real) (p : Split) : Prop :=
  match o with
  | none => False
  | some b => b.Holds total p

noncomputable def checked (total : Real) (o : Option Box) : Option Box := by
  classical
  exact o.bind (fun b => if b.Consistent total then some b else none)

theorem holds_checked (total : Real) (o : Option Box) (p : Split) :
    Holds (checked total o) total p <-> Holds o total p := by
  classical
  cases o with
  | none => rfl
  | some b =>
    by_cases h : b.Consistent total
    . simp only [checked, Option.bind_some, if_pos h]
    . simp only [checked, Option.bind_some, if_neg h, Holds, false_iff]
      intro hp
      exact h ((box_feasible b total).mp (Exists.intro p hp))

noncomputable def predecessor (total cap : Real) (o : Option Box) : Option Box :=
  (checked total o).map (fun b => (b.tight total).expand cap)

theorem holds_predecessor (total cap : Real) (o : Option Box) (p : Split)
    (capOk : 0 <= cap) (psum : p.x + p.y + p.z = total) :
    Holds (predecessor total cap o) total p <->
      exists q, Holds o total q /\ (band p cap).Holds total q := by
  classical
  cases o with
  | none => simp [predecessor, checked, Holds]
  | some b =>
    simp only [Holds, edge_preimage b total cap p capOk psum]
    by_cases h : b.Consistent total <;>
      simp [predecessor, checked, h]

private noncomputable def meet (a b : Option Box) : Option Box :=
  a.bind (fun x => b.map (fun y => x.meet y))

private theorem holds_meet_option (a b : Option Box) (total : Real) (p : Split) :
    Holds (meet a b) total p <-> Holds a total p /\ Holds b total p := by
  cases a <;> cases b <;> simp [meet, Holds, holds_meet]

noncomputable def meetAll (a : Option Box) : {n : Nat} -> (Fin n -> Option Box) -> Option Box
  | 0, _ => a
  | _ + 1, boxes => meetAll (meet a (boxes 0)) (fun i => boxes i.succ)

theorem holds_meetAll (a : Option Box) {n : Nat} (boxes : Fin n -> Option Box)
    (total : Real) (p : Split) :
    Holds (meetAll a boxes) total p <-> Holds a total p /\ forall i, Holds (boxes i) total p := by
  induction n generalizing a with
  | zero => simp [meetAll]
  | succ _ ih => rw [meetAll, ih, holds_meet_option, Fin.forall_fin_succ, and_assoc]

end OptionBox

-- Distinct children denote distinct public extensions, with separate subtrees.
inductive Tree where
  | node (box : Box) (n : Nat) (cap : Fin n -> { c : Real // 0 <= c })
      (child : Fin n -> Tree)

def Tree.policy (total : Real) (tree : Tree) : Split -> Prop :=
  Tree.rec (motive := fun _ => Split -> Prop)
    (fun box n cap _ policies p =>
      box.Holds total p /\ exists next : Fin n -> Split, forall i,
        (band p (cap i).val).Holds total (next i) /\ policies i (next i)) tree

noncomputable def Tree.backward (total : Real) (tree : Tree) : Option Box :=
  Tree.rec (motive := fun _ => Option Box)
    (fun box _ cap _ childBoxes => OptionBox.checked total
      (OptionBox.meetAll (some box) (fun i => OptionBox.predecessor total (cap i).val (childBoxes i)))) tree

theorem backward_exact (total : Real) (tree : Tree) (p : Split) :
    OptionBox.Holds (tree.backward total) total p <-> tree.policy total p := by
  induction tree generalizing p with
  | node box n cap child ih =>
    change OptionBox.Holds (OptionBox.checked total (OptionBox.meetAll (some box)
      (fun i => OptionBox.predecessor total (cap i).val ((child i).backward total)))) total p <->
      box.Holds total p /\ exists next : Fin n -> Split, forall i,
        (band p (cap i).val).Holds total (next i) /\ (child i).policy total (next i)
    rw [OptionBox.holds_checked, OptionBox.holds_meetAll]
    constructor
    . intro h
      have reach (i : Fin n) : exists q,
          (band p (cap i).val).Holds total q /\ (child i).policy total q := by
        have hchild := (OptionBox.holds_predecessor total (cap i).val
          ((child i).backward total) p (cap i).property h.1.sum).mp (h.2 i)
        cases hchild with
        | intro q hq => exact Exists.intro q (And.intro hq.2 ((ih i q).mp hq.1))
      exact And.intro h.1 (Exists.intro (fun i => Classical.choose (reach i))
        (fun i => Classical.choose_spec (reach i)))
    . intro h
      cases h.2 with
      | intro next hn =>
        refine And.intro h.1 (fun i => ?_)
        apply (OptionBox.holds_predecessor total (cap i).val
          ((child i).backward total) p (cap i).property h.1.sum).mpr
        exact Exists.intro (next i) (And.intro ((ih i (next i)).mpr (hn i).2) (hn i).1)

structure Claims where
  individual : Split
  -- A pair claim is indexed by the account outside the pair.
  oppositePair : Split

structure Claims.Holds (v : Claims) (total floor : Real) (p : Split) : Prop where
  sum : p.x + p.y + p.z = total
  individualX : v.individual.x <= p.x
  individualY : v.individual.y <= p.y
  individualZ : v.individual.z <= p.z
  pairYZ : v.oppositePair.x <= p.y + p.z
  pairZX : v.oppositePair.y <= p.z + p.x
  pairXY : v.oppositePair.z <= p.x + p.y
  protectedFloor : floor <= p.z

noncomputable def Claims.asBox (v : Claims) (total floor : Real) : Box :=
  Box.mk (Split.mk v.individual.x v.individual.y (max v.individual.z floor))
    (Split.mk (total - v.oppositePair.x) (total - v.oppositePair.y)
      (total - v.oppositePair.z))

theorem claims_box (v : Claims) (total floor : Real) (p : Split) :
    v.Holds total floor p <-> (v.asBox total floor).Holds total p := by
  constructor
  . intro h
    refine Box.Holds.mk h.sum h.individualX ?_ h.individualY ?_
      (max_le h.individualZ h.protectedFloor) ?_
    . change p.x <= total - v.oppositePair.x
      linarith [h.sum, h.pairYZ]
    . change p.y <= total - v.oppositePair.y
      linarith [h.sum, h.pairZX]
    . change p.z <= total - v.oppositePair.z
      linarith [h.sum, h.pairXY]
  intro h
  have x : p.x <= total - v.oppositePair.x := h.xhi
  have y : p.y <= total - v.oppositePair.y := h.yhi
  have z : p.z <= total - v.oppositePair.z := h.zhi
  exact Claims.Holds.mk h.sum h.xlo h.ylo (max_le_iff.mp h.zlo).1
    (by linarith [h.sum]) (by linarith [h.sum]) (by linarith [h.sum]) (max_le_iff.mp h.zlo).2

theorem OptionBox.checked_empty (total : Real) (o : Option Box) :
    checked total o = none <-> Not (exists p, Holds (checked total o) total p) := by
  classical
  cases o with
  | none => simp [checked, Holds]
  | some b =>
    by_cases h : b.Consistent total
    . simp [checked, h, Holds, box_feasible]
    . simp [checked, h, Holds]

theorem backward_empty (total : Real) (tree : Tree) :
    tree.backward total = none <-> Not (exists p, tree.policy total p) := by
  rw [<- exists_congr (fun p => backward_exact total tree p)]
  cases tree with
  | node box n cap child => exact OptionBox.checked_empty total _

end TransferPath

#print axioms TransferPath.claims_box
#print axioms TransferPath.coordinate_ranges
#print axioms TransferPath.edge_preimage
#print axioms TransferPath.backward_exact
#print axioms TransferPath.backward_empty

