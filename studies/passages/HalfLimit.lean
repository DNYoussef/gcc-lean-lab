import HalfConclusion

/- Number five regular tetrahedra in any order. Count a pair if it has
   any common corner. No separation, orientation or labeling of its
   four vertices is assumed. This includes all labeled assemblies. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Placement.Unlabeled
open Synergetics

abbrev Family := Fin 5 -> Piece
abbrev Idx := Fin 5
variable {f : Family} {r : Real} {i j k : Idx} {x y : Point}

def Has (f : Family) (i : Idx) (x : Point) : Prop := exists n, f i n = x
def Joint (f : Family) (i j : Idx) (x : Point) : Prop := Has f i x /\ Has f j x
def Linked (f : Family) (i j : Idx) : Prop := exists x, Joint f i j x
def NoThree (f : Family) : Prop :=
  forall i j k x, Ne i j -> Ne i k -> Ne j k -> Joint f i j x -> Not (Has f k x)

theorem Joint.rev (q : Joint f i j x) : Joint f j i x := And.symm q
theorem distinct (h : NoThree f) (q : Joint f i j x) (w : Has f k y)
    (ij : Ne i j) (ik : Ne i k) (jk : Ne j k) : Ne x y := by
  rintro rfl
  exact h i j k x ij ik jk q w

theorem edge {p : Piece} (h : Regular p r) {s t : Fin 4} (diff : Ne s t) :
    edgeSq (p s) (p t) = r := by
  fin_cases s <;> fin_cases t
  all_goals try exact absurd rfl diff
  all_goals first
    | exact h.e01
    | exact h.e20
    | exact h.e30
    | exact h.e23
    | exact h.e13
    | exact h.e12
    | rw [Four.flipEdge]; first
      | exact h.e01
      | exact h.e20
      | exact h.e30
      | exact h.e23
      | exact h.e13
      | exact h.e12

theorem spacing (reg : forall m, Regular (f m) r) (h : NoThree f)
    (q : Joint f i j x) (w : Joint f i k y)
    (ij : Ne i j) (ik : Ne i k) (jk : Ne j k) : edgeSq x y = r := by
  have apart := distinct h q w.2 ij ik jk
  have e := q.1
  have g := w.1
  cases e
  rename_i s hs
  cases g
  rename_i t ht
  rw [<- hs,<- ht]
  exact edge (reg i) (fun st => apart (hs.symm.trans ((congrArg (f i) st).trans ht)))

theorem frame {A B C U : Idx} {a b c x y z : Point}
    (reg : forall m, Regular (f m) r) (h : NoThree f)
    (ab : Ne A B) (bc : Ne B C) (ca : Ne C A)
    (au : Ne A U) (bu : Ne B U) (cu : Ne C U)
    (pa : Joint f B C a) (pb : Joint f C A b) (pc : Joint f A B c)
    (px : Joint f A U x) (py : Joint f B U y) (pz : Joint f C U z) :
    Oct r a b c x y z := by
  exact Oct.mk
    (Ne.symm (distinct h pa px.1 bc ab.symm ca))
    (Ne.symm (distinct h pb py.1 ca bc.symm ab))
    (Ne.symm (distinct h pc pz.1 ab ca.symm bc))
    (Four.mk
      (spacing reg h pa.rev pb bc.symm ca ab.symm)
      (spacing reg h pa py bc bu cu)
      (spacing reg h px pb.rev au ca.symm cu.symm)
      (spacing reg h px.rev py.rev au.symm bu.symm ab))
    (Four.mk
      (spacing reg h pb.rev pc ca.symm ab bc.symm)
      (spacing reg h pb pz ca cu au)
      (spacing reg h py pc.rev bu ab.symm au.symm)
      (spacing reg h py.rev pz.rev bu.symm cu.symm bc))
    (Four.mk
      (spacing reg h pc.rev pa ab.symm bc ca.symm)
      (spacing reg h pc px ab au bu)
      (spacing reg h pz pa.rev cu bc.symm bu.symm)
      (spacing reg h pz.rev px.rev cu.symm au.symm ca))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem others : forall U D : Idx, Ne U D -> exists A B C : Idx,
    Ne A B /\ Ne B C /\ Ne C A /\ Ne A U /\ Ne B U /\ Ne C U /\
    Ne A D /\ Ne B D /\ Ne C D := by decide

def Different (i j k l : Idx) : Prop :=
  Not (i = k /\ j = l) /\ Not (i = l /\ j = k)

theorem twoMissing (reg : forall m, Regular (f m) r) (h : NoThree f) :
    exists i j k l : Idx, Ne i j /\ Ne k l /\ Different i j k l /\
      Not (Linked f i j) /\ Not (Linked f k l) := by
  by_contra deny
  -- If a pair fails to meet, call its two members U and D. If all
  -- pairs meet, any two will do. Every other member meets all four.
  have ex : exists U D : Idx, Ne U D /\ forall i j, Ne i j ->
      Ne i U -> Ne i D -> Linked f i j := by
    by_cases m : exists a b, Ne a b /\ Not (Linked f a b)
    . cases m
      rename_i U hD
      cases hD
      rename_i D q
      refine Exists.intro U (Exists.intro D (And.intro q.1 ?_))
      intro i j ij iu id'
      by_contra no
      apply deny
      exact Exists.intro i (Exists.intro j (Exists.intro U (Exists.intro D
        (And.intro ij (And.intro q.1 (And.intro
          (And.intro (fun t => iu t.1) (fun t => id' t.1)) (And.intro no q.2)))))))
    . refine Exists.intro 0 (Exists.intro 1 (And.intro (by decide) ?_))
      intro i j ij _ _
      by_contra no
      exact m (Exists.intro i (Exists.intro j (And.intro ij no)))
  cases ex
  rename_i U hD
  cases hD
  rename_i D both
  have third := others U D both.1
  cases third
  rename_i A fourth
  cases fourth
  rename_i B fifth
  cases fifth
  rename_i C rest
  have ab := rest.1
  have bc := rest.2.1
  have ca := rest.2.2.1
  have au := rest.2.2.2.1
  have bu := rest.2.2.2.2.1
  have cu := rest.2.2.2.2.2.1
  have ad := rest.2.2.2.2.2.2.1
  have bd := rest.2.2.2.2.2.2.2.1
  have cd := rest.2.2.2.2.2.2.2.2
  refine Exists.elim (both.2 B C bc bu bd) ?_
  intro a pa
  refine Exists.elim (both.2 C A ca cu cd) ?_
  intro b pb
  refine Exists.elim (both.2 A B ab au ad) ?_
  intro c pc
  refine Exists.elim (both.2 A U au au ad) ?_
  intro x px
  refine Exists.elim (both.2 B U bu bu bd) ?_
  intro y py
  refine Exists.elim (both.2 C U cu cu cd) ?_
  intro z pz
  refine Exists.elim (both.2 A D ad au ad) ?_
  intro u pu
  refine Exists.elim (both.2 B D bd bu bd) ?_
  intro v pv
  refine Exists.elim (both.2 C D cd cu cd) ?_
  intro w pw
  have up := frame reg h ab bc ca au bu cu pa pb pc px py pz
  have dn := frame reg h ab bc ca ad bd cd pa pb pc pu pv pw
  have gap := up.gap dn (distinct h px pu.2 au ad both.1)
  have dist : sq (x-u) = 2*r := by
    rw [<- spacing reg h px pu au ad both.1]
    simp only [sq, edgeSq, dotProduct, Fin.sum_univ_three, Pi.sub_apply]
    ring
  linarith only [gap,dist,(reg A).1]

end Fuller.Placement.Unlabeled
