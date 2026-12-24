import HalfFive

/- Two missing pairs either have a common member or are disjoint.
   No assumption about numbering the tetrahedra. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Placement.Five
open Synergetics Unlabeled

variable {f : Family} {r : Real} {A B C D E : Idx}

def Missing (f : Family) (i j : Idx) : Prop := Ne i j /\ Not (Linked f i j)

def ThreeMissing (f : Family) : Prop :=
  exists i j k l u v : Idx, Missing f i j /\ Missing f k l /\ Missing f u v /\
    Different i j k l /\ Different u v i j /\ Different u v k l

theorem Missing.rev (h : Missing f A B) : Missing f B A := by
  refine And.intro h.1.symm ?_
  intro bad
  cases bad
  rename_i z q
  exact h.2 (Exists.intro z q.rev)

theorem rest (deny : Not (ThreeMissing f)) (m : Missing f A B)
    (n : Missing f C D) (d : Different A B C D)
    {i j : Idx} (ij : Ne i j) (u : Different i j A B) (v : Different i j C D) :
    Linked f i j := by
  by_contra bad
  apply deny
  exact Exists.intro A (Exists.intro B (Exists.intro C (Exists.intro D
    (Exists.intro i (Exists.intro j (And.intro m (And.intro n
      (And.intro (And.intro ij bad) (And.intro d (And.intro u v))))))))))

-- These are just finite facts about five indices.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem otherTwo : forall C D E : Idx, exists A B : Idx,
    Ne A B /\ Ne A C /\ Ne A D /\ Ne A E /\ Ne B C /\ Ne B D /\ Ne B E := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem otherOne : forall A B C D : Idx, exists E : Idx,
    Ne A E /\ Ne B E /\ Ne C E /\ Ne D E := by decide

variable (reg : forall i, Regular (f i) r) (h : NoThree f)
include reg h

theorem shared (deny : Not (ThreeMissing f)) (m : Missing f C E)
    (n : Missing f D E) (cd : Ne C D) : False := by
  refine Exists.elim (otherTwo C D E) ?_
  intro A more
  refine Exists.elim more ?_
  intro B z
  have d : Names A B C D E := Names.mk z.1 z.2.1 z.2.2.1 z.2.2.2.1
    z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2 cd m.1 n.1
  have o {i j : Idx} (ij : Ne i j) := rest deny m n
    (And.intro (fun e => cd e.1) (fun e => m.1 e.1)) ij
  have away {i j : Idx} (ij : Ne i j) (ie : Ne i E) (je : Ne j E) : Linked f i j :=
    o ij (And.intro (fun e => je e.2) (fun e => ie e.1))
      (And.intro (fun e => je e.2) (fun e => ie e.1))
  have near {i : Idx} (ie : Ne i E) (ic : Ne i C) (id' : Ne i D) : Linked f i E :=
    o ie (And.intro (fun e => ic e.1) (fun e => ie e.1))
      (And.intro (fun e => id' e.1) (fun e => ie e.1))
  exact four reg h d
    (away d.ab d.ae d.be) (away d.ac d.ae d.ce) (away d.ad d.ae d.de)
    (away d.cd d.ce d.de) (away d.bd d.be d.de) (away d.bc d.be d.ce)
    (near d.ae d.ac d.ad) (near d.be d.bc d.bd)

theorem disjointPairs (deny : Not (ThreeMissing f)) (m : Missing f A C)
    (n : Missing f B D) (ab : Ne A B) (bc : Ne B C) (cd : Ne C D)
    (ad : Ne A D) : False := by
  refine Exists.elim (otherOne A B C D) ?_
  intro E z
  have d : Names A B C D E := Names.mk ab m.1 ad z.1 bc n.1 z.2.1 cd z.2.2.1 z.2.2.2
  have o {i j : Idx} (ij : Ne i j) := rest deny m n
    (And.intro (fun e => ab e.1) (fun e => ad e.1)) ij
  have radial {i : Idx} (ie : Ne i E) : Linked f E i :=
    o ie.symm (And.intro (fun e => d.ae e.1.symm) (fun e => d.ce e.1.symm))
      (And.intro (fun e => d.be e.1.symm) (fun e => d.de e.1.symm))
  have side {i j : Idx} (ij : Ne i j) (ib : Ne i B) (id' : Ne i D)
      (ja : Ne j A) (jc : Ne j C) : Linked f i j :=
    o ij (And.intro (fun e => jc e.2) (fun e => ja e.2))
      (And.intro (fun e => ib e.1) (fun e => id' e.1))
  have flip {i j : Idx} (a : Linked f i j) : Linked f j i := by
    cases a
    rename_i point q
    exact Exists.intro point q.rev
  exact rim reg h d (radial d.ae) (radial d.be) (radial d.ce) (radial d.de)
    (side ab ab ad ab.symm bc)
    (flip (side bc.symm bc.symm cd ab.symm bc))
    (side cd bc.symm cd ad.symm cd.symm)
    (flip (side ad ab ad ad.symm cd.symm))

theorem atMostSeven : ThreeMissing f := by
  by_contra deny
  have T := twoMissing reg h
  cases T
  rename_i i T
  cases T
  rename_i j T
  cases T
  rename_i k T
  cases T
  rename_i l q
  have m : Missing f i j := And.intro q.1 q.2.2.2.1
  have n : Missing f k l := And.intro q.2.1 q.2.2.2.2
  have diff := q.2.2.1
  by_cases a : i = k
  . subst k
    exact shared reg h deny m.rev n.rev (fun e => diff.1 (And.intro rfl e))
  by_cases b : j = k
  . subst k
    exact shared reg h deny m n.rev (fun e => diff.2 (And.intro e rfl))
  by_cases c : j = l
  . subst l
    exact shared reg h deny m n a
  by_cases d : i = l
  . subst l
    exact shared reg h deny m.rev n b
  exact disjointPairs reg h deny m n a (Ne.symm b) c d

end Fuller.Placement.Five
