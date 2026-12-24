import HalfSeven

/- The same notion of a linked pair in the bound and in the example. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Placement.Seven
open Synergetics Unlabeled

private theorem inSolid {f : Family} {i : Idx} {x : Point} (h : Has f i x) :
    Inside (f i) x := by
  cases h
  rename_i n eq
  rw [<- eq]
  exact corner _ _

theorem noThreeCorners {f : Family} (reg : forall i, Regular (f i) 1)
    (realized : Realizes f) : NoThree f := by
  intro i j k x ij ik jk q w
  have a := inSolid q.1
  have b := inSolid q.2
  have c := inSolid w
  rcases lt_or_gt_of_ne ij with u | u
  . rcases lt_or_gt_of_ne jk with v | v
    . exact noTriple reg realized u v a b c
    rcases lt_or_gt_of_ne ik with t | t
    . exact noTriple reg realized t v a c b
    . exact noTriple reg realized t u c a b
  . rcases lt_or_gt_of_ne ik with v | v
    . exact noTriple reg realized u v b a c
    rcases lt_or_gt_of_ne jk with t | t
    . exact noTriple reg realized t v b c a
    . exact noTriple reg realized t u c b a

theorem exactLinked {f : Family} (realized : Realizes f) {i j : Idx} (ij : i < j) :
    Linked f i j <-> links.contains (i,j) = true := by
  have p := realized i j ij
  split at p
  case isTrue yes =>
    exact iff_of_true (Exists.intro _ (And.intro p.1 p.2.1)) yes
  case isFalse no =>
    refine iff_of_false ?_ no
    intro h
    cases h
    rename_i x hx
    exact p x (inSolid hx.1) (inSolid hx.2)

theorem sharpLinked :
    (forall (f : Family) (r : Real), (forall i, Regular (f i) r) ->
      NoThree f -> Five.ThreeMissing f) /\
    (forall i, Regular (bodies i) 1) /\ NoThree bodies /\ Realizes bodies /\
    links.length = 7 /\ links.Nodup /\
    (forall t : Prod Idx Idx, links.contains t = true -> t.1 < t.2) /\
    (forall i j : Idx, i < j -> (Linked bodies i j <-> links.contains (i,j) = true)) :=
  And.intro maximum.1 (And.intro lengths (And.intro (noThreeCorners lengths places)
    (And.intro places (And.intro count.1 (And.intro count.2.1
      (And.intro count.2.2 (fun _ _ ij => exactLinked places ij)))))))

end Fuller.Placement.Seven
