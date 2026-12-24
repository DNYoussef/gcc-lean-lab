import HalfSource
import HalfConclusion

/- HalfSource is the unmodified ../Proofs/Fuller.lean, replayed under a
   separate module name to avoid shadowing the lab. Check the labeled
   pattern against the original list rather than merely counting edges. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Placement
open Synergetics Sites

def bodies (p : Sites) : Fin 5 -> Piece := ![p.U,p.D,p.A,p.B,p.C]

def index : Fin 5 -> Fin 4 -> Fin 11 :=
  ![![3,4,5,9],![6,7,8,10],![1,2,3,6],![2,0,4,7],![0,1,5,8]]

theorem position (p : Sites) (i : Fin 5) (j : Fin 4) :
    bodies p i j = p.corners.get (index i j) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem everyCorner : forall k : Fin 11, exists i j, index i j = k := by decide

private theorem reverseMeet {p q : Piece} {z : Point} (h : Meet p q z) : Meet q p z :=
  And.intro h.2.1 (And.intro h.1 (fun r => and_comm.trans (h.2.2 r)))

theorem exactPairs {p : Sites} (s : p.Assembly) (i j : Fin 5) (h : i < j) :
    if Notes.pairs.contains (i.val,j.val) then
      exists v, Meet (bodies p i) (bodies p j) v
    else forall v, Inside (bodies p i) v -> Not (Inside (bodies p j) v) := by
  fin_cases i <;> fin_cases j
  all_goals try exact absurd h (by decide)
  . exact s.gap
  . exact Exists.intro _ (reverseMeet s.AU)
  . exact Exists.intro _ (reverseMeet s.BU)
  . exact Exists.intro _ (reverseMeet s.CU)
  . exact Exists.intro _ (reverseMeet s.AD)
  . exact Exists.intro _ (reverseMeet s.BD)
  . exact Exists.intro _ (reverseMeet s.CD)
  . exact Exists.intro _ s.AB
  . exact Exists.intro _ (reverseMeet s.CA)
  . exact Exists.intro _ s.BC

private theorem shared {p : Sites} (s : p.Assembly) {i j : Fin 5} (h : i < j)
    {v : Point} (a : Inside (bodies p i) v) (b : Inside (bodies p j) v) :
    (exists k, bodies p i k = v) /\ (exists k, bodies p j k = v) := by
  have m := exactPairs s i j h
  split at m
  . cases m
    rename_i w hs
    rw [(hs.2.2 v).mp (And.intro a b)]
    exact And.intro hs.1 hs.2.1
  . exact False.elim (m v a b)

private theorem small : forall i j k : Fin 5, i < j -> j < k ->
    forall r s t : Fin 4, index i r = index j s -> Ne (index j s) (index k t) := by
  decide

theorem noTriple {p : Sites} (s : p.Assembly) {i j k : Fin 5} (ij : i < j) (jk : j < k)
    {v : Point} (a : Inside (bodies p i) v) (b : Inside (bodies p j) v) :
    Not (Inside (bodies p k) v) := by
  intro c
  cases (shared s ij a b).1
  rename_i r hr
  cases (shared s ij a b).2
  rename_i z hz
  cases (shared s jk b c).2
  rename_i t ht
  rw [position] at hr hz ht
  exact small i j k ij jk r z t
    (s.separate.get_inj_iff.mp (hr.trans hz.symm))
    (s.separate.get_inj_iff.mp (hz.trans ht.symm))

theorem count {p : Sites} (s : p.Assembly) :
    p.corners.Nodup /\ p.corners.length = 5*4 - Notes.pairs.length /\
    2*p.corners.length = 5*4 + 2 :=
  And.intro s.separate (by change 11 = 5*4 - Notes.pairs.length /\ 2*11 = 5*4+2; decide)

end Fuller.Placement
