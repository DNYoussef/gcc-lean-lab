import HalfBound

/- Four equal corner pieces of a doubled tetrahedron, plus a
   reflected copy touching only the first piece at its outer tip. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Placement.Seven
open Synergetics Unlabeled

abbrev Grid := Fin 3 -> Int

def lift (v : Grid) : Point := fun i => (v i : Real)

def grid : Idx -> Fin 4 -> Grid :=
  ![![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,1]],
    ![![1,0,0], ![0,-1,0], ![0,0,-1], ![1,-1,-1]],
    ![![-1,0,0], ![0,1,0], ![0,0,-1], ![-1,1,-1]],
    ![![-1,0,0], ![0,-1,0], ![0,0,1], ![-1,-1,1]],
    ![![1,1,1], ![1,2,2], ![2,1,2], ![2,2,1]]]

def bodies : Family := fun i k => lift (grid i k)

def links : List (Prod Idx Idx) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(2,3)]

def slot (i j : Idx) : Fin 4 :=
  if i = 0 then Fin.ofNat 4 (j.val - 1)
  else if i = 1 then (if j = 2 then 2 else 1) else 0

def Realizes (f : Family) : Prop :=
  forall i j : Idx, i < j ->
    if links.contains (i,j) then Meet (f i) (f j) (f i (slot i j))
    else forall p, Inside (f i) p -> Not (Inside (f j) p)

theorem count :
    links.length = 7 /\ links.Nodup /\
      forall t : Prod Idx Idx, links.contains t = true -> t.1 < t.2 := by decide

theorem distinctSlots : forall i j k : Idx, i < j -> j < k ->
    links.contains (i,j) = true -> links.contains (i,k) = true ->
    Ne (slot i j) (slot i k) := by decide

theorem noTriple {f : Family} (regular : forall i, Regular (f i) 1)
    (actual : Realizes f) {i j k : Idx} (ij : i < j) (jk : j < k)
    {p : Point} (hi : Inside (f i) p) (hj : Inside (f j) p) :
    Not (Inside (f k) p) := by
  intro hk
  have x := actual i j ij
  have y := actual i k (lt_trans ij jk)
  split at x
  case isFalse => exact x p hi hj
  case isTrue m =>
    split at y
    case isFalse => exact y p hi hk
    case isTrue n =>
      have eq := ((x.2.2 p).mp (And.intro hi hj)).symm.trans
        ((y.2.2 p).mp (And.intro hi hk))
      have dist := edge (regular i) (distinctSlots i j k ij jk m n)
      rw [eq] at dist
      norm_num [edgeSq] at dist

def span (x y : Grid) : Int :=
  (y 0 - x 0)^2 + (y 1 - x 1)^2 + (y 2 - x 2)^2

private theorem edges : forall (i : Idx) (j k : Fin 4), Ne j k ->
    span (grid i j) (grid i k) = 2 := by decide

theorem lengths : forall i : Idx, Regular (bodies i) 1 := by
  intro i
  have z (j k : Fin 4) (ne : Ne j k) : edgeSq (bodies i j) (bodies i k) = 1 := by
    have h : (span (grid i j) (grid i k) : Real) = 2 := by
      rw [edges i j k ne]
      norm_num
    unfold span at h
    push_cast at h
    unfold edgeSq bodies lift
    linarith only [h]
  unfold Regular
  refine And.intro (by norm_num) (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ ?_)))))
  all_goals exact z _ _ (by decide)

def weight (v x : Grid) : Int := v 0 * x 0 + v 1 * x 1 + v 2 * x 2

private theorem exactWeight (v x : Grid) : level (lift v) (lift x) = (weight v x : Real) := by
  simp [level,lift,weight]

def normal (i j : Idx) : Grid :=
  if i = 0 then
    if j = 1 then ![0,-1,-1] else if j = 2 then ![-1,0,-1] else
      if j = 3 then ![-1,-1,0] else ![1,1,1]
  else if i = 1 then (if j = 2 then ![-1,1,0] else ![-1,0,1]) else ![0,-1,1]

def otherSlot (i j : Idx) : Fin 4 := if j = 4 then 0 else slot i j

set_option maxHeartbeats 1000000 in
private theorem hit : forall i j : Idx, i < j -> links.contains (i,j) = true ->
    (forall k, grid j (otherSlot i j) k = grid i (slot i j) k) /\
    (forall k, Ne k (slot i j) ->
      weight (normal i j) (grid i k) < weight (normal i j) (grid i (slot i j))) /\
    (forall k, weight (normal i j) (grid i (slot i j)) <= weight (normal i j) (grid j k)) := by
  decide

private theorem miss : forall i j : Idx, i < j -> Not (links.contains (i,j) = true) ->
    (forall k, -1 <= weight ![-1,-1,-1] (grid i k)) /\
    (forall k, 3 <= weight ![1,1,1] (grid j k)) := by decide

private theorem gap (x y : Piece)
    (a : forall i, -1 <= level (lift ![-1,-1,-1]) (x i))
    (b : forall i, 3 <= level (lift ![1,1,1]) (y i))
    (p : Point) (ix : Inside x p) (iy : Inside y p) : False := by
  have u := lower (lift ![-1,-1,-1]) (-1) a ix
  have w := lower (lift ![1,1,1]) 3 b iy
  norm_num [level,lift,Matrix.cons_val_two] at u w
  linarith only [u,w]

theorem places : Realizes bodies := by
  intro i j ij
  split
  case isTrue yes =>
    obtain h := hit i j ij yes
    refine touch (lift (normal i j)) (level (lift (normal i j)) (bodies i (slot i j)))
      (slot i j) (otherSlot i j) rfl ?_ rfl ?_ ?_
    . exact congrArg lift (funext h.1)
    . intro k ne
      simp only [bodies,exactWeight]
      exact_mod_cast h.2.1 k ne
    . intro k
      simp only [bodies,exactWeight]
      exact_mod_cast h.2.2 k
  case isFalse no =>
    have h := miss i j ij no
    apply gap
    . intro k
      simp only [bodies,exactWeight]
      exact_mod_cast h.1 k
    . intro k
      simp only [bodies,exactWeight]
      exact_mod_cast h.2 k

theorem maximum :
    (forall (f : Family) (r : Real), (forall i, Regular (f i) r) ->
      NoThree f -> Five.ThreeMissing f) /\
    (links.length = 7 /\ links.Nodup /\
      (forall t : Prod Idx Idx, links.contains t = true -> t.1 < t.2) /\
      (forall i, Regular (bodies i) 1) /\ Realizes bodies /\
      forall i j k : Idx, i < j -> j < k ->
        forall p, Inside (bodies i) p -> Inside (bodies j) p -> Not (Inside (bodies k) p)) :=
  And.intro (fun _ _ reg h => Five.atMostSeven reg h) (And.intro count.1
    (And.intro count.2.1 (And.intro count.2.2 (And.intro lengths
      (And.intro places (fun _ _ _ ij jk _ => noTriple lengths places ij jk))))))

end Fuller.Placement.Seven
