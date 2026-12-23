import Synergetics.BoxBase

/-!
# When the octahedral faces do not affect an endpoint count

Let `P(x) = x₁ + |x₂| + |x₃|` and `N(x) = -x₁ + |x₂| + |x₃|`.
At a point `x` with `s` steps still to go, two inequalities are inherited
by every permitted next move.

* `N(x) + 2s + 2q₁ ≤ 3m`
* `P(q) + 2s - 2x₁ ≤ 3m`

Completion to `q` implies `x₁ ≤ q₁ + s` and `P(x) ≤ P(q) + 2s`.
Consequently both `P(x)` and `N(x)` are at most `3m`. This local argument
works also when the walk passes between half-spaces repeatedly.

For `hit_eq_box_caps` the starting site lies in the crystal. The endpoint
needn't be checked separately. A move rejected by a diagonal face has
no completion in the box, so its contribution to this count was zero
already. The two inequalities suffice. Equality of two zero counts,
for example, needn't force either inequality.

Compare the boundary terms for Kreweras walks in [BousquetMelouMishna2009],
p. 3. There a generating function subtracts forbidden extensions along
two axes. Here the target and remaining time let us discard eight face
tests while retaining all six coordinate walls.

References
[BousquetMelouMishna2009] Mireille Bousquet-Melou and Marni Mishna.
Walks with small steps in the quarter plane.
Preprint, version 3, 2009. arxiv:0810.4387
-/

set_option autoImplicit false
namespace Synergetics.Vacancy
open Synergetics.FCC

variable {m t : Nat} {p q d : FCC.Point}

/-- The largest signed face value with positive first-coordinate coefficient. -/
private def posFace (p : FCC.Point) : Int :=
  p.1 + p.2.1.natAbs + p.2.2.natAbs

/-- The other four faces have negative first-coordinate coefficient. Take their maximum. -/
private def negFace (p : FCC.Point) : Int :=
  -p.1 + p.2.1.natAbs + p.2.2.natAbs

/-- A move spends at most two units of face margin and one of horizontal reach. It preserves parity. -/
private theorem move_face (p : FCC.Point) (hd : d ∈ moves) :
    negFace (shift p d) ≤ negFace p + 2 ∧
    posFace p ≤ posFace (shift p d) + 2 ∧
    p.1 ≤ (shift p d).1 + 1 ∧ mass (shift p d) % 2 = mass p % 2 := by
  -- Apply the one-step reach bound at zero to bound the displacement alone.
  have hr := History.reach_step (History.reach_zero 0) hd
  simp only [History.Reach,shift,Int.add_zero] at hr
  -- The triangle inequality in both directions bounds changes of the two absolute values.
  have b := Int.natAbs_add_le p.2.1 d.2.1
  have c := Int.natAbs_add_le p.2.2 d.2.2
  have b' := Int.natAbs_add_le (p.2.1+d.2.1) (-d.2.1)
  have c' := Int.natAbs_add_le (p.2.2+d.2.2) (-d.2.2)
  simp only [Int.add_neg_cancel_right, Int.natAbs_neg] at b' c'
  simp only [negFace,posFace,shift,mass]
  refine ⟨by omega,by omega,by omega,?_⟩
  -- Changing a sign costs an even integer. Add coordinates before reducing modulo two.
  have parity (v : FCC.Point) : (mass v : Int) % 2 = (v.1+v.2.1+v.2.2)%2 := by
    unfold mass
    omega
  have h₀ := parity p
  have h₁ := parity (shift p d)
  simp only [mass,shift] at h₀ h₁
  omega

/-- A nonzero box count forces a legal start and enough time to reach the target in each test. -/
private theorem box_support (e : boxHit m q t p ≠ 0) :
    peak p ≤ 2*m ∧ p.1 ≤ q.1 + t ∧ posFace p ≤ posFace q + 2*t := by
  induction t generalizing p with
  | zero =>
    -- At time zero the start must be the target.
    rw [boxHit] at e
    split at e
    · next h => obtain ⟨rfl,hp⟩ := h; exact ⟨hp,by omega,by omega⟩
    · exact (e rfl).elim
  | succ t ih =>
    rw [boxHit] at e
    split at e
    · next hp =>
      -- Some first move has a nonzero count, since a sum of zeros would vanish.
      have exists_step : ∃ d ∈ moves, boxHit m q t (shift p d) ≠ 0 := by
        by_contra! none
        have z : (moves.map fun d => boxHit m q t (shift p d)) =
            moves.map (fun _ => (0:Nat)) :=
          List.map_congr_left none
        rw [z] at e
        exact e rfl
      -- Add that move's costs to the bounds for the shorter walk.
      obtain ⟨d,hd,he⟩ := exists_step
      obtain ⟨_,hx,hy,_⟩ := move_face p hd
      obtain ⟨_,hu,hv⟩ := ih he
      exact ⟨hp,by omega,by omega⟩
    · exact (e rfl).elim

/-- If a box walk can finish, the two margins and the required parity put its start in the crystal. -/
private theorem step_iff_box {p : FCC.Point}
    (hpar : mass p % 2 = m % 2)
    (rp : negFace p + 2*(t:Int) + 2*q.1 ≤ 3*(m:Int))
    (rq : posFace q + 2*(t:Int) - 2*p.1 ≤ 3*(m:Int))
    (nz : boxHit m q t p ≠ 0) : Inside m p := by
  -- Use the remaining reach to eliminate time from the face inequalities.
  obtain ⟨peak_ok,x,y⟩ := box_support nz
  refine ⟨peak_ok,?_,hpar⟩
  have a : posFace p ≤ 3*(m:Int) := by unfold posFace negFace at *; omega
  have b : negFace p ≤ 3*(m:Int) := by unfold posFace negFace at *; omega
  -- The larger of these two signed expressions is the sum of all three absolute coordinates.
  unfold posFace at a
  unfold negFace at b
  unfold mass
  omega

/-- Summing over legal neighbors is equivalent to putting zero at each rejected move. -/
private theorem sum_guard (m : Nat) (p : FCC.Point) (f : FCC.Point → Nat) :
    ((neighbors m p).map f).sum =
      (moves.map fun d => if Inside m (shift p d) then f (shift p d) else 0).sum := by
  have aux (l : List FCC.Point) :
      (((l.filter fun x => decide (Inside m x)).map f)).sum =
        (l.map fun x => if Inside m x then f x else 0).sum := by
    -- Compare one list element at a time. Rejection discards a term on one side and adds zero on the
    -- other.
    induction l with
    | nil => rfl
    | cons x l ih =>
      by_cases e : Inside m x <;>
        simp only [List.filter_cons,decide_eq_true_eq,e,if_pos,if_true,if_false,
          List.map_cons,List.sum_cons,ih,zero_add]
  -- Apply the list identity after translating the twelve displacements.
  rw [neighbors,aux,List.map_map]
  rfl

/-- Under both margins, the endpoint recurrence agrees term by term with the box recurrence. -/
private theorem hit_of_caps (hp : Inside m p)
    (rp : negFace p + 2*(t:Int) + 2*q.1 ≤ 3*(m:Int))
    (rq : posFace q + 2*(t:Int) - 2*p.1 ≤ 3*(m:Int)) :
    (crystal m).hit q t p = boxHit m q t p := by
  induction t generalizing p with
  | zero => simp only [Graph.hit,boxHit,hp.1,and_true]
  | succ t ih =>
    -- Put the two sums in the same direction order before comparing their entries.
    rw [Graph.hit,neigh_sum,sum_guard,boxHit,if_pos hp.1]
    apply congrArg List.sum
    apply List.map_congr_left
    intro d hd
    -- Decreasing time by one frees exactly the two units needed to propagate each inequality.
    obtain ⟨a,_,c,e⟩ := move_face p hd
    have rp' : negFace (shift p d) + 2*(t:Int) + 2*q.1 ≤ 3*(m:Int) := by omega
    have rq' : posFace q + 2*(t:Int) - 2*(shift p d).1 ≤ 3*(m:Int) := by omega
    -- Continue inductively inside. Outside, inherited parity and the margins rule out a nonzero count.
    by_cases next : Inside m (shift p d)
    · rw [if_pos next]
      exact ih next rp' rq'
    · rw [if_neg next]
      exact (of_not_not fun nz => next (step_iff_box (e.trans hp.2.2) rp' rq' nz)).symm

/-- A sufficient bound for two endpoint counts to ignore all eight
diagonal faces. No assumptions about the signs of the first coordinates
or the path's intermediate points are required. -/
theorem hit_eq_box_caps (hp : Inside m p)
    (rp : -p.1 + p.2.1.natAbs + p.2.2.natAbs + 2*(t:Int) + 2*q.1 ≤ 3*(m:Int))
    (rq : q.1 + q.2.1.natAbs + q.2.2.natAbs + 2*(t:Int) - 2*p.1 ≤ 3*(m:Int)) :
    (crystal m).hit q t p = boxHit m q t p :=
  hit_of_caps hp rp rq

/-- For endpoints in opposite half-spaces, every additional step
beyond the first-coordinate separation costs two units of margin. -/
theorem hit_eq_box (hp : Inside m p) (_hq : Inside m q)
    (east : 0 ≤ p.1) (west : q.1 ≤ 0)
    (rp : (mass p : Int) + 2*((t:Int) - (p.1 - q.1)) ≤ 3*(m:Int))
    (rq : (mass q : Int) + 2*((t:Int) - (p.1 - q.1)) ≤ 3*(m:Int)) :
    (crystal m).hit q t p = boxHit m q t p := by
  -- With these signs, expand the endpoint masses to obtain the two signed face bounds.
  apply hit_eq_box_caps hp
  · unfold mass at rp
    omega
  · unfold mass at rq
    omega


/-- Count walks only if the start is a vertex. This lets us work with
an unfiltered list of the twelve directions. -/
def gatedHit (m : Nat) (q : FCC.Point) (t : Nat) (p : FCC.Point) : Nat :=
  if Inside m p then (crystal m).hit q t p else 0

/-- From an interior or boundary site, the gate on each successor enforces the neighbor test. -/
theorem gatedHit_step (hp : Inside m p) (q : FCC.Point) (t : Nat) :
    gatedHit m q (t+1) p =
      (moves.map fun d => gatedHit m q t (shift p d)).sum := by
  rw [gatedHit,if_pos hp,Graph.hit,neigh_sum,sum_guard]
  rfl

/-- Even in the larger box, a walk must pass both reach tests at its start. -/
theorem boxHit_support (e : boxHit m q t p ≠ 0) :
    peak p ≤ 2*m ∧ p.1 ≤ q.1 + (t:Int) ∧
    p.1 + p.2.1.natAbs + p.2.2.natAbs ≤ q.1 + q.2.1.natAbs + q.2.2.natAbs + 2*(t:Int) :=
  box_support e

/-- Starting parity suffices with the two margins, since an excluded start cannot reach the target. -/
theorem gatedHit_eq_box (hpar : mass p % 2 = m % 2)
    (rp : -p.1 + p.2.1.natAbs + p.2.2.natAbs + 2*(t:Int) + 2*q.1 ≤ 3*(m:Int))
    (rq : q.1 + q.2.1.natAbs + q.2.2.natAbs + 2*(t:Int) - 2*p.1 ≤ 3*(m:Int)) :
    gatedHit m q t p = boxHit m q t p := by
  unfold gatedHit
  -- Inside use the count identity. Outside the support test forces the right side to vanish.
  split
  · next h => exact hit_eq_box_caps h rp rq
  · next h => exact (of_not_not fun nz => h (step_iff_box hpar rp rq nz)).symm

/-- Every allowed displacement changes two coordinates by one in absolute value, preserving parity. -/
theorem gatedHit_parity (p : FCC.Point) (hd : d ∈ moves) :
    mass (shift p d) % 2 = mass p % 2 := (move_face p hd).2.2.2

end Synergetics.Vacancy
