import HalfPattern

/- Three middle tetrahedra and two end tetrahedra. Sections perpendicular
   to (1,1,1) contain the contacts. The middle three contacts form an
   equilateral triangle. Projecting either outer triangle back gives a
   half-turn and enlargement of that triangle. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Placement
open Synergetics Sites

def model (t : Real) : Sites where
  a := ![4,-2,-2]
  b := ![-2,4,-2]
  c := ![-2,-2,4]
  x := ![-2-t,1+2*t,1+2*t]
  y := ![1+2*t,-2-t,1+2*t]
  z := ![1+2*t,1+2*t,-2-t]
  u := ![-2-3*t,1,1]
  v := ![1,-2-3*t,1]
  w := ![1,1,-2-3*t]
  top := ![2+3*t,2+3*t,2+3*t]
  bottom := ![-2-3*t,-2-3*t,-2-3*t]

-- A projection with eleven different values is enough for distinctness.
set_option maxHeartbeats 3000000 in
theorem different {t : Real} (ht : 2 < t) : (model t).corners.Nodup := by
  apply List.Nodup.of_map (level ![2,3,4])
  norm_num [model, corners, level, Matrix.cons_val_two]
  repeat' apply And.intro
  all_goals intro he; linarith only [he,ht]

set_option maxHeartbeats 3000000 in
theorem lengths {t : Real} (ht : t ^ 2 = 6) (h : 2 < t) :
    (model t).Sizes 36 (9*(1+t)^2) := by
  constructor <;>
    norm_num [Regular, A, B, C, U, D, model, edgeSq, Matrix.cons_val_two,
      Matrix.cons_val_three]
  repeat' apply And.intro
  all_goals nlinarith only [h,ht]

private theorem apart {t : Real} (ht : 2 < t) (r : Point)
    (high : Inside (model t).U r) (low : Inside (model t).D r) : False := by
  have h := lower ![1,1,1] (3*t) (p := (model t).U) (by
    intro k
    fin_cases k <;> norm_num [level, U, model, Matrix.cons_val_two,
      Matrix.cons_val_three] <;> linarith) high
  have l := lower ![-1,-1,-1] (3*t) (p := (model t).D) (by
    intro k
    fin_cases k <;> norm_num [level, D, model, Matrix.cons_val_two,
      Matrix.cons_val_three] <;> linarith) low
  norm_num [level, Matrix.cons_val_two] at h l
  linarith

-- One separating plane for each pair. For horizontal cuts the middle
-- piece touches the plane in one vertex. For the other three cuts,
-- coordinate equalities separate consecutive middle pieces.
set_option maxHeartbeats 5000000 in
theorem placement {t : Real} (ht : 2 < t) : (model t).Assembly := by
  refine {
    separate := different ht
    AU := touch ![1,1,1] (3*t) 2 0 rfl rfl ?_ ?_ ?_
    BU := touch ![1,1,1] (3*t) 2 1 rfl rfl ?_ ?_ ?_
    CU := touch ![1,1,1] (3*t) 2 2 rfl rfl ?_ ?_ ?_
    AD := touch ![-1,-1,-1] (3*t) 3 0 rfl rfl ?_ ?_ ?_
    BD := touch ![-1,-1,-1] (3*t) 3 1 rfl rfl ?_ ?_ ?_
    CD := touch ![-1,-1,-1] (3*t) 3 2 rfl rfl ?_ ?_ ?_
    AB := touch ![1,-1,0] 0 1 0 rfl rfl ?_ ?_ ?_
    BC := touch ![0,1,-1] 0 1 0 rfl rfl ?_ ?_ ?_
    CA := touch ![-1,0,1] 0 1 0 rfl rfl ?_ ?_ ?_
    gap := apart ht }
  all_goals try (intro k; (try intro hn); fin_cases k)
  all_goals try (exfalso; apply hn; rfl)
  all_goals norm_num [level, A, B, C, U, D, model, Matrix.cons_val_two,
    Matrix.cons_val_three] <;> linarith only [ht]

theorem twoSizes :
    exists (p : Sites) (q : Real), p.Assembly /\ p.Sizes 36 q /\ 36 < q := by
  have e : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h : 2 < Real.sqrt 6 := by nlinarith [Real.sqrt_nonneg 6]
  exact Exists.intro _ (Exists.intro _ (And.intro (placement h)
    (And.intro (lengths e h) (by nlinarith))))

end Fuller.Placement
