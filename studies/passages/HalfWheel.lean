import HalfCoordinates

/- No contact wheel of five congruent regular tetrahedra. For a rim
   link the normalized squared distances to the two nonincident hub
   vertices determine a real parameter. Four successive parameters
   cannot satisfy the required recurrence around a closed rim. -/
set_option autoImplicit false
noncomputable section
namespace Fuller.Placement.Rim
open Synergetics

def Next (t z : Real) := 3 * (1-t) * z = 2

-- The sign test uses only distinctness from the unused hub corners.
theorem transfer {u v b e : Real}
    (cv : 8 = 2*(u-1)*(u-1)+2*(2-v)*(2-v)+(1-u+v)*(1-u+v))
    (cy : 4 = 2*(u-1)*(1-b)+2*(2-v)*(2-e)+(1-u+v)*(1-b+e))
    (hu : Ne u 0) (hv : Ne v 0) (hb : Ne b 0) :
    Next ((u-1)/v) ((e-1)/b) := by
  let t := (u-1)/v
  let z := (e-1)/b
  have qu : u = 1+t*v := by unfold t; field_simp; ring
  have qe : e = 1+z*b := by unfold z; field_simp; ring
  rw [qu] at cv cy
  rw [qe] at cy
  have conic : 3*t^2*v-2*t*v+3*v-8 = 0 := by
    apply (mul_eq_zero.mp (show v * (3*t^2*v-2*t*v+3*v-8) = 0 from by
      linear_combination -cv)).resolve_left hv
  have link : t*v*z+t*v-3*v*z+v+4*z = 0 := by
    apply (mul_eq_zero.mp (show b * (t*v*z+t*v-3*v*z+v+4*z) = 0 from by
      linear_combination cy)).resolve_left hb
  have nt : Ne (t+1) 0 := by
    intro h
    rw [show t = -1 by linarith only [h]] at conic qu
    exact hu (by linarith only [conic,qu])
  have prod : v*(t+1)*(3*(1-t)*z-2) = 0 := by
    linear_combination -2*link - z*conic
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (mul_ne_zero hv nt))

theorem twice {t z w : Real} (a : Next t z) (b : Next z w) :
    (1-3*t)*w = 2*(1-t) := by
  unfold Next at a b
  linear_combination w*a + (1-t)*b

theorem noCycle {t z w v : Real} (a : Next t z) (b : Next z w)
    (c : Next w v) (d : Next v t) : False := by
  have ac := twice a b
  have ca := twice c d
  have eq : t = w := by linarith only [ac,ca]
  rw [eq] at ac
  nlinarith only [ac, sq_nonneg (2*w-1)]

def parameter (r : Real) (x c d : Point) := (rel r x c - 1) / rel r x d

theorem follow {r : Real} {a b c d x y : Point} (h : Hub r a b c d)
    (xa : edgeSq x a = r) (xb : edgeSq x b = r)
    (yb : edgeSq y b = r) (yc : edgeSq y c = r)
    (xy : edgeSq x y = r)
    (xc : Ne x c) (xd : Ne x d) (ya : Ne y a) :
    Next (parameter r x c d) (parameter r y d a) := by
  have cv := h.rule xa xb xb
  have cy := h.rule xa xb yb
  have one {p q : Point} (e : edgeSq p q = r) : rel r p q = 1 := by
    rw [rel,e,div_self h.pos.ne']
  have zero : rel r x x = 0 := by simp [rel,edgeSq]
  rw [zero,one xa] at cv
  rw [one xy, one yc] at cy
  refine transfer ?_ ?_ (spread xc h.pos) (spread xd h.pos) (spread ya h.pos)
  . linarith only [cv]
  . linarith only [cy]

end Fuller.Placement.Rim
