import Synergetics.Hat

/-!
# Aligned hats on the [3.4.6.4] kite grid

This uses the aligned polykite model of Smith, Myers, Kaplan and Goodman-Strauss,
*An aperiodic monotile*, Appendix B. Alignment itself (Appendix A) is assumed.
The coordinate convention for the boundary agrees with the authors' Hatviz
`geometry.js`. The matching of the directed boundary edges is checked below.

A kite is indexed by its 60-degree corner on a triangular lattice and the
sector from direction d to direction d+1. An orientation-preserving rigid
placement is indexed by the image of the origin kite. These indices form
the semidirect product of translations and sixth turns. We handle reflection
separately to make handedness explicit.
-/

set_option autoImplicit false
namespace Synergetics.Hat.Aligned

abbrev Axial := ℤ × ℤ

/-- Rotation by d sixth turns in a basis meeting at 60 degrees. -/
def rot (d : Fin 6) (p : Axial) : Axial :=
  match d.val with
  | 0 => p
  | 1 => (-p.2, p.1+p.2)
  | 2 => (-p.1-p.2,p.1)
  | 3 => (-p.1,-p.2)
  | 4 => (p.2,-p.1-p.2)
  | _ => (p.1+p.2,-p.1)

theorem rot_length (d : Fin 6) (p : Axial) :
    tri (rot d p).1 (rot d p).2 = tri p.1 p.2 := by
  fin_cases d <;> simp [rot,tri] <;> ring

theorem rot_add (d : Fin 6) (p q : Axial) : rot d (p+q) = rot d p + rot d q := by
  fin_cases d <;> ext <;> simp [rot] <;> ring

set_option maxHeartbeats 1000000 in
theorem rot_comp (d e : Fin 6) (p : Axial) : rot (d+e) p = rot d (rot e p) := by
  fin_cases d <;> fin_cases e <;> ext <;> norm_num [rot,Fin.add_def] <;> ring

@[simp] theorem rot_zero (p : Axial) : rot 0 p = p := rfl

@[simp] theorem rot_origin (d : Fin 6) : rot d 0 = 0 := by
  fin_cases d <;> ext <;> simp [rot]

structure Kite where
  center : Axial
  dir : Fin 6
  deriving DecidableEq, Repr

def k (x y : ℤ) (d : Fin 6) : Kite := ⟨(x,y),d⟩

instance : One Kite := ⟨⟨0,0⟩⟩
instance : Mul Kite := ⟨fun a b => ⟨a.center + rot a.dir b.center,a.dir+b.dir⟩⟩
instance : Inv Kite := ⟨fun a => ⟨-rot (-a.dir) a.center,-a.dir⟩⟩

private theorem one_def : (1 : Kite) = ⟨0,0⟩ := rfl
private theorem mul_def (a b : Kite) : a*b =
    ⟨a.center + rot a.dir b.center,a.dir+b.dir⟩ := rfl
private theorem inv_def (a : Kite) : a⁻¹ = ⟨-rot (-a.dir) a.center,-a.dir⟩ := rfl

instance : Group Kite where
  one_mul a := by simp [mul_def,one_def]
  mul_one a := by simp [mul_def,one_def]
  mul_assoc a b c := by simp [mul_def,rot_comp,rot_add,add_assoc]
  inv_mul_cancel a := by simp [mul_def,inv_def,one_def]

def mirror (p : Kite) : Kite :=
  k (p.center.1+p.center.2) (-p.center.2) (-p.dir-1)

theorem mirror_twice (p : Kite) : mirror (mirror p) = p := by
  simp [mirror,k]

def place (hand : Bool) (a p : Kite) := if hand then mirror (a*p) else a*p

theorem place_injective (hand : Bool) (a : Kite) : Function.Injective (place hand a) := by
  intro p q h
  cases hand
  · exact mul_left_cancel (show a*p = a*q from h)
  · have e := congrArg mirror (show mirror (a*p) = mirror (a*q) from h)
    rw [mirror_twice,mirror_twice] at e
    exact mul_left_cancel e

theorem place_mul (hand : Bool) (a b p : Kite) :
    place hand (a*b) p = place hand a (b*p) := by
  simp [place,mul_assoc]

/-- Four sectors around the origin and two each around the other
two vertices of the elementary triangle. -/
def hat : List Kite :=
  [k 0 0 0, k 0 0 3, k 0 0 4, k 0 0 5,
   k 1 0 2, k 1 0 3, k 1 (-1) 0, k 1 (-1) 1]

theorem eight_kites : hat.Nodup ∧ hat.length = 8 := by decide

/-- Draw in a basis of short-side length one, with the first long edge
in direction (1,1). Adjacent sixfold centers are twice a long edge apart. -/
def origin (p : Kite) : Axial :=
  (2*p.center.1-2*p.center.2,2*p.center.1+4*p.center.2)

def edges (p : Kite) : List (Axial × Axial) :=
  let a := origin p
  let b := a + rot p.dir (1,1)
  let c := a + rot p.dir (0,2)
  let d := a + rot p.dir (-1,2)
  [(a,b),(b,c),(c,d),(d,a)]

/-- The length-two bottom edge is split at its lattice midpoint. -/
def outline : List Axial :=
  [(0,0),(-1,-1),(0,-2),(1,-2),(2,-2),(2,-1),(4,-2),
   (5,-1),(4,0),(3,0),(2,2),(0,3),(0,2),(-1,2)]

def boundary : List (Axial × Axial) :=
  let all := hat.flatMap edges
  all.filter fun e => !(all.contains e.swap)

/-- Cancelling internal edges of the eight kites gives exactly the
oriented polygon edges of the Hat. -/
theorem boundary_check :
    boundary.Nodup ∧ boundary.length = 14 ∧
      boundary.toFinset = (outline.zip (outline.rotate 1)).toFinset := by
  decide

end Synergetics.Hat.Aligned
