import Mathlib.Data.ZMod.Basic

/-!
# FCC triality

These are elementary facts about the even-sum integer lattice. No novelty
is claimed. The obstruction assumes invariance under all three coordinate
half-turns. It does not classify arbitrary additive maps.
-/

namespace Connections.FccTriality

/-- The FCC lattice in integer coordinates. -/
def fcc : AddSubgroup (Prod Int (Prod Int Int)) where
  carrier := {v | (v.1 + v.2.1 + v.2.2) % 2 = 0}
  zero_mem' := by change (0 : Int) % 2 = 0; decide
  add_mem' := by
    rintro a b ha hb
    change (a.1 + a.2.1 + a.2.2) % 2 = 0 at ha
    change (b.1 + b.2.1 + b.2.2) % 2 = 0 at hb
    change (a.1 + b.1 + (a.2.1 + b.2.1) + (a.2.2 + b.2.2)) % 2 = 0
    omega
  neg_mem' := by
    intro a ha
    change (a.1 + a.2.1 + a.2.2) % 2 = 0 at ha
    change (-a.1 + -a.2.1 + -a.2.2) % 2 = 0
    omega

def halfSum (v : fcc) : Int := (v.val.1 + v.val.2.1 + v.val.2.2) / 2

/-- Even coordinate sums make division by two additive before reduction. -/
theorem halfSum_add (u v : fcc) : halfSum (u + v) = halfSum u + halfSum v := by
  let a := u.val
  have ha := u.property
  let b := v.val
  have hb := v.property
  change (a.1 + a.2.1 + a.2.2) % 2 = 0 at ha
  change (b.1 + b.2.1 + b.2.2) % 2 = 0 at hb
  change (a.1 + b.1 + (a.2.1 + b.2.1) + (a.2.2 + b.2.2)) / 2 =
    (a.1 + a.2.1 + a.2.2) / 2 + (b.1 + b.2.1 + b.2.2) / 2
  omega

/-- Half the coordinate sum reduced modulo three. It labels the three ABC stacking layers
along the (1,1,1) direction. The name refers to this mod-3 label only, not to D4 or Spin(8)
triality. -/
def triality : AddMonoidHom fcc (ZMod 3) where
  toFun v := (halfSum v : ZMod 3)
  map_zero' := by change ((0 : Int) : ZMod 3) = 0; exact Int.cast_zero
  map_add' u v := by rw [halfSum_add, Int.cast_add]

theorem triality_ne_zero : triality = 0 -> False := by
  intro h
  let p : fcc := Subtype.mk (1, 1, 0) (by change (2 : Int) % 2 = 0; decide)
  have hp : ((1 : Int) : ZMod 3) = 0 := DFunLike.congr_fun h p
  rw [Int.cast_one] at hp
  exact one_ne_zero hp

def turnX (v : fcc) : fcc :=
  Subtype.mk (v.val.1, -v.val.2.1, -v.val.2.2) (by
    have h : (v.val.1 + v.val.2.1 + v.val.2.2) % 2 = 0 := v.property
    change (v.val.1 + -v.val.2.1 + -v.val.2.2) % 2 = 0
    omega)

def turnY (v : fcc) : fcc :=
  Subtype.mk (-v.val.1, v.val.2.1, -v.val.2.2) (by
    have h : (v.val.1 + v.val.2.1 + v.val.2.2) % 2 = 0 := v.property
    change (-v.val.1 + v.val.2.1 + -v.val.2.2) % 2 = 0
    omega)

def turnZ (v : fcc) : fcc :=
  Subtype.mk (-v.val.1, -v.val.2.1, v.val.2.2) (by
    have h : (v.val.1 + v.val.2.1 + v.val.2.2) % 2 = 0 := v.property
    change (-v.val.1 + -v.val.2.1 + v.val.2.2) % 2 = 0
    omega)

/-- An additive map invariant under the three coordinate half-turns vanishes. -/
theorem invariant_eq_zero (f : AddMonoidHom fcc (ZMod 3))
    (hx : forall v, f (turnX v) = f v)
    (hy : forall v, f (turnY v) = f v)
    (hz : forall v, f (turnZ v) = f v) : f = 0 := by
  apply DFunLike.ext
  intro v
  have sum : v + turnX v + turnY v + turnZ v = 0 := by
    apply Subtype.ext
    simp [turnX, turnY, turnZ, Prod.ext_iff, add_assoc]
  have h := congrArg f sum
  rw [map_add, map_add, map_add, hx, hy, hz, map_zero] at h
  have cancel : forall a : ZMod 3, a + a + a + a = 0 -> a = 0 := by decide
  exact cancel (f v) h

end Connections.FccTriality
