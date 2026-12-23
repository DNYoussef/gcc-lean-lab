import Born
import Mathlib.Tactic.LinearCombination

/-! Exact tomography on the trace-one disk. Assignments need only agree
on physical settings, since values outside the disk are unconstrained. -/
set_option autoImplicit false
noncomputable section
namespace QuantumInfo.Born
open Matrix

theorem affine (p : Real -> Real -> Real) (h : Assignment p)
    (x z : Real) (d : disk x z) :
    p x z = 1/2 + (p 1 0 - 1/2)*x + (p 0 1 - 1/2)*z := by
  cases (born p h).exists
  rename_i D hD
  have r := hD.2.2
  rw [r x z d, r 1 0 (by norm_num [disk]), r 0 1 (by norm_num [disk]),
    <- h.center, r 0 0 (by norm_num [disk])]
  simp [trace, mul_apply, bloch]
  ring

def determines (x z y w : Real) : Prop :=
  forall p q : Real -> Real -> Real, Assignment p -> Assignment q ->
    p x z = q x z -> p y w = q y w ->
    forall u v, disk u v -> p u v = q u v

private theorem response (a b : Real) (d : disk a b) :
    Assignment (fun u v => (1+a*u+b*v)/2) := by
  constructor
  . norm_num
  . intro u v h
    unfold disk at d h
    nlinarith [sq_nonneg (a+u), sq_nonneg (b+v)]
  . intro x z y w _ _
    ring

/-- For a singular pair one can miss a nonzero perpendicular response
entirely, even when both settings are the center. -/
theorem competitors (x z y w : Real) (dx : disk x z) (dy : disk y w)
    (det : x*w-z*y = 0) :
    Exists fun p : Real -> Real -> Real => Exists fun q : Real -> Real -> Real =>
      Assignment p /\ Assignment q /\ p x z = q x z /\ p y w = q y w /\
      Exists fun u => Exists fun v => disk u v /\ Ne (p u v) (q u v) := by
  have perp : Exists fun a : Real => Exists fun b : Real =>
      disk a b /\ 0 < a^2+b^2 /\ a*x+b*z = 0 /\ a*y+b*w = 0 := by
    by_cases h : 0 < x^2+z^2
    . refine Exists.intro (-z) (Exists.intro x ?_)
      unfold disk at dx
      unfold disk
      exact And.intro (by linarith) (And.intro (by linarith)
        (And.intro (by ring) (by linarith)))
    have hx : x = 0 := by nlinarith [sq_nonneg z]
    by_cases k : 0 < y^2+w^2
    . refine Exists.intro (-w) (Exists.intro y ?_)
      unfold disk at dy
      unfold disk
      exact And.intro (by linarith) (And.intro (by linarith)
        (And.intro (by linarith) (by ring)))
    have hy : y = 0 := by nlinarith [sq_nonneg w]
    exact Exists.intro 1 (Exists.intro 0 (by norm_num [disk, hx, hy]))
  cases perp
  rename_i a ha
  cases ha
  rename_i b hb
  refine Exists.intro _ (Exists.intro _ (And.intro
    (response 0 0 (by norm_num [disk])) (And.intro (response a b hb.1)
      (And.intro ?_ (And.intro ?_ (Exists.intro a (Exists.intro b
        (And.intro hb.1 ?_))))))))
  . linarith [hb.2.2.1]
  . linarith [hb.2.2.2]
  . intro eq
    linarith [hb.2.1]

theorem tomography (x z y w : Real) (dx : disk x z) (dy : disk y w) :
    determines x z y w <-> Ne (x*w-z*y) 0 := by
  constructor
  . intro h det
    cases competitors x z y w dx dy det
    rename_i p hp
    cases hp
    rename_i q hq
    cases hq.2.2.2.2
    rename_i u hu
    cases hu
    rename_i v hv
    exact hv.2 (h p q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 u v hv.1)
  intro det p q hp hq a b u v d
  rw [affine p hp x z dx, affine q hq x z dx] at a
  rw [affine p hp y w dy, affine q hq y w dy] at b
  rw [affine p hp u v d, affine q hq u v d]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (x*w-z*y)*_ = 0 from ?_)).resolve_left det
  linear_combination (u*w-v*y)*a + (v*x-u*z)*b

end QuantumInfo.Born
