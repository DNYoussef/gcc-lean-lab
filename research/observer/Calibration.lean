import Anchor
import Mathlib.Tactic.LinearCombination

/-! Calibration within the algebraic equation, allowing both constants
to vary. All candidate fields share a known source and frame. -/
set_option autoImplicit false
noncomputable section
namespace Observer.Gravity
variable {P : Type}

structure Setting (P : Type) where
  point : P
  t : Real
  x : Real
  y : Real
  z : Real

def weight (a : Setting P) := metric a.t a.x a.y a.z
def readAt (R : P -> SymForm) (a : Setting P) := (R a.point).q a.t a.x a.y a.z
def sourceAt (T : P -> SymForm) (a : Setting P) :=
  readAt T a - halfTrace T a.point * weight a

/-- Every parameter pair occurs among algebraic solutions. No claim
is made that the field is the curvature of a realizable metric. -/
theorem realize (T : P -> SymForm) (k L : Real) :
    Exists fun R => Solves R T k L := by
  let b := fun p => L - k * halfTrace T p
  let R := fun p => SymForm.mk (k*(T p).tt+b p) (k*(T p).tx) (k*(T p).ty)
    (k*(T p).tz) (k*(T p).xx-b p) (k*(T p).yy-b p) (k*(T p).zz-b p)
    (k*(T p).xy) (k*(T p).xz) (k*(T p).yz)
  refine Exists.intro R ?_
  intro p t x y z
  dsimp [R, b, halfTrace, SymForm.q, metric]
  ring

theorem reading {R T : P -> SymForm} {k L : Real} (h : Solves R T k L)
    (a : Setting P) : readAt R a = k * sourceAt T a + L * weight a := by
  let p := a.point
  have ht := h p 1 0 0 0
  have hx := h p 0 1 0 0
  have hy := h p 0 0 1 0
  have hz := h p 0 0 0 1
  have tr : halfTrace R p = 2*L - k*halfTrace T p := by
    norm_num [SymForm.q, metric, halfTrace] at ht hx hy hz
    unfold halfTrace
    linarith only [ht,hx,hy,hz]
  have e := h p a.t a.x a.y a.z
  rw [tr] at e
  unfold sourceAt readAt weight
  unfold p at e
  linarith only [e]

/-- A measured change cancels the shared constant on equally normalized
directions. Source variation then fixes the coupling. -/
theorem change_reading {R T : P -> SymForm} {k L : Real} (h : Solves R T k L)
    (a b : Setting P) (same : weight a = weight b) :
    readAt R a - readAt R b = k * (sourceAt T a - sourceAt T b) := by
  rw [reading h, reading h, same]
  ring

def calibrates (T : P -> SymForm) (a b : Setting P) : Prop :=
  forall R S k L j M, Solves R T k L -> Solves S T j M ->
    readAt R a = readAt S a -> readAt R b = readAt S b ->
    k = j /\ L = M /\ field R = field S

theorem calibrates_iff (T : P -> SymForm) (a b : Setting P) :
    calibrates T a b <->
      Ne (sourceAt T a * weight b - sourceAt T b * weight a) 0 := by
  constructor
  . intro h det
    have alt : Exists fun k : Real => Exists fun L : Real =>
        (Ne k 0 \/ Ne L 0) /\ k * sourceAt T a + L * weight a = 0 /\
          k * sourceAt T b + L * weight b = 0 := by
      by_cases ha : weight a = 0
      . by_cases hb : weight b = 0
        . exact Exists.intro 0 (Exists.intro 1 (by simp [ha,hb]))
        exact Exists.intro (weight b) (Exists.intro (-sourceAt T b)
          (And.intro (Or.inl hb) (And.intro (by linarith) (by ring))))
      exact Exists.intro (weight a) (Exists.intro (-sourceAt T a)
        (And.intro (Or.inl ha) (And.intro (by ring) (by linarith))))
    cases alt
    rename_i k hk
    cases hk
    rename_i L hL
    cases realize T k L
    rename_i R r
    cases realize T 0 0
    rename_i S s
    have eq := h R S k L 0 0 r s (by rw [reading r,reading s,hL.2.1]; ring)
      (by rw [reading r,reading s,hL.2.2]; ring)
    exact hL.1.elim (fun n => n eq.1) (fun n => n eq.2.1)
  intro det R S k L j M r s ha hb
  rw [reading r, reading s] at ha hb
  have hk : k = j := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (sourceAt T a * weight b - sourceAt T b * weight a)*_ = 0
      from ?_)).resolve_left det
    linear_combination weight b * ha - weight a * hb
  have hl : L = M := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (sourceAt T a * weight b - sourceAt T b * weight a)*_ = 0
      from ?_)).resolve_left det
    linear_combination sourceAt T a * hb - sourceAt T b * ha
  refine And.intro hk (And.intro hl ?_)
  subst j
  subst M
  funext p t x y z
  exact sub_eq_zero.mp (by rw [show field R p t x y z - field S p t x y z =
    (L-L)*metric t x y z from transfer r s p t x y z, sub_self, zero_mul])

end Observer.Gravity
