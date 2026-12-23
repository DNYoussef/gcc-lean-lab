import QuantumInfo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Archimedean

/-! A real two-dimensional, trace-one effect version of a Gleason rule.
Compare Busch (quant-ph/9909073) and Caves et al. (quant-ph/0306179).
Only equal mixtures are assumed, without continuity. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace QuantumInfo.Born
open Matrix

def disk (x z : Real) : Prop := x^2 + z^2 <= 1

def bloch (x z : Real) : Rebit := Matrix.of fun i j =>
  if i = j then (if i then (1-z)/2 else (1+z)/2) else x/2

structure Assignment (p : Real -> Real -> Real) : Prop where
  center : p 0 0 = 1/2
  nonneg : forall x z, disk x z -> 0 <= p x z
  mix : forall x z y w, disk x z -> disk y w ->
    p ((x+y)/2) ((z+w)/2) = (p x z + p y w)/2

/-- Any nonzero deviation from the affine interpolant would double at each
step toward a new point in the interval, contradicting the uniform bound. -/
private theorem axis (f : Real -> Real) (hf : forall t, t^2 <= 1 -> 0 <= f t)
    (h : forall s t, s^2 <= 1 -> t^2 <= 1 -> f ((s+t)/2) = (f s + f t)/2)
    (r : Real) (hr : r^2 <= 1) :
    f r = f 0 + (f 1 - f 0)*r := by
  let e := fun t => f 0 + (f 1 - f 0)*t - f t
  have m := h 1 (-1) (by norm_num) (by norm_num)
  norm_num at m
  have bound (n : Nat) (t : Real) (ht : t^2 <= 1) :
      ((n : Real)+1)*e t <= 2*f 0 := by
    induction n generalizing t with
    | zero =>
      have a := hf 1 (by norm_num)
      have b := hf (-1) (by norm_num)
      simp only [e, Nat.cast_zero, zero_add, one_mul]
      nlinarith [hf t ht, mul_nonneg a (show 0 <= 1-t by nlinarith),
        mul_nonneg b (show 0 <= 1+t by nlinarith), congrArg (fun u => u*t) m]
    | succ n ih =>
      have step : Exists fun s => s^2 <= 1 /\ e s = 2*e t := by
        by_cases a : 0 <= t
        . refine Exists.intro (2*t-1) (And.intro (by nlinarith) ?_)
          have b := h (2*t-1) 1 (by nlinarith) (by norm_num)
          rw [show (2*t-1+1)/2 = t by ring] at b
          unfold e
          linarith
        . refine Exists.intro (2*t+1) (And.intro (by nlinarith) ?_)
          have b := h (2*t+1) (-1) (by nlinarith) (by norm_num)
          rw [show (2*t+1 + -1)/2 = t by ring] at b
          unfold e
          linarith
      cases step
      rename_i s hse
      cases hse
      rename_i hs he
      have b := ih s hs
      rw [he] at b
      push_cast
      by_cases a : 0 <= e t
      . nlinarith [mul_nonneg (show 0 <= (n : Real) from Nat.cast_nonneg n) a]
      . exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge a))
          (by linarith [hf 0 (by norm_num)])
  have upper (t : Real) (ht : t^2 <= 1) : e t <= 0 := by
    by_contra! a
    cases exists_nat_gt (2*f 0 / e t)
    rename_i n hn
    have hn' := mul_lt_mul_of_pos_right hn a
    rw [show 2*f 0 / e t * e t = 2*f 0 by field_simp] at hn'
    linarith [bound n t ht]
  have a := upper r hr
  have b := upper (-r) (by nlinarith)
  have c := h r (-r) hr (by nlinarith)
  rw [add_neg_cancel, zero_div] at c
  unfold e at a b
  linarith

private theorem trace_bloch (D : Rebit) (x z : Real) :
    trace (D * bloch x z) = D false false * ((1+z)/2) +
      D true true * ((1-z)/2) + (D false true + D true false) * (x/2) := by
  simp [trace, mul_apply, bloch]
  ring

theorem born (p : Real -> Real -> Real) (h : Assignment p) :
    ExistsUnique fun D : Rebit => D.PosSemidef /\ trace D = 1 /\
      forall x z, disk x z -> p x z = trace (D * bloch x z) := by
  let D := bloch (2*p 1 0-1) (2*p 0 1-1)
  have repr (x z : Real) (d : disk x z) : p x z = trace (D * bloch x z) := by
    unfold disk at d
    have dx : x^2 <= 1 := by linarith [sq_nonneg z]
    have dz : z^2 <= 1 := by linarith [sq_nonneg x]
    have a := axis (fun s => p s 0)
      (fun t ht => h.nonneg t 0 (by simpa [disk] using ht))
      (fun s t hs ht => by
        simpa using h.mix s 0 t 0
          (by simpa [disk] using hs) (by simpa [disk] using ht)) x dx
    have b := axis (p 0)
      (fun t ht => h.nonneg 0 t (by simpa [disk] using ht))
      (fun s t hs ht => by
        simpa using h.mix 0 s 0 t
          (by simpa [disk] using hs) (by simpa [disk] using ht)) z dz
    have c := h.mix x z 0 0 d (by norm_num [disk])
    have e := h.mix x 0 0 z (by simpa [disk] using dx) (by simpa [disk] using dz)
    simp [h.center] at a b c e
    rw [trace_bloch]
    simp [D, bloch]
    linarith
  have pos : D.PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    . unfold IsHermitian
      ext i j
      cases i <;> cases j <;> simp [D, bloch]
    intro v
    simp [dotProduct, mulVec]
    let u := v false
    let w := v true
    by_cases a : u^2+w^2 = 0
    . have hu : v false = 0 := by change u = 0; nlinarith [sq_nonneg w]
      have hw : v true = 0 := by change w = 0; nlinarith [sq_nonneg u]
      simp [hu, hw]
    have d : disk (2*u*w/(u^2+w^2)) ((u^2-w^2)/(u^2+w^2)) := by
      unfold disk
      apply le_of_eq
      field_simp
      ring
    have k := h.nonneg _ _ d
    rw [repr _ _ d, trace_bloch] at k
    have m := mul_nonneg (show 0 <= u^2+w^2 by positivity) k
    convert m using 1
    unfold u w at a
    unfold u w
    field_simp
    ring
  refine Exists.intro D (And.intro (And.intro pos (And.intro ?_ repr)) ?_)
  . simp [D, bloch, trace]
    ring
  intro E he
  have eq (x z : Real) (d : disk x z) := (he.2.2 x z d).symm.trans (repr x z d)
  have a := eq 1 0 (by norm_num [disk])
  have b := eq 0 1 (by norm_num [disk])
  have c := eq 0 (-1) (by norm_num [disk])
  have sym : E true false = E false true := by
    simpa using he.1.1.apply false true
  simp only [trace_bloch] at a b c
  norm_num [D, bloch] at a b c
  ext i j
  cases i <;> cases j <;> simp [D, bloch] <;> linarith

/-- Binary normalization and perfect axial calibration alone permit a
nonlinear assignment. Even its values on sharp effects cannot be Born. -/
theorem without_mixing :
    Exists fun q : Real -> Real -> Real =>
      q 0 1 = 1 /\ q 0 (-1) = 0 /\
      (forall x z, disk x z -> 0 <= q x z /\ q x z + q (-x) (-z) = 1) /\
      Not (Exists fun D : Rebit => forall x z : Real, x^2 + z^2 = 1 ->
        q x z = trace (D * bloch x z)) := by
  refine Exists.intro (fun _ z => (1 + z^3)/2)
    (And.intro (by norm_num) (And.intro (by norm_num) (And.intro ?_ ?_)))
  . intro x z d
    unfold disk at d
    constructor
    . nlinarith [mul_nonneg (show 0 <= z+1 by nlinarith [sq_nonneg x])
        (show 0 <= z^2-z+1 by nlinarith [sq_nonneg (z-1/2)])]
    . ring
  intro hx
  cases hx
  rename_i D hD
  have a := hD 0 1 (by norm_num)
  have b := hD 0 (-1) (by norm_num)
  have c := hD (3/5) (4/5) (by norm_num)
  have d := hD (-3/5) (4/5) (by norm_num)
  simp only [trace_bloch] at a b c d
  linarith

end QuantumInfo.Born
