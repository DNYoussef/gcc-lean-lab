import StateSpace
import Mathlib.Data.Real.Sqrt

/-! Three pair experiments. A global model means that one probability
table on three preassigned bits gives all three observed pair tables.
The disk example uses separate preparation and test experiments. -/
set_option autoImplicit false
noncomputable section
namespace Observer.PatchGeometry

abbrev Triple := Bool -> Bool -> Bool -> Real

/-- The unbiased pair table with disagreement probability d. -/
def pair (d : Real) (i j : Bool) : Real := if i = j then (1-d)/2 else d/2

theorem local_table {d : Real} (hd : 0 <= d) (hu : d <= 1) :
    (forall i j, 0 <= pair d i j) /\
    (forall i, pair d i false + pair d i true = 1/2) /\
    (forall j, pair d false j + pair d true j = 1/2) /\
    pair d false true + pair d true false = d := by
  refine And.intro (fun i j => ?_) (And.intro (fun i => ?_) (And.intro (fun j => ?_) ?_))
  . unfold pair
    split <;> linarith
  . cases i <;> simp [pair] <;> ring
  . cases j <;> simp [pair] <;> ring
  . simp [pair]

/-- The three marginal equations already imply total mass one. -/
structure Joint (x y z : Real) (p : Triple) : Prop where
  nonneg : forall i j k, 0 <= p i j k
  ab : forall i j, p i j false + p i j true = pair x i j
  bc : forall j k, p false j k + p true j k = pair y j k
  ac : forall i k, p i false k + p i true k = pair z i k

variable {x y z : Real} {p : Triple}

theorem mass (h : Joint x y z p) :
    Finset.univ.sum (fun i => Finset.univ.sum (fun j => p i j false + p i j true)) = 1 := by
  simp only [h.ab, Fintype.sum_bool]
  simp [pair]
  ring

/-- Triangle inequalities alone miss the upper bound on the perimeter. -/
theorem joint_iff (x y z : Real) :
    (Exists fun p => Joint x y z p) <->
      x <= y+z /\ y <= x+z /\ z <= x+y /\ x+y+z <= 2 := by
  constructor
  . intro ex
    cases ex
    rename_i p h
    have a := h.ab false false
    have b := h.bc false false
    have c := h.ac false false
    have d := h.ab false true
    have e := h.bc false true
    have f := h.ac false true
    have g := h.ab true false
    have k := h.ab true true
    have m := h.bc true false
    simp [pair] at a b c d e f g k m
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . linarith [h.nonneg false false true, h.nonneg true true false]
    . linarith [h.nonneg true false false, h.nonneg false true true]
    . linarith [h.nonneg false true false, h.nonneg true false true]
    . linarith [h.nonneg false false false, h.nonneg true true true]
  . intro h
    have a := h.1
    have b := h.2.1
    have c := h.2.2.1
    have d := h.2.2.2
    refine Exists.intro (fun i j k =>
      if i = j then (if j = k then (2-x-y-z)/4 else (y+z-x)/4)
      else (if j = k then (x+z-y)/4 else (x+y-z)/4)) ?_
    constructor
    . intro i j k
      split <;> split <;> linarith
    all_goals intro i j; cases i <;> cases j <;> simp [pair] <;> ring

/-- Disjoint supports can produce identical pair data, even with labels. -/
def parity (b i j k : Bool) : Real := if xor (xor i j) k = b then 1/4 else 0

theorem parity_blind :
    (forall b, Joint (1/2) (1/2) (1/2) (parity b)) /\
    (forall i j k, parity true i j k * parity false i j k = 0) := by
  constructor
  . intro b
    constructor
    . intro i j k
      unfold parity
      split <;> norm_num
    all_goals intro i j; cases b <;> cases i <;> cases j <;> norm_num [pair, parity]
  . intro i j k
    cases i <;> cases j <;> cases k <;> norm_num [parity]

open QuantumInfo.Born

structure Axis where
  u : Real
  w : Real
  unit : u^2 + w^2 = 1

/-- Probability that the two signs disagree, with visibility v. -/
def gap (v : Real) (a b : Axis) := (1-v*(a.u*b.u+a.w*b.w))/2

def sign (i : Bool) : Real := if i then 1 else -1

/-- Draw the first sign fairly, then prepare its signed state at
visibility v. Each preparation obeys the disk rule in Born.lean.
The table uses one half times the predicted probability of the second sign. -/
theorem preparation {v : Real} (lo : 0 <= v) (hi : v <= 1) (a b : Axis) (i j : Bool) :
    let q := predict (sign i*v*a.u) (sign i*v*a.w)
    Assignment q /\ disk (sign j*b.u) (sign j*b.w) /\
      pair (gap v a b) i j = q (sign j*b.u) (sign j*b.w) / 2 := by
  dsimp only
  constructor
  . apply predict_assignment
    unfold disk
    have h : v^2 <= 1 := by nlinarith
    cases i <;> simp [sign] <;> linear_combination h + v^2*a.unit
  constructor
  . cases j <;> simpa [disk, sign] using b.unit.le
  . cases i <;> cases j <;> simp [pair, gap, sign, predict] <;> ring

theorem compatible {v : Real} (lo : 0 <= v) (hi : v <= 1) (a b : Axis) :
    0 <= gap v a b /\ gap v a b <= 1 := by
  have h := preparation lo hi a b true false
  have k := preparation lo hi a b true true
  have m := div_nonneg (h.1.nonneg _ _ h.2.1) (show (0:Real) <= 2 by norm_num)
  have n := div_nonneg (k.1.nonneg _ _ k.2.1) (show (0:Real) <= 2 by norm_num)
  rw [<- h.2.2] at m
  rw [<- k.2.2] at n
  simp [pair] at m n
  constructor <;> linarith

/-- At known positive visibility, disagreement gives squared chord length.
At zero visibility every pair has the same table. -/
theorem chord {v : Real} (lo : 0 < v) (a b : Axis) :
    (a.u-b.u)^2 + (a.w-b.w)^2 = (4*gap v a b - 2*(1-v))/v := by
  rw [eq_div_iff lo.ne']
  unfold gap
  linear_combination v*a.unit + v*b.unit

private theorem bound {v t : Real} (lo : 0 <= v) (hi : v <= 2/3)
    (h : -3 <= 2*t) : -1 <= v*t := by
  nlinarith [mul_le_mul_of_nonneg_left h lo]

/-- Every triple has a joint table at low enough visibility. The table
may depend on the triple. No single joint over all settings is assumed. -/
theorem low_visibility {v : Real} (lo : 0 <= v) (hi : v <= 2/3)
    (a b c : Axis) :
    Exists fun p => Joint (gap v a b) (gap v b c) (gap v a c) p := by
  apply (joint_iff ..).mpr
  unfold gap
  have h := a.unit
  have k := b.unit
  have m := c.unit
  let x := a.u*b.u + a.w*b.w
  let y := b.u*c.u + b.w*c.w
  let z := a.u*c.u + a.w*c.w
  have r := bound (t := x-y-z) lo hi (by
    unfold x y z
    nlinarith [sq_nonneg (a.u+b.u-c.u), sq_nonneg (a.w+b.w-c.w)])
  have s := bound (t := y-x-z) lo hi (by
    unfold x y z
    nlinarith [sq_nonneg (b.u+c.u-a.u), sq_nonneg (b.w+c.w-a.w)])
  have t := bound (t := z-x-y) lo hi (by
    unfold x y z
    nlinarith [sq_nonneg (a.u+c.u-b.u), sq_nonneg (a.w+c.w-b.w)])
  have u := bound (t := x+y+z) lo hi (by
    unfold x y z
    nlinarith [sq_nonneg (a.u+b.u+c.u), sq_nonneg (a.w+b.w+c.w)])
  unfold x y z at r s t u
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)) <;> linarith only [r,s,t,u]

/-- The three directions are separated by 120 degrees. -/
theorem trine :
    Exists fun a : Axis => Exists fun b : Axis => Exists fun c : Axis =>
      forall v, gap v a b = (2+v)/4 /\ gap v b c = (2+v)/4 /\ gap v a c = (2+v)/4 := by
  have h := Real.sq_sqrt (show (0:Real) <= 3 by norm_num)
  refine Exists.intro (Axis.mk 1 0 (by norm_num)) (Exists.intro
    (Axis.mk (-1/2) (Real.sqrt 3/2) (by nlinarith)) (Exists.intro
    (Axis.mk (-1/2) (-Real.sqrt 3/2) (by nlinarith)) ?_))
  intro v
  simp only [gap]
  refine And.intro (by ring) (And.intro ?_ (by ring))
  linear_combination v/8*h

/-- Sharp threshold for a joint per triple, not simultaneous measurement
of the effects. For v in [0,1] all pairs have uniform one-bit marginals
by compatible and local_table, including above this threshold. -/
theorem threshold {v : Real} (lo : 0 <= v) :
    (forall a b c : Axis, Exists fun p =>
      Joint (gap v a b) (gap v b c) (gap v a c) p) <-> v <= 2/3 := by
  constructor
  . intro h
    cases trine
    rename_i a ha
    cases ha
    rename_i b hb
    cases hb
    rename_i c hc
    have e := ((joint_iff ..).mp (h a b c)).2.2.2
    rw [(hc v).1, (hc v).2.1, (hc v).2.2] at e
    linarith
  . exact low_visibility lo

/-- Without calibration, even positive visibility can hide the distance.
An orthogonal pair would always disagree half the time, so here we
compare a repeated direction with a distinct direction at unit visibility. -/
theorem unknown_visibility :
    Exists fun a : Axis => Exists fun b : Axis =>
      pair (gap (3/5) a a) = pair (gap 1 a b) /\
      (a.u-b.u)^2 + (a.w-b.w)^2 = 4/5 := by
  refine Exists.intro (Axis.mk 1 0 (by norm_num)) (Exists.intro
    (Axis.mk (3/5) (4/5) (by norm_num)) ?_)
  norm_num [gap]

/-- Test for a planar unit-vector realization from three pair records,
at visibility one. The numbers x, y, z are signed correlations, obtained
by subtracting twice each disagreement probability from one. The equality
on the right is the vanishing of the three-vector Gram determinant. -/
theorem planar_iff (hx : x^2 <= 1) (hz : z^2 <= 1) :
    (Exists fun a : Axis => Exists fun b : Axis => Exists fun c : Axis =>
      1-2*gap 1 a b = x /\ 1-2*gap 1 b c = y /\ 1-2*gap 1 a c = z) <->
      (y-x*z)^2 = (1-x^2)*(1-z^2) := by
  have dot (a b : Axis) : 1-2*gap 1 a b = a.u*b.u+a.w*b.w := by
    unfold gap
    ring
  constructor
  . intro ex
    cases ex
    rename_i a ha
    cases ha
    rename_i b hb
    cases hb
    rename_i c hc
    have det (d : Axis) :
        1-(a.u*d.u+a.w*d.w)^2 = (a.u*d.w-a.w*d.u)^2 := by
      linear_combination -a.unit - (a.u^2+a.w^2)*d.unit
    have proj : b.u*c.u+b.w*c.w - (a.u*b.u+a.w*b.w)*(a.u*c.u+a.w*c.w) =
        (a.u*b.w-a.w*b.u)*(a.u*c.w-a.w*c.u) := by
      linear_combination -(b.u*c.u+b.w*c.w)*a.unit
    rw [<- hc.1, <- hc.2.1, <- hc.2.2, dot, dot, dot, det, det, proj, mul_pow]
  . intro h
    let s := Real.sqrt (1-x^2)
    have hs : s^2 = 1-x^2 := Real.sq_sqrt (sub_nonneg.mpr hx)
    have other : Exists fun t : Real => t^2 = 1-z^2 /\ s*t = y-x*z := by
      by_cases n : s = 0
      . rw [<- hs,n] at h
        refine Exists.intro _ (And.intro (Real.sq_sqrt (sub_nonneg.mpr hz)) ?_)
        rw [n,zero_mul]
        nlinarith
      . refine Exists.intro ((y-x*z)/s) (And.intro ?_ (by field_simp))
        rw [div_pow, div_eq_iff (pow_ne_zero 2 n), hs, h, mul_comm]
    cases other
    rename_i t ht
    refine Exists.intro (Axis.mk 1 0 (by norm_num)) (Exists.intro
      (Axis.mk x s (by linarith)) (Exists.intro (Axis.mk z t (by linarith [ht.1])) ?_))
    rw [dot, dot, dot]
    simp [ht.2]

/-- Pairwise independent fair bits admit a joint table but cannot all be
pair experiments of the unit-visibility planar model. -/
theorem fair_not_planar :
    Not (Exists fun a : Axis => Exists fun b : Axis => Exists fun c : Axis =>
      gap 1 a b = 1/2 /\ gap 1 b c = 1/2 /\ gap 1 a c = 1/2) := by
  intro ex
  cases ex
  rename_i a ha
  cases ha
  rename_i b hb
  cases hb
  rename_i c hc
  have h := (planar_iff (x := 0) (y := 0) (z := 0) (by norm_num) (by norm_num)).mp
    (Exists.intro a (Exists.intro b (Exists.intro c (by norm_num [hc.1,hc.2.1,hc.2.2]))))
  norm_num at h

end Observer.PatchGeometry

#print axioms Observer.PatchGeometry.local_table
#print axioms Observer.PatchGeometry.mass
#print axioms Observer.PatchGeometry.joint_iff
#print axioms Observer.PatchGeometry.parity_blind
#print axioms Observer.PatchGeometry.preparation
#print axioms Observer.PatchGeometry.compatible
#print axioms Observer.PatchGeometry.chord
#print axioms Observer.PatchGeometry.low_visibility
#print axioms Observer.PatchGeometry.trine
#print axioms Observer.PatchGeometry.threshold
#print axioms Observer.PatchGeometry.unknown_visibility
#print axioms Observer.PatchGeometry.planar_iff
#print axioms Observer.PatchGeometry.fair_not_planar
