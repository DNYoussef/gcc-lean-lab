import Connections.Knobs.Switch
import Connections.Knobs.Clock
import GrossmanKatz.Weighted
import GccLeanLab.LaneC5

/-!
# How a shared chart fits into a larger frame

We model a frame by the functions it uses, not by a list of expressions. Today's grammar
uses one scalar chart b for every component and a new time s = a(t) with a'(t) > 0 on an
open interval. Copy b to every component, and take the clock rate dt/ds = 1/a'(t).
Then the frame's velocity is exactly the old transformed field
b'(y) f(t, y) / a'(t) (shared_field, which holds by unfolding the definitions
and decoding the encoded state). A path solves the original equation exactly when
its encoded path solves the frame equation in new time
(shared_equation, by the chain rule both ways). Identity choices give back the original
equation (plain_equation). This covers every grammar chart that is a differentiable
bijection between open sets with nonzero slope; we check this only for the scale-dependent
chart of LaneC5, and for time we check shifted Box-Cox time to the right of the anchor and
integrated positive weights. The grammar's own chart family is not formalized.
Containment is proved only for charts meeting the stated regularity conditions.

The frame records one chart per component and a rate depending on time alone.
It contains no linear part. LinearPart handles that separately by a change of variable.
We omit mixed and moving charts, stepping, switching, reductions, the search over
expressions, endpoints and numerical accuracy.
This is textbook change of variables (standard; no source cited here).
-/

noncomputable section
namespace Connections.Knobs
open Set Function

/-- A change from old to new time on its own interval, with positive slope. -/
structure TimeChange where
  domain : Set Real
  time : Real -> Real
  speed : Real -> Real
  opened : IsOpen domain
  interval : Convex Real domain
  slope : forall t, Membership.mem domain t -> HasDerivAt time (speed t) t
  pos : forall t, Membership.mem domain t -> 0 < speed t

/-- Time obtained by integrating a positive continuous weight. -/
def weightTime (u : GK.Weight) : TimeChange where
  domain := univ
  time := u.primitive
  speed := u
  opened := isOpen_univ
  interval := convex_univ
  slope t _ := u.hasDerivAt_primitive t
  pos t _ := u.pos t

/-- Shifted Box-Cox time to the right of the anchor, including the logarithmic case.
Only the side t > a is covered. -/
def boxTime (a p : Real) : TimeChange where
  domain := Ioi a
  time t := if p = 0 then Real.log (t - a) else ((t - a) ^ p - 1) / p
  speed t := (t - a) ^ (p - 1)
  opened := isOpen_Ioi
  interval := convex_Ioi a
  slope t ht := by
    have h := (sub_pos.mpr (mem_Ioi.mp ht)).ne'
    have d := (hasDerivAt_id' t).sub_const a
    -- In the power branch the exponent cancels the normalization.
    by_cases hp : p = 0
    . subst p
      simpa [Real.rpow_neg_one, one_div] using d.log h
    . simp only [if_neg hp]
      have k := (((Real.hasDerivAt_rpow_const (p := p) (Or.inl h)).comp t d).sub_const 1).div_const p
      simpa [Function.comp_def, hp] using k
  pos t ht := Real.rpow_pos_of_pos (sub_pos.mpr ht) _

/-- The globally invertible LaneC5 chart at a positive scale. -/
def scaleChart (l : Real) (hl : 0 < l) : Charts Unit where
  D _ := univ
  R _ := univ
  b _ := GCC.f006 l
  d _ x := GCC.f006Slope l (abs x)
  sourceOpen _ := isOpen_univ
  targetOpen _ := isOpen_univ
  bij _ := bijOn_univ.mpr (GCC.f006Chart l hl).bijective
  slope _ x _ := GCC.f006_hasDerivAt hl.ne' x
  regular _ x _ := (GCC.f006Slope_pos hl (abs_nonneg x)).ne'

variable {I : Type*} [Fintype I]

/-- Component charts and the rate of old time per new time, as a function of old time. -/
structure Frame (I : Type*) [Fintype I] where
  charts : Charts I
  rate : Real -> Real

/-- Velocity in the new coordinates and new time. -/
def Frame.remainder (F : Frame I) (f : Real -> (I -> Real) -> I -> Real)
    (t : Real) (z : I -> Real) (i : I) : Real :=
  let y := F.charts.decode z
  F.rate t * (F.charts.d i (y i) * f t y i)

/-- Repeat the single old chart and take the reciprocal clock speed. -/
def shared (C : Charts Unit) (T : TimeChange) : Frame I where
  charts := {
    D := fun _ => C.D ()
    R := fun _ => C.R ()
    b := fun _ => C.b ()
    d := fun _ => C.d ()
    sourceOpen := fun _ => C.sourceOpen ()
    targetOpen := fun _ => C.targetOpen ()
    bij := fun _ => C.bij ()
    slope := fun _ => C.slope ()
    regular := fun _ => C.regular () }
  rate t := 1 / T.speed t

/-- On the clock domain the rate is positive. For a shared chart the velocity at an
encoded state is the chart velocity divided by the clock slope. This follows by
unfolding the definitions and decoding each coordinate. The solution equivalence
is proved in shared_equation. -/
theorem shared_field (C : Charts Unit) (T : TimeChange)
    (f : Real -> (I -> Real) -> I -> Real) {t : Real} (ht : Membership.mem T.domain t)
    (y : I -> Real) (hy : forall i, Membership.mem (C.D ()) (y i)) :
    0 < (shared (I := I) C T).rate t /\
    (shared C T).remainder f t (fun i => C.b () (y i)) =
      fun i => C.d () (y i) * f t y i / T.speed t := by
  refine And.intro (one_div_pos.mpr (T.pos t ht)) ?_
  -- Every encoded coordinate decodes to the original one.
  have e : (shared C T).charts.decode (fun i => C.b () (y i)) = y :=
    funext fun i => (C.bij ()).invOn_invFunOn.1 (hy i)
  funext i
  simp only [Frame.remainder, e]
  simp [shared, div_eq_mul_inv, mul_comm]

/-- On the old clock interval, applying the shared chart and inverse time change
takes exactly the original solutions to solutions with the frame velocity. -/
theorem shared_equation (C : Charts Unit) (T : TimeChange)
    (f : Real -> (I -> Real) -> I -> Real) {t : Real} (ht : Membership.mem T.domain t)
    (y : Real -> I -> Real)
    (hy : forall i, Filter.Eventually (fun s => Membership.mem (C.D ()) (y s i)) (nhds t)) :
    let z := fun s i => C.b () (y s i)
    Iff (HasDerivAt y (f t (y t)) t)
      (HasDerivAt (fun s => z (invFunOn T.time T.domain s))
        ((shared C T).remainder f t (z t)) (T.time t)) := by
  intro z
  let B : Charts I := (shared C T).charts
  have chart := component_chart (y := y) f t B.sourceOpen B.targetOpen B.bij B.slope B.regular hy
  have e : B.decode (z t) = y t :=
    funext fun i => (C.bij ()).invOn_invFunOn.1 (hy i).self_of_nhds
  let v := fun i => C.d () (y t i) * f t (y t) i
  change Iff _ (HasDerivAt z (fun i => C.d () (y t i) * f t (B.decode (z t)) i) t) at chart
  rw [e] at chart
  have vel : (shared C T).remainder f t (z t) = HSMul.hSMul (1 / T.speed t) v := by
    rw [(shared_field C T f ht (y t) (fun i => (hy i).self_of_nhds)).2]
    funext i
    simp [v, div_eq_mul_inv, mul_comm]
  rw [chart, vel]
  have inv := clock_inverse T.opened T.interval T.slope T.pos ht
  constructor
  . -- Travel from new time to old time using the inverse derivative.
    exact fun h => h.scomp_of_eq (T.time t) inv.2 inv.1.symm
  . intro h
    -- The forward clock cancels the inverse throughout a neighborhood.
    have k := h.scomp t (T.slope t ht)
    rw [smul_smul, mul_one_div_cancel (T.pos t ht).ne', one_smul] at k
    apply k.congr_of_eventuallyEq
    filter_upwards [T.opened.mem_nhds ht] with s hs
    exact congrArg z (clock_inverse T.opened T.interval T.slope T.pos hs).1.symm

/-- The scale-dependent chart of LaneC5 shared by every component, with shifted Box-Cox
time to the right of the anchor a, gives a frame in which a path solves the original
equation at t > a exactly when its encoded path solves the frame equation in new time. -/
theorem box_scale_equation {I : Type*} [Fintype I] (l : Real) (hl : 0 < l) (a p : Real)
    (f : Real -> (I -> Real) -> I -> Real) {t : Real} (ht : a < t) (y : Real -> I -> Real) :
    Iff (HasDerivAt y (f t (y t)) t)
      (HasDerivAt (fun s i => GCC.f006 l (y (invFunOn (boxTime a p).time (Ioi a) s) i))
        ((shared (scaleChart l hl) (boxTime a p)).remainder f t (fun i => GCC.f006 l (y t i)))
        ((boxTime a p).time t)) :=
  shared_equation (scaleChart l hl) (boxTime a p) f ht y
    (fun _ => Filter.Eventually.of_forall fun _ => mem_univ _)

/-- No state change and unit time speed. -/
def plain : Frame I := shared
  { D := fun _ => univ
    R := fun _ => univ
    b := fun _ => id
    d := fun _ _ => 1
    sourceOpen := fun _ => isOpen_univ
    targetOpen := fun _ => isOpen_univ
    bij := fun _ => bijOn_univ.mpr bijective_id
    slope := fun _ x _ => hasDerivAt_id x
    regular := fun _ _ _ => one_ne_zero }
  { domain := univ
    time := id
    speed := fun _ => 1
    opened := isOpen_univ
    interval := convex_univ
    slope := fun t _ => hasDerivAt_id t
    pos := fun _ _ => zero_lt_one }

/-- The identity frame leaves both velocity and the solution condition unchanged. -/
theorem plain_equation (f : Real -> (I -> Real) -> I -> Real) (y : Real -> I -> Real) (t : Real) :
    plain.remainder f = f /\
    Iff (HasDerivAt y (plain.remainder f t (y t)) t) (HasDerivAt y (f t (y t)) t) := by
  have h : plain.remainder f = f := by
    funext s x i
    -- The inverse of the identity is used only on its full domain.
    have e : plain.charts.decode x = x :=
      funext fun j => (bijOn_univ.mpr bijective_id).invOn_invFunOn.1 (mem_univ (x j))
    simp only [Frame.remainder, e]
    simp [plain, shared]
  exact And.intro h (by rw [h])

end Connections.Knobs
