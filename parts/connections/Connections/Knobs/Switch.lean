import Connections.Knobs.Chart
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Real.Sqrt

/-!
# Changing charts in the middle of a solution

Use one chart on [a,m] and a second on [m,c]. On each closed interval,
assume the transformed equation holds with two-sided derivatives, including
at its endpoints. Around each time in that interval every encoded component
must stay in its chart target. At m the first decoded state must lie in
the second chart's domain and re-encode to the second state. The decoded
pieces then join into a solution of the original equation. Both slopes
at m equal the original field there.

The comparison with other solutions assumes uniqueness for every initial
value at a. Any two solutions on [a,c] that agree at a must agree throughout
[a,c]. Gluing itself needs no uniqueness. On [0,1] the equation
y' = 2 sqrt|y| has solutions zero and t^2 that agree at zero and differ at one.
Example: for y != 0 the Riccati equation y' = a + b y + c y^2 becomes
u' = -(a u^2 + b u + c) under u = 1/y. The new field is a polynomial, so it is regular at
u = 0. But u = 0 is not the image of any real y in this chart.
Continuing through u = 0 concerns the real line with a point at infinity added.
In the real numbers the solution ends at the pole.
Not proved: existence of the pieces, continuation through u = 0, or anything about the
extended line.
These are textbook changes of variables and gluing (standard; no source cited here).
-/

noncomputable section
namespace Connections.Knobs
open Set Function Filter

/-- A differentiable bijection with nonzero slope on open sets for each coordinate. -/
structure Charts (I : Type*) where
  D : I -> Set Real
  R : I -> Set Real
  b : I -> Real -> Real
  d : I -> Real -> Real
  sourceOpen : forall i, IsOpen (D i)
  targetOpen : forall i, IsOpen (R i)
  bij : forall i, BijOn (b i) (D i) (R i)
  slope : forall i x, Membership.mem (D i) x -> HasDerivAt (b i) (d i x) x
  regular : forall i x, Membership.mem (D i) x -> Ne (d i x) 0

variable {I : Type*} [Fintype I]

/-- Decode a coordinate vector, used only inside the chart targets. -/
def Charts.decode (C : Charts I) (z : I -> Real) (i : I) :=
  invFunOn (C.b i) (C.D i) (z i)

/-- The transformed equation, requiring target membership locally at every time. -/
def Charts.Solves (C : Charts I) (f : Real -> (I -> Real) -> I -> Real)
    (z : Real -> I -> Real) (J : Set Real) : Prop :=
  forall t, Membership.mem J t ->
    (forall i, Filter.Eventually (fun s => Membership.mem (C.R i) (z s i)) (nhds t)) /\
    HasDerivAt z (fun i => C.d i (C.decode (z t) i) * f t (C.decode (z t)) i) t

/-- At m, decode in C and encode in B. The joined path solves the original
equation. If solutions on [a,c] are unique for every initial value at a,
it agrees throughout [a,c] with any solution starting at the same value. -/
theorem chart_switch {C B : Charts I} {a m c : Real} (ha : a <= m) (hc : m <= c)
    {f : Real -> (I -> Real) -> I -> Real} {z w : Real -> I -> Real}
    (hz : C.Solves f z (Icc a m)) (hw : B.Solves f w (Icc m c))
    (inside : forall i, Membership.mem (B.D i) (C.decode (z m) i))
    (convertAt : forall i, w m i = B.b i (C.decode (z m) i)) :
    let y := fun t => if t <= m then C.decode (z t) else B.decode (w t)
    let solves := fun u : Real -> I -> Real =>
      forall t, Membership.mem (Icc a c) t -> HasDerivAt u (f t (u t)) t
    solves y /\
      ((forall u v, solves u -> solves v -> u a = v a -> EqOn u v (Icc a c)) ->
       forall v, solves v -> C.decode (z a) = v a -> EqOn y v (Icc a c)) := by
  intro y solves
  -- Apply the inverse chart theorem separately on each interval.
  have decode (A : Charts I) (u : Real -> I -> Real) (J : Set Real)
      (h : A.Solves f u J) (t : Real) (ht : Membership.mem J t) :
      HasDerivAt (fun s => A.decode (u s)) (f t (A.decode (u t))) t :=
    (component_chart_decode (z := u) f t A.sourceOpen A.targetOpen A.bij
      A.slope A.regular (h t ht).1).mpr (h t ht).2
  have join : B.decode (w m) = C.decode (z m) := by
    funext i
    unfold Charts.decode
    rw [convertAt]
    exact (B.bij i).invOn_invFunOn.1 (inside i)
  have sol : solves y := by
    intro t ht
    rcases lt_trichotomy t m with h | rfl | h
    . rw [show y t = C.decode (z t) from if_pos h.le]
      apply (decode C z _ hz t (And.intro ht.1 h.le)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h] with s hs using if_pos (le_of_lt hs)
    . -- At the join, glue the derivatives on the two closed half-lines.
      rw [show y t = C.decode (z t) from if_pos le_rfl]
      have l := decode C z _ hz t (right_mem_Icc.mpr ha)
      have r := decode B w _ hw t (left_mem_Icc.mpr hc)
      rw [join] at r
      have left : HasDerivWithinAt y (f t (C.decode (z t))) (Iic t) t := l.hasDerivWithinAt.congr_of_mem
        (fun _ hs => if_pos hs) (mem_Iic.mpr le_rfl)
      have right : HasDerivWithinAt y (f t (C.decode (z t))) (Ici t) t := r.hasDerivWithinAt.congr_of_mem
        (by
          intro s hs
          rcases (mem_Ici.mp hs).eq_or_lt with e | e
          . subst s
            exact (if_pos le_rfl).trans join.symm
          . exact if_neg e.not_ge) (mem_Ici.mpr le_rfl)
      exact (left.union right).hasDerivAt (by simp)
    . rw [show y t = B.decode (w t) from if_neg h.not_ge]
      apply (decode B w _ hw t (And.intro h.le ht.2)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h] with s hs using if_neg (not_le.mpr hs)
  exact And.intro sol fun unique v hv e => unique y v sol hv ((if_pos ha).trans e)

/-- Zero and the square solve y' = 2 sqrt |y| from zero on [0,1] but disagree at one. -/
theorem switch_nonunique :
    exists u v : Real -> Real, u 0 = v 0 /\ Ne (u 1) (v 1) /\
      forall t, Membership.mem (Icc (0 : Real) 1) t ->
        HasDerivAt u (2 * Real.sqrt (abs (u t))) t /\
        HasDerivAt v (2 * Real.sqrt (abs (v t))) t := by
  refine Exists.intro (fun _ => 0) (Exists.intro (fun t => t ^ 2) ?_)
  refine And.intro (by norm_num) (And.intro (by norm_num) ?_)
  intro t ht
  -- On the right of zero the square root of the square is t.
  simp only [abs_zero, Real.sqrt_zero, mul_zero, abs_of_nonneg (sq_nonneg t),
    Real.sqrt_sq ht.1]
  exact And.intro (hasDerivAt_const t 0) (by simpa using (hasDerivAt_id' t).pow 2)

/-- The uniqueness premise of chart_switch fails for y' = 2 sqrt |y| on [0, 1]
with one component. Thus the initial state alone cannot determine the solution. -/
theorem switch_needs_uniqueness :
    Not (forall u v : Real -> Unit -> Real,
      (forall t, Membership.mem (Icc (0 : Real) 1) t ->
        HasDerivAt u (fun _ => 2 * Real.sqrt (abs (u t ()))) t) ->
      (forall t, Membership.mem (Icc (0 : Real) 1) t ->
        HasDerivAt v (fun _ => 2 * Real.sqrt (abs (v t ()))) t) ->
      u 0 = v 0 -> EqOn u v (Icc 0 1)) := by
  intro H
  match switch_nonunique with
  | Exists.intro u (Exists.intro v (And.intro h0 (And.intro h1 hd))) =>
    have e := H (fun t _ => u t) (fun t _ => v t)
      (fun t ht => hasDerivAt_pi.mpr fun _ => (hd t ht).1)
      (fun t ht => hasDerivAt_pi.mpr fun _ => (hd t ht).2)
      (funext fun _ => h0) (right_mem_Icc.mpr zero_le_one)
    exact h1 (congrFun e ())

/-- At a nonzero state the Riccati equation is equivalent to its reciprocal form.
The coefficients can be the values of time-dependent functions at this time. -/
theorem riccati_switch {y : Real -> Real} {t : Real} (h : Ne (y t) 0) (a b c : Real) :
    let u := fun s => Inv.inv (y s)
    Iff (HasDerivAt y (a + b * y t + c * y t ^ 2) t)
      (HasDerivAt u (-(a * u t ^ 2 + b * u t + c)) t) := by
  intro u
  constructor
  . intro hy
    convert hy.inv h using 1
    dsimp [u]
    field_simp
  . intro hu
    -- Taking the reciprocal twice gives the original path.
    have k := hu.inv (inv_ne_zero h)
    simp only [u] at k
    convert k using 1
    . funext s
      exact (inv_inv (y s)).symm
    . field_simp

/-- Remark: the reciprocal field is a polynomial, so it is differentiable at u = 0
with derivative -b. A nonzero real y never has 1/y = 0, so u = 0 lies outside the
image of the real chart. -/
theorem riccati_zero (a b c : Real) :
    HasDerivAt (fun u : Real => -(a * u ^ 2 + b * u + c)) (-b) 0 /\
    forall y : Real, Ne y 0 -> Ne (Inv.inv y) 0 := by
  have h := hasDerivAt_id' (0 : Real)
  refine And.intro ?_ (fun _ hy => inv_ne_zero hy)
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, mul_one, zero_add] using
    ((((h.pow 2).const_mul a).add (h.const_mul b)).add_const c).neg

end Connections.Knobs
