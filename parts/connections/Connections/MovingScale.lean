import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Certified intervals for normalization over a moving range. -/
namespace Connections.MovingScale

/-- The loss for a constant column is zero. -/
noncomputable def scale (lo hi x : Real) : Real :=
  if hi = lo then 0 else (x - lo) / (hi - lo)

/-- Upper endpoint for a protected point at or below b. -/
noncomputable def upper (left b x : Real) := min 1 (scale left b x)

/-- Lower endpoint for any point whose value is at least v. -/
noncomputable def lower (a right v : Real) := max 0 (scale a right v)

/-- The final interval contains the known interval and stays inside
the outer limits. No endpoint has to be attained by a particular key. -/
structure Band where
  left : Real
  lo : Real
  a : Real
  b : Real
  hi : Real
  right : Real
  h1 : left <= lo
  h2 : lo <= a
  h3 : a <= b
  h4 : b <= hi
  h5 : hi <= right

theorem scaleUpper (d : Band) {x : Real} (hx : d.lo <= x) (hb : x <= d.b) :
    scale d.lo d.hi x <= upper d.left d.b x := by
  have l := d.h1
  have r := d.h4
  have lx : 0 <= x - d.left := by linarith
  have unit : scale d.lo d.hi x <= 1 := by
    unfold scale
    split
    . exact zero_le_one
    . have pos : 0 < d.hi - d.lo := by
        exact sub_pos.mpr (lt_of_le_of_ne (by linarith) (Ne.symm (by assumption)))
      field_simp
      linarith
  apply le_min unit
  by_cases deg : d.b = d.left
  . have z : x = d.lo := by linarith
    simp [scale,deg,z]
  have wide : 0 < d.b - d.left :=
    sub_pos.mpr (lt_of_le_of_ne (by linarith) (Ne.symm deg))
  unfold scale
  rw [if_neg deg]
  split
  . exact div_nonneg lx (le_of_lt wide)
  . have pos : 0 < d.hi - d.lo := by
      exact sub_pos.mpr (lt_of_le_of_ne (by linarith) (Ne.symm (by assumption)))
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr hb),
      mul_nonneg lx (sub_nonneg.mpr r)]

theorem scaleLower (d : Band) {x v : Real} (hx : d.lo <= x)
    (hh : x <= d.hi) (hv : v <= x) :
    lower d.a d.right v <= scale d.lo d.hi x := by
  have l := d.h2
  have r := d.h5
  have nx := sub_nonneg.mpr hx
  have nonneg : 0 <= scale d.lo d.hi x := by
    unfold scale
    split
    . exact le_refl _
    . exact div_nonneg nx (sub_nonneg.mpr (le_trans hx hh))
  apply max_le nonneg
  by_cases deg : d.right = d.a
  . simpa [scale,deg] using nonneg
  have wide : 0 < d.right - d.a := sub_pos.mpr
    (lt_of_le_of_ne (by linarith [d.h3,d.h4]) (Ne.symm deg))
  unfold scale
  rw [if_neg deg]
  split
  . exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt wide)
  . have pos : 0 < d.hi - d.lo := by
      exact sub_pos.mpr (lt_of_le_of_ne (by linarith) (Ne.symm (by assumption)))
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr hh),
      mul_nonneg nx (sub_nonneg.mpr r),
      mul_nonneg (sub_nonneg.mpr hv) (le_of_lt pos)]

variable {K T : Type} [LinearOrder T]

/-- Keys index the surviving alternatives in a particular completion. -/
structure Column (K : Type) extends Band where
  value : K -> Real
  optimistic : K -> Real
  inside : forall k, lo <= value k
  below : forall k, value k <= hi
  valid : forall k, optimistic k <= value k

noncomputable def loss (d : Column K) (k : K) := scale d.lo d.hi (d.value k)
noncomputable def high (d : Column K) (k : K) := upper d.left d.b (d.value k)
noncomputable def low (d : Column K) (k : K) := lower d.a d.right (d.optimistic k)

variable (p q r : Column K)

/-- The largest of the three supplied quantities at key k. -/
noncomputable def worst (f : Column K -> K -> Real) (k : K) :=
  max (f p k) (max (f q k) (f r k))

/-- First compare worst loss, then the given secondary order. -/
def Winner (tie : K -> T) (k : K) : Prop :=
  forall y, worst p q r loss k <= worst p q r loss y /\
    (worst p q r loss k = worst p q r loss y -> tie k <= tie y)

/-- For every rival outside the proposed set, a strict primary gap suffices.
Members of the set must agree on all three values and on the tie breaker.
The gap would contradict the bounds at k itself if k were outside. -/
theorem allWinners (tie : K -> T) (keep : K -> Prop) (k : K)
    (hp : p.value k <= p.b) (hq : q.value k <= q.b) (hr : r.value k <= r.b)
    (clones : forall x, keep x -> p.value x = p.value k /\ q.value x = q.value k /\
      r.value x = r.value k /\ tie x = tie k)
    (gap : forall y, Not (keep y) -> worst p q r high k < worst p q r low y)
    (x : K) : Winner p q r tie x <-> keep x := by
  have top : worst p q r loss k <= worst p q r high k :=
    max_le_max (scaleUpper p.toBand (p.inside k) hp)
      (max_le_max (scaleUpper q.toBand (q.inside k) hq) (scaleUpper r.toBand (r.inside k) hr))
  have bottom (d : Column K) (y : K) : low d y <= loss d y :=
    scaleLower d.toBand (d.inside y) (d.below y) (d.valid y)
  have better (y : K) (out : Not (keep y)) : worst p q r loss k < worst p q r loss y :=
    lt_of_le_of_lt top (lt_of_lt_of_le (gap y out)
      (max_le_max (bottom p y) (max_le_max (bottom q y) (bottom r y))))
  have same (y : K) (hy : keep y) : worst p q r loss y = worst p q r loss k := by
    have h := clones y hy
    simp only [worst, loss, h.1,h.2.1,h.2.2.1]
  constructor
  . intro win
    by_contra out
    exact (not_lt_of_ge (win k).1) (better x out)
  . intro kept y
    rw [same x kept, (clones x kept).2.2.2]
    by_cases hy : keep y
    . rw [same y hy, (clones y hy).2.2.2]
      exact And.intro (le_refl _) (fun _ => le_refl _)
    . exact And.intro (le_of_lt (better y hy)) (fun eq => False.elim (ne_of_lt (better y hy) eq))

end Connections.MovingScale
