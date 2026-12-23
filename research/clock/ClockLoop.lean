import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Stationary time tilt, with the spatial length in the squared coframe.
A prescribed reciprocal guide pairs each point with its reverse traversal.
All densities below use the forward parameter, including the reverse time
density. Sections may be integrated separately at corners.
-/

noncomputable section
open MeasureTheory
namespace Warp.ClockLoop

/-- Nonnegative coframe time selects the future null branch. -/
theorem future {A L w t : Real} (ha : 0 < A) (hl : 0 <= L)
    (ht : 0 <= t - w) (hn : -(A ^ 2) * (t - w) ^ 2 + L ^ 2 = 0) :
    t = L / A + w := by
  have hs : ((t - w) * A) ^ 2 = L ^ 2 := by
    rw [mul_pow]
    linarith
  have he : (t - w) * A = L := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hp | hm
    exact hp
    linarith [mul_nonneg ht ha.le]
  linarith [(eq_div_iff ha.ne').mpr he]

abbrev Density := Real -> Real
abbrev FiniteTime (f : Density) := IntervalIntegrable f volume 0 1
def total (f : Density) := intervalIntegral f 0 1 volume

/-- q is the common optical length density. w is chi times signed dx. -/
def delay (q w : Density) : Real :=
  total (fun s => q s + w s) - total (fun s => q s - w s)

variable {q w F dF : Density}

theorem reciprocal (hq : FiniteTime q) (hw : FiniteTime w) :
    delay q w = 2 * total w := by
  unfold delay total
  rw [intervalIntegral.integral_add hq hw, intervalIntegral.integral_sub hq hw]
  ring

/-- The two time densities can be supplied directly, with future and
null conditions imposed at corresponding points on the guide. -/
theorem from_metric {A L t u : Density}
    (hq : FiniteTime (fun s => L s / A s)) (hw : FiniteTime w)
    (ha : forall s, Set.Icc 0 1 s -> 0 < A s)
    (hl : forall s, Set.Icc 0 1 s -> 0 <= L s)
    (ht : forall s, Set.Icc 0 1 s -> 0 <= t s - w s)
    (hu : forall s, Set.Icc 0 1 s -> 0 <= u s + w s)
    (hn : forall s, Set.Icc 0 1 s ->
      -(A s ^ 2) * (t s - w s) ^ 2 + L s ^ 2 = 0)
    (hm : forall s, Set.Icc 0 1 s ->
      -(A s ^ 2) * (u s + w s) ^ 2 + L s ^ 2 = 0) :
    total t - total u = 2 * total w := by
  have et : Set.EqOn t (fun s => L s / A s + w s) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro s hs
    exact future (ha s hs) (hl s hs) (ht s hs) (hn s hs)
  have eu : Set.EqOn u (fun s => L s / A s - w s) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro s hs
    exact future (ha s hs) (hl s hs) (w := -w s) (t := u s)
      (by simpa using hu s hs) (by simpa using hm s hs)
  unfold total
  rw [intervalIntegral.integral_congr et, intervalIntegral.integral_congr eu]
  exact reciprocal hq hw

theorem reverse (q w : Density) : delay q (fun s => -w s) = -delay q w := by
  unfold delay
  rw [neg_sub]
  simp only [sub_eq_add_neg, neg_neg]

/-- An offset pulled back to an open leg leaves a boundary term. -/
theorem offset (hq : FiniteTime q) (hw : FiniteTime w) (hd : FiniteTime dF)
    (hc : ContinuousOn F (Set.Icc 0 1))
    (hf : forall s, Set.Ioo 0 1 s -> HasDerivAt F (dF s) s) :
    delay q (fun s => w s + dF s) = delay q w + 2 * (F 1 - F 0) := by
  rw [reciprocal hq (hw.add hd), reciprocal hq hw]
  unfold total
  rw [intervalIntegral.integral_add hw hd,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hf hd]
  ring

theorem closed_offset (hq : FiniteTime q) (hw : FiniteTime w) (hd : FiniteTime dF)
    (hc : ContinuousOn F (Set.Icc 0 1))
    (hf : forall s, Set.Ioo 0 1 s -> HasDerivAt F (dF s) s) (h : F 1 = F 0) :
    delay q (fun s => w s + dF s) = delay q w := by
  rw [offset hq hw hd hc hf, h, sub_self, mul_zero, add_zero]

/-- Each leg's final offset matches its successor's initial offset.
Derivatives need not match at the joins. -/
theorem piecewise_offset {I : Type} [Fintype I] (nextLeg : Equiv.Perm I)
    {q w F dF : I -> Density}
    (hq : forall j, FiniteTime (q j)) (hw : forall j, FiniteTime (w j))
    (hd : forall j, FiniteTime (dF j))
    (hc : forall j, ContinuousOn (F j) (Set.Icc 0 1))
    (hf : forall j s, Set.Ioo 0 1 s -> HasDerivAt (F j) (dF j s) s)
    (join : forall j, F j 1 = F (nextLeg j) 0) :
    Finset.univ.sum (fun j => delay (q j) (fun s => w j s + dF j s)) =
      Finset.univ.sum (fun j => delay (q j) (w j)) := by
  have eq j := offset (hq j) (hw j) (hd j) (hc j) (hf j)
  simp only [eq, join, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub]
  rw [Equiv.sum_comp nextLeg (fun j => 2 * F j 0), sub_self, add_zero]

private theorem const_delay {c : Real} (hq : FiniteTime q)
    (h : Set.EqOn w (fun _ => c) (Set.Icc 0 1)) : delay q w = 2 * c := by
  have e : Set.EqOn w (fun _ => c) (Set.uIcc 0 1) := by
    rwa [Set.uIcc_of_le zero_le_one]
  have hw : FiniteTime w := (intervalIntegrable_const (c := c)).congr
    (e.symm.mono Set.uIoc_subset_uIcc)
  rw [reciprocal hq hw]
  unfold total
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const]
  simp

/-- Cartesian labels in the equatorial plane. chi takes squared radius.
The four legs start at (-5,0), (5,0), (5,h), (-5,h), respectively. -/
def rectangle (h : Real) (chi q1 q2 q3 q4 : Density) : Real :=
  delay q1 (fun s => chi ((10*s - 5)^2) * 10) +
  delay q2 (fun s => chi (5^2 + (h*s)^2) * 0) +
  delay q3 (fun s => chi ((5 - 10*s)^2 + h^2) * (-10)) +
  delay q4 (fun s => chi ((-5)^2 + (h - h*s)^2) * 0)

variable {chi q1 q2 q3 q4 : Density}

/-- The taper is arbitrary. The connectors have zero horizontal derivative. -/
theorem horizontal {h i o : Real}
    (hi : forall r2, 0 <= r2 -> r2 <= 100 -> chi r2 = i)
    (ho : forall x2, 0 <= x2 -> x2 <= 25 -> chi (x2 + h^2) = o)
    (h1 : FiniteTime q1) (h2 : FiniteTime q2) (h3 : FiniteTime q3) (h4 : FiniteTime q4) :
    rectangle h chi q1 q2 q3 q4 = 20 * (i - o) := by
  unfold rectangle
  rw [const_delay (c := i * 10) h1, const_delay (c := 0) h2,
      const_delay (c := o * (-10)) h3, const_delay (c := 0) h4]
  all_goals first | ring1 | skip
  all_goals intro s hs
  all_goals simp only [mul_zero]
  all_goals first
    | rw [hi _ (sq_nonneg _) (by nlinarith [hs.1, hs.2])]
    | rw [ho _ (sq_nonneg _) (by nlinarith [hs.1, hs.2])]

theorem plateaus {i o : Real}
    (hi : forall r2, 0 <= r2 -> r2 <= 100 -> chi r2 = i)
    (ho : forall r2, 400 <= r2 -> chi r2 = o)
    (h1 : FiniteTime q1) (h2 : FiniteTime q2) (h3 : FiniteTime q3) (h4 : FiniteTime q4) :
    rectangle 21 chi q1 q2 q3 q4 = 20 * (i - o) := by
  exact horizontal hi (fun _ hx _ => ho _ (by linarith)) h1 h2 h3 h4

/-- Both horizontal legs stay inside the cavity, regardless of exterior tilt. -/
theorem cavity {i : Real}
    (hi : forall r2, 0 <= r2 -> r2 <= 100 -> chi r2 = i)
    (h1 : FiniteTime q1) (h2 : FiniteTime q2) (h3 : FiniteTime q3) (h4 : FiniteTime q4) :
    rectangle 5 chi q1 q2 q3 q4 = 0 := by
  have ho : forall x2 : Real, 0 <= x2 -> x2 <= 25 -> chi (x2 + 5^2) = i :=
    fun _ hx hy => hi _ (by linarith) (by linarith)
  rw [horizontal hi ho h1 h2 h3 h4, sub_self, mul_zero]

theorem constant_tilt (h c : Real)
    (h1 : FiniteTime q1) (h2 : FiniteTime q2) (h3 : FiniteTime q3) (h4 : FiniteTime q4) :
    rectangle h (fun _ => c) q1 q2 q3 q4 = 0 := by
  rw [horizontal (h := h) (i := c) (o := c) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      h1 h2 h3 h4,
      sub_self, mul_zero]

theorem selected
    (hi : forall r2, 0 <= r2 -> r2 <= 100 -> chi r2 = 1/200)
    (ho : forall r2, 400 <= r2 -> chi r2 = 0)
    (h1 : FiniteTime q1) (h2 : FiniteTime q2) (h3 : FiniteTime q3) (h4 : FiniteTime q4) :
    rectangle 21 chi q1 q2 q3 q4 = 1/10 := by
  rw [plateaus hi ho h1 h2 h3 h4]
  norm_num

/-- Geometric time in meters. The rounded detector lapse is supplied,
not inferred here from a field equation or a numerical quadrature. -/
def ns (lapse dt : Real) := lapse * dt * 10^9 / 299792458

theorem detector {dt : Real} (h : dt = 1/10) :
    And (0.31042986 < ns 0.93064533 dt) (ns 0.93064533 dt < 0.31042987) := by
  rw [h]
  norm_num [ns]

end Warp.ClockLoop
