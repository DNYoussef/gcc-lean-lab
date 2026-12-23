import Inverse.Polygon

/-! Cauchy's perimeter formula by approximation with finite internal nets. -/
set_option autoImplicit false
noncomputable section
namespace Observer.PlanarCost
open MeasureTheory Real

/-- Distance between the two parallel supports in the given direction. -/
def compactWidth (K : Set Complex) (t : Real) : Real :=
  sSup (Set.image (fun z => coord z t) K) - sInf (Set.image (fun z => coord z t) K)

/-- Lengths of convex polygons with vertices in K. Segments count twice. -/
def inscribedLengths (K : Set Complex) : Set Real :=
  {r | exists s : Finset Complex, s.Nonempty /\ Set.Subset (s : Set Complex) K /\
    boundaryLength s = r}

variable {K : Set Complex} {s : Finset Complex}

theorem width_le_compactWidth (hk : IsCompact K) (hs : s.Nonempty)
    (sub : Set.Subset (s : Set Complex) K) (t : Real) :
    width id s hs t <= compactWidth K t := by
  let p := fun z => coord z t
  have c : Continuous p :=
    (Complex.continuous_re.mul continuous_const).add (Complex.continuous_im.mul continuous_const)
  have b := hk.image c
  apply sub_le_sub
  . exact Finset.sup'_le hs p (fun z hz =>
      le_csSup b.bddAbove (Set.mem_image_of_mem p (sub hz)))
  . exact Finset.le_inf' hs p (fun z hz =>
      csInf_le b.bddBelow (Set.mem_image_of_mem p (sub hz)))

private theorem coord_dist (z w : Complex) (t : Real) :
    |coord z t - coord w t| <= dist z w := by
  have eq : coord z t - coord w t = norm (z - w) * sin (t + (z - w).arg) := by
    rw [sin_add, mul_add, mul_left_comm, mul_left_comm (norm (z - w)) (cos t),
      Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, Complex.sub_re, Complex.sub_im]
    unfold coord
    ring
  rw [eq, abs_mul, abs_of_nonneg (norm_nonneg _), Complex.dist_eq]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)

/-- An internal net misses at most its radius at either supporting line. -/
theorem compactWidth_le_net (ne : K.Nonempty) (hs : s.Nonempty) {r : Real}
    (net : forall z, Membership.mem K z ->
      exists w, Membership.mem s w /\ dist z w < r) (t : Real) :
    compactWidth K t <= width id s hs t + 2*r := by
  let p := fun z => coord z t
  have bounds (x) (hx : Membership.mem (Set.image p K) x) :
      s.inf' hs p - r <= x /\ x <= s.sup' hs p + r := by
    apply hx.elim
    intro z hz
    rw [<- hz.2]
    apply (net z hz.1).elim
    intro w hw
    have d : |p z - p w| < r := (coord_dist z w t).trans_lt hw.2
    have h := abs_lt.mp d
    constructor
    . linarith only [h.1, Finset.inf'_le p hw.1]
    . linarith only [h.2, Finset.le_sup' p hw.1]
  have lo := le_csInf (ne.image p) (fun x hx => (bounds x hx).1)
  have hi := csSup_le (ne.image p) (fun x hx => (bounds x hx).2)
  change sSup (Set.image p K) - sInf (Set.image p K) <= s.sup' hs p - s.inf' hs p + 2*r
  linarith only [lo,hi]

theorem exists_width_approx (hk : IsCompact K) (ne : K.Nonempty) {r : Real} (hr : 0 < r) :
    exists s : Finset Complex, exists hs : s.Nonempty, Set.Subset (s : Set Complex) K /\
      forall t, compactWidth K t <= width id s hs t + 2*r := by
  apply (hk.finite_cover_balls hr).elim
  intro u hu
  let s := hu.2.1.toFinset
  have net (z) (hz : Membership.mem K z) :
      exists w, Membership.mem s w /\ dist z w < r := by
    apply (Set.mem_iUnion.mp (hu.2.2 hz)).elim
    intro w hw
    have hit := Set.mem_iUnion.mp hw
    exact Exists.intro w (And.intro (hu.2.1.mem_toFinset.mpr hit.choose) hit.choose_spec)
  have nz := net ne.choose ne.choose_spec
  have hs : s.Nonempty := Exists.intro nz.choose nz.choose_spec.1
  exact Exists.intro s (Exists.intro hs (And.intro
    (fun _ h => hu.1 (hu.2.1.mem_toFinset.mp h)) (compactWidth_le_net ne hs net)))

theorem continuous_compactWidth (hk : IsCompact K) (ne : K.Nonempty) :
    Continuous (compactWidth K) := by
  apply Metric.continuous_iff.mpr
  intro b e he
  apply (exists_width_approx hk ne (show 0 < e/4 by positivity)).elim
  intro s h
  apply h.elim
  intro hs ha
  have lo := width_le_compactWidth hk hs ha.1
  apply (Metric.continuous_iff.mp (continuous_width id s hs) b (e/2) (by positivity)).elim
  intro d hd
  refine Exists.intro d (And.intro hd.1 ?_)
  intro a hdist
  have hw := hd.2 a hdist
  rw [Real.dist_eq, abs_lt] at hw
  rw [Real.dist_eq, abs_lt]
  constructor
  . linarith only [lo a, ha.2 b, hw.1]
  . linarith only [lo b, ha.2 a, hw.2]

private theorem length_integral (hs : s.Nonempty) :
    boundaryLength s = intervalIntegral (width id s hs) 0 Real.pi volume := by
  simpa only [Finset.image_id] using polygon_cauchy id s hs

/-- Each radius gives an inscribed polygon within twice pi times that radius
of the width integral, with the same polygon for every direction. -/
theorem exists_inscribed_approx (hk : IsCompact K) (ne : K.Nonempty) {r : Real}
    (hr : 0 < r) :
    exists L, Membership.mem (inscribedLengths K) L /\
      intervalIntegral (compactWidth K) 0 Real.pi volume <= L + Real.pi * (2*r) := by
  apply (exists_width_approx hk ne hr).elim
  intro s h
  apply h.elim
  intro hs ha
  refine Exists.intro (boundaryLength s) (And.intro
    (Exists.intro s (And.intro hs (And.intro ha.1 rfl))) ?_)
  have hw : IntervalIntegrable (width id s hs) volume 0 Real.pi :=
    (continuous_width id s hs).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun _ => 2*r) volume 0 Real.pi := intervalIntegrable_const
  have bound := intervalIntegral.integral_mono_on
    (g := fun t => width id s hs t + 2*r) pi_pos.le
    ((continuous_compactWidth hk ne).intervalIntegrable _ _) (hw.add hc) (fun t _ => ha.2 t)
  rw [intervalIntegral.integral_add hw hc, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, <- length_integral hs] at bound
  exact bound

theorem compact_isLUB (hk : IsCompact K) (ne : K.Nonempty) :
    IsLUB (inscribedLengths K) (intervalIntegral (compactWidth K) 0 Real.pi volume) := by
  constructor
  . intro L hL
    apply hL.elim
    intro s hs
    rw [<- hs.2.2, length_integral hs.1]
    exact intervalIntegral.integral_mono_on pi_pos.le
      ((continuous_width id s hs.1).intervalIntegrable _ _)
      ((continuous_compactWidth hk ne).intervalIntegrable _ _)
      (fun t _ => width_le_compactWidth hk hs.1 hs.2.1 t)
  . intro B hb
    apply le_of_forall_pos_le_add
    intro e he
    let r := e / (2 * Real.pi)
    have hr : 0 < r := div_pos he (mul_pos (by norm_num) pi_pos)
    have eq : Real.pi * (2*r) = e := by
      have h : r * (2 * Real.pi) = e :=
        ((div_eq_iff (mul_pos (show (0 : Real) < 2 by norm_num) pi_pos).ne').mp
          (show e / (2 * Real.pi) = r from rfl)).symm
      linear_combination h
    apply (exists_inscribed_approx hk ne hr).elim
    intro L hL
    rw [<- eq]
    exact hL.2.trans (add_le_add_left (hb hL.1) _)

/-- Cauchy's formula for nonempty compact planar sets, hence in particular
for convex bodies. The left side uses only finite supporting side lengths. -/
theorem compact_cauchy (hk : IsCompact K) (ne : K.Nonempty) :
    sSup (inscribedLengths K) = intervalIntegral (compactWidth K) 0 Real.pi volume := by
  have h := exists_inscribed_approx hk ne zero_lt_one
  exact (compact_isLUB hk ne).csSup_eq (Exists.intro h.choose h.choose_spec.1)


end Observer.PlanarCost
