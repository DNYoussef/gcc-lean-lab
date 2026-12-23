import SpatialLimits

/-! Cauchy's formula for the maximal straight sides of a finite planar hull. -/
set_option autoImplicit false
noncomputable section
namespace Observer.PlanarCost
open MeasureTheory Real Observer.CausalCost

def turn (a b p : Complex) : Real :=
  (b.re - a.re) * (p.im - a.im) - (b.im - a.im) * (p.re - a.re)

/-- With both endpoints in s, a maximal supporting side oriented with all points on the left.
Collinear input points cannot subdivide it. -/
def Side (s : Finset Complex) (a b : Complex) : Prop :=
  Not (a = b) /\ forall p, Membership.mem s p ->
    0 <= turn a b p /\ (turn a b p = 0 ->
      exists u : Real, 0 <= u /\ u <= 1 /\
        p.re - a.re = u * (b.re - a.re) /\ p.im - a.im = u * (b.im - a.im))

open scoped Classical in
def sides (s : Finset Complex) : Finset (Prod Complex Complex) :=
  (s.product s).filter fun e => Side s e.1 e.2

def boundaryLength (s : Finset Complex) : Real :=
  (sides s).sum fun e => dist e.1 e.2

private def X (t : Real) (p : Complex) := coord p t
private def Y (t : Real) (p : Complex) := p.im * sin t - p.re * cos t

private theorem rotate (t : Real) (a b p : Complex) :
    turn a b p = (X t b - X t a) * (Y t p - Y t a) -
      (Y t b - Y t a) * (X t p - X t a) := by
  unfold X Y coord
  calc
    _ = turn a b p * (sin t ^ 2 + cos t ^ 2) := by rw [sin_sq_add_cos_sq, mul_one]
    _ = _ := by unfold turn; ring

private theorem unrotate {t r i : Real} (h : r * sin t + i * cos t = 0)
    (k : i * sin t - r * cos t = 0) : r = 0 /\ i = 0 := by
  constructor
  . linear_combination sin t * h - cos t * k - r * Real.sin_sq_add_cos_sq t
  . linear_combination cos t * h + sin t * k - i * Real.sin_sq_add_cos_sq t

private theorem same {t : Real} {a b : Complex}
    (h : X t a = X t b) (k : Y t a = Y t b) : a = b := by
  unfold X coord at h
  unfold Y at k
  have hi := unrotate (t := t) (r := a.re - b.re) (i := a.im - b.im)
    (by linear_combination h) (by linear_combination k)
  exact Complex.ext (sub_eq_zero.mp hi.1) (sub_eq_zero.mp hi.2)

private theorem mem_sides {s : Finset Complex} {a b : Complex} :
    Membership.mem (sides s) (a,b) <->
      (Membership.mem s a /\ Membership.mem s b) /\ Side s a b := by
  classical
  simp only [sides, Finset.mem_filter]
  exact and_congr Finset.mem_product Iff.rfl

private theorem bracket {s : Finset Complex} {a b p : Complex} {t : Real}
    (e : Side s a b) (hp : Membership.mem s p) (h : turn a b p = 0)
    (lt : X t a < X t b) : X t a <= X t p /\ X t p <= X t b := by
  let u := ((e.2 p hp).2 h).choose
  have hu := ((e.2 p hp).2 h).choose_spec.1
  have hv := ((e.2 p hp).2 h).choose_spec.2.1
  have hr := ((e.2 p hp).2 h).choose_spec.2.2.1
  have hi := ((e.2 p hp).2 h).choose_spec.2.2.2
  have he : X t p - X t a = u * (X t b - X t a) := by
    unfold X coord
    linear_combination sin t * hr + cos t * hi
  constructor
  . apply sub_nonneg.mp
    rw [he]
    exact mul_nonneg hu (sub_nonneg.mpr lt.le)
  . have := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr lt.le)
    change u * _ <= _ at this
    linarith

/-- At a cut, maximize the least slope from a left point to the right.
This yields a supporting line touching both parts of the finite set. -/
private theorem support (s : Finset Complex) (t c : Real)
    (hl : exists a, Membership.mem s a /\ X t a < c)
    (hr : exists b, Membership.mem s b /\ c <= X t b) :
    exists k d : Real, (forall p, Membership.mem s p -> k * X t p + d <= Y t p) /\
      (exists a, Membership.mem s a /\ X t a < c /\ Y t a = k * X t a + d) /\
      (exists b, Membership.mem s b /\ c <= X t b /\ Y t b = k * X t b + d) := by
  let L := s.filter fun p => X t p < c
  let R := s.filter fun p => c <= X t p
  have l : L.Nonempty := Exists.intro hl.choose (Finset.mem_filter.mpr hl.choose_spec)
  have r : R.Nonempty := Exists.intro hr.choose (Finset.mem_filter.mpr hr.choose_spec)
  let slope a b := (Y t b - Y t a) / (X t b - X t a)
  let low a := R.inf' r (slope a)
  let a := (Finset.exists_mem_eq_sup' l low).choose
  have ha : Membership.mem L a /\ L.sup' l low = low a :=
    (Finset.exists_mem_eq_sup' l low).choose_spec
  let b := (Finset.exists_mem_eq_inf' r (slope a)).choose
  have hb : Membership.mem R b /\ low a = slope a b :=
    (Finset.exists_mem_eq_inf' r (slope a)).choose_spec
  have al := Finset.mem_filter.mp ha.1
  have br := Finset.mem_filter.mp hb.1
  let k := low a
  let d := Y t a - k * X t a
  have bound (q) (hq : Membership.mem R q) : k * X t q + d <= Y t q := by
    have pos := sub_pos.mpr (al.2.trans_le (Finset.mem_filter.mp hq).2)
    have h : k <= slope a q := Finset.inf'_le _ hq
    have w := mul_le_mul_of_nonneg_right h pos.le
    rw [show slope a q * (X t q - X t a) = Y t q - Y t a from
      ((div_eq_iff pos.ne').mp rfl).symm] at w
    unfold d
    linarith only [w]
  refine Exists.intro k (Exists.intro d (And.intro ?_ (And.intro ?_ ?_)))
  . intro p hp
    by_cases cp : c <= X t p
    . exact bound p (Finset.mem_filter.mpr (And.intro hp cp))
    have pl := lt_of_not_ge cp
    have top : low p <= k := by
      change low p <= low a
      rw [<- ha.2]
      exact Finset.le_sup' low (Finset.mem_filter.mpr (And.intro hp pl) : Membership.mem L p)
    let q := (Finset.exists_mem_eq_inf' r (slope p)).choose
    have hq : Membership.mem R q /\ low p = slope p q :=
      (Finset.exists_mem_eq_inf' r (slope p)).choose_spec
    have pos := sub_pos.mpr (pl.trans_le (Finset.mem_filter.mp hq.1).2)
    rw [hq.2] at top
    have w := mul_le_mul_of_nonneg_right top pos.le
    rw [show slope p q * (X t q - X t p) = Y t q - Y t p from
      ((div_eq_iff pos.ne').mp rfl).symm] at w
    linarith only [w, bound q hq.1]
  . exact Exists.intro a (And.intro al.1 (And.intro al.2 (by unfold d; ring)))
  . refine Exists.intro b (And.intro br.1 (And.intro br.2 ?_))
    have h : k = slope a b := hb.2
    have w := (eq_div_iff (sub_pos.mpr (al.2.trans_le br.2)).ne').mp h
    unfold d
    linarith only [w]

private theorem line_turn {t k d : Real} {a b : Complex}
    (ha : Y t a = k * X t a + d) (hb : Y t b = k * X t b + d) (p : Complex) :
    turn a b p = (X t b - X t a) * (Y t p - (k * X t p + d)) := by
  rw [rotate t, ha, hb]
  ring

private theorem from_line {s : Finset Complex} {t k d : Real} {a b : Complex}
    (ha : Y t a = k * X t a + d) (hb : Y t b = k * X t b + d)
    (lt : X t a < X t b)
    (low : forall p, Membership.mem s p -> k * X t p + d <= Y t p)
    (ends : forall p, Membership.mem s p -> Y t p = k * X t p + d ->
      X t a <= X t p /\ X t p <= X t b) : Side s a b := by
  refine And.intro (fun e => lt.ne (congrArg (X t) e)) ?_
  intro p hp
  rw [line_turn ha hb]
  have pos := sub_pos.mpr lt
  refine And.intro (mul_nonneg pos.le (sub_nonneg.mpr (low p hp))) ?_
  intro zero
  have ep := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left pos.ne')
  let u := (X t p - X t a) / (X t b - X t a)
  have hx : X t p - X t a = u * (X t b - X t a) := (div_eq_iff pos.ne').mp rfl
  have hy : Y t p - Y t a = u * (Y t b - Y t a) := by
    rw [ha,hb,ep]
    linear_combination k * hx
  have bd := ends p hp ep
  refine Exists.intro u (And.intro (div_nonneg (sub_nonneg.mpr bd.1) pos.le)
    (And.intro ((div_le_one pos).mpr (by linarith only [bd.2])) ?_))
  unfold X coord at hx
  unfold Y at hy
  apply And.intro <;> apply sub_eq_zero.mp
  all_goals
    have aux := unrotate (t := t) (r := p.re - a.re - u * (b.re - a.re))
      (i := p.im - a.im - u * (b.im - a.im)) (by linear_combination hx) (by linear_combination hy)
  . exact aux.1
  . exact aux.2

private theorem crossing {s : Finset Complex} {t c : Real}
    (hl : exists a, Membership.mem s a /\ X t a < c)
    (hr : exists b, Membership.mem s b /\ c <= X t b) :
    exists e, Membership.mem (sides s) e /\ X t e.1 < c /\ c <= X t e.2 := by
  apply (support s t c hl hr).elim
  intro k hk
  apply hk.elim
  intro d h
  let F := s.filter fun p => Y t p = k * X t p + d
  have left := h.2.1.choose_spec
  have right := h.2.2.choose_spec
  have l : Membership.mem F h.2.1.choose := Finset.mem_filter.mpr (And.intro left.1 left.2.2)
  have r : Membership.mem F h.2.2.choose := Finset.mem_filter.mpr (And.intro right.1 right.2.2)
  have ne : F.Nonempty := Exists.intro _ l
  apply (Finset.exists_min_image F (X t) ne).elim
  intro a ha
  apply (Finset.exists_max_image F (X t) ne).elim
  intro b hb
  have al := (ha.2 _ l).trans_lt left.2.1
  have br := right.2.1.trans (hb.2 _ r)
  have aa := Finset.mem_filter.mp ha.1
  have bb := Finset.mem_filter.mp hb.1
  refine Exists.intro (a,b) (And.intro (mem_sides.mpr (And.intro
    (And.intro aa.1 bb.1) ?_)) (And.intro al br))
  apply from_line aa.2 bb.2 (al.trans_le br) h.1
  intro p hp he
  have m : Membership.mem F p := Finset.mem_filter.mpr (And.intro hp he)
  exact And.intro (ha.2 p m) (hb.2 p m)

private theorem on_line {s : Finset Complex} {t : Real} {a b : Complex}
    (ab : Side s a b) (lt : X t a < X t b) :
    exists k d : Real, Y t a = k * X t a + d /\ Y t b = k * X t b + d /\
      forall p, Membership.mem s p -> k * X t p + d <= Y t p := by
  let k := (Y t b - Y t a) / (X t b - X t a)
  let d := Y t a - k * X t a
  have pos := sub_pos.mpr lt
  have ha : Y t a = k * X t a + d := by unfold d; ring
  have hb : Y t b = k * X t b + d := by
    have eq : Y t b - Y t a = k * (X t b - X t a) := (div_eq_iff pos.ne').mp rfl
    unfold d
    linarith only [eq]
  refine Exists.intro k (Exists.intro d (And.intro ha (And.intro hb ?_)))
  intro p hp
  have h := (ab.2 p hp).1
  rw [line_turn ha hb] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h pos)

private theorem slope_order {x y k d m f : Real} (lt : x < y)
    (l : k*x+d <= m*x+f) (r : m*y+f <= k*y+d) : m <= k := by
  by_contra! h
  linarith only [l,r,mul_pos (sub_pos.mpr h) (sub_pos.mpr lt)]

private theorem unique {s : Finset Complex} {t c : Real} {e f : Prod Complex Complex}
    (he : Membership.mem (sides s) e) (hf : Membership.mem (sides s) f)
    (a : X t e.1 < c) (b : c <= X t e.2)
    (u : X t f.1 < c) (v : c <= X t f.2) : e = f := by
  have E := mem_sides.mp he
  have F := mem_sides.mp hf
  have ab := a.trans_le b
  have uv := u.trans_le v
  apply (on_line E.2 ab).elim
  intro k hk
  apply hk.elim
  intro d h
  apply (on_line F.2 uv).elim
  intro m hm
  apply hm.elim
  intro g j
  have el := h.2.2 _ F.1.1
  have er := h.2.2 _ F.1.2
  have fl := j.2.2 _ E.1.1
  have fr := j.2.2 _ E.1.2
  rw [j.1] at el
  rw [j.2.1] at er
  rw [h.1] at fl
  rw [h.2.1] at fr
  have mk := le_antisymm (slope_order (u.trans_le b) el fr)
    (slope_order (a.trans_le v) fl er)
  subst m
  have gd : g = d := le_antisymm (le_of_add_le_add_left fl) (le_of_add_le_add_left el)
  subst g
  have left : X t e.1 = X t f.1 := by
    apply le_antisymm
    . exact (bracket E.2 F.1.1 (by rw [line_turn h.1 h.2.1, j.1, sub_self, mul_zero]) ab).1
    . exact (bracket F.2 E.1.1 (by rw [line_turn j.1 j.2.1, h.1, sub_self, mul_zero]) uv).1
  have right : X t e.2 = X t f.2 := by
    apply le_antisymm
    . exact (bracket F.2 E.1.2 (by rw [line_turn j.1 j.2.1, h.2.1, sub_self, mul_zero]) uv).2
    . exact (bracket E.2 F.1.2 (by rw [line_turn h.1 h.2.1, j.2.1, sub_self, mul_zero]) ab).2
  exact Prod.ext (same left (by rw [h.1, j.1, left]))
    (same right (by rw [h.2.1, j.2.1, right]))

private def strip (a b : Real) := (Set.Ioc a b).indicator (fun _ => (1 : Real))

private theorem strip_area (a b : Real) :
    integral volume (strip a b) = max (b-a) 0 := by
  unfold strip
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc,
    smul_eq_mul, mul_one]

/-- Projected forward edges partition the interval, including vertex ties. -/
private theorem forward (s : Finset Complex) (t : Real) (l r : Complex)
    (hl : Membership.mem s l) (hr : Membership.mem s r)
    (lo : forall p, Membership.mem s p -> X t l <= X t p)
    (hi : forall p, Membership.mem s p -> X t p <= X t r) :
    (sides s).sum (fun e => max (X t e.2 - X t e.1) 0) = X t r - X t l := by
  let f (e : Prod Complex Complex) := strip (X t e.1) (X t e.2)
  have eq : (fun c => (sides s).sum fun e => f e c) = strip (X t l) (X t r) := by
    funext c
    by_cases h : Membership.mem (Set.Ioc (X t l) (X t r)) c
    . have hit := crossing (s := s) (t := t) (c := c)
        (Exists.intro l (And.intro hl h.1)) (Exists.intro r (And.intro hr h.2))
      apply hit.elim
      intro e he
      rw [Finset.sum_eq_single e]
      . exact (Set.indicator_of_mem he.2 (fun _ => (1 : Real))).trans
          (Set.indicator_of_mem h (fun _ => (1 : Real))).symm
      . intro g hg ne
        apply Set.indicator_of_notMem
        intro hg'
        exact ne (unique hg he.1 hg'.1 hg'.2 he.2.1 he.2.2)
      . exact fun n => (n he.1).elim
    . rw [strip, Set.indicator_of_notMem h]
      apply Finset.sum_eq_zero
      intro e he
      apply Set.indicator_of_notMem
      intro he'
      have m := (mem_sides.mp he).1
      exact h (And.intro ((lo _ m.1).trans_lt he'.1) (he'.2.trans (hi _ m.2)))
  have hf : forall e, Membership.mem (sides s) e -> Integrable (f e) volume :=
    fun _ _ => (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const measure_Ioc_lt_top.ne)
  have area := congrArg (integral volume) eq
  rw [integral_finset_sum _ hf, strip_area, max_eq_left (sub_nonneg.mpr (lo _ hr))] at area
  unfold f at area
  simp_rw [strip_area] at area
  exact area

private theorem backwards (t : Real) (p : Complex) : X (t + Real.pi) p = -X t p := by
  unfold X coord
  rw [sin_add_pi, cos_add_pi]
  ring

theorem side_projection (s : Finset Complex) (hs : s.Nonempty) (t : Real) :
    (sides s).sum (fun e => |coord e.1 t - coord e.2 t|) = 2 * width id s hs t := by
  apply (Finset.exists_mem_eq_inf' hs (X t)).elim
  intro l hl
  apply (Finset.exists_mem_eq_sup' hs (X t)).elim
  intro r hr
  have lo (p) (hp : Membership.mem s p) : X t l <= X t p := by
    rw [<- hl.2]
    exact Finset.inf'_le _ hp
  have hi (p) (hp : Membership.mem s p) : X t p <= X t r := by
    rw [<- hr.2]
    exact Finset.le_sup' _ hp
  have up := forward s t l r hl.1 hr.1 lo hi
  have down := forward s (t + Real.pi) r l hr.1 hl.1
    (fun p hp => by rw [backwards,backwards]; exact neg_le_neg (hi p hp))
    (fun p hp => by rw [backwards,backwards]; exact neg_le_neg (lo p hp))
  simp_rw [backwards, neg_sub_neg] at down
  change (sides s).sum (fun e => |X t e.1 - X t e.2|) =
    2 * (s.sup' hs (X t) - s.inf' hs (X t))
  rw [hr.2, hl.2, two_mul, <- up]
  conv_rhs => rhs; rw [up, <- down]
  rw [<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  dsimp only
  rcases le_total (X t e.1) (X t e.2) with h|h
  . rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      max_eq_right (sub_nonpos.mpr h)]
    ring
  . rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      max_eq_left (sub_nonneg.mpr h), zero_add]

/-- Every counted segment is the entire contact set of its supporting
line with the real convex hull, not just with the supplied points. -/
theorem supporting_face {s : Finset Complex} {a b : Complex}
    (e : Membership.mem (sides s) (a,b)) :
    (forall p, Membership.mem (convexHull Real (s : Set Complex)) p -> 0 <= turn a b p) /\
    (forall p, Membership.mem (convexHull Real (s : Set Complex)) p ->
      (turn a b p = 0 <-> Membership.mem (segment Real a b) p)) := by
  have h := mem_sides.mp e
  let H := {p : Complex | 0 <= turn a b p /\
    (turn a b p = 0 -> Membership.mem (segment Real a b) p)}
  have sub : Set.Subset (s : Set Complex) H := by
    intro p hp
    have hp' := h.2.2 p hp
    refine And.intro hp'.1 ?_
    intro zero
    apply (hp'.2 zero).elim
    intro u hu
    rw [segment_eq_image]
    refine Exists.intro u (And.intro (And.intro hu.1 hu.2.1) ?_)
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    . linarith only [hu.2.2.1]
    . linarith only [hu.2.2.2]
  have cv : Convex Real H := by
    intro p hp q hq u v hu hv eq
    by_cases uz : u = 0
    . have vz : v = 1 := by linarith
      simpa only [uz,vz,zero_smul,one_smul,zero_add] using hq
    by_cases vz : v = 0
    . have uo : u = 1 := by linarith
      simpa only [uo,vz,zero_smul,one_smul,add_zero] using hp
    have lin : turn a b (HSMul.hSMul u p + HSMul.hSMul v q) =
        u * turn a b p + v * turn a b q := by
      simp only [turn, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul]
      linear_combination ((b.re - a.re) * a.im - (b.im - a.im) * a.re) * eq
    have pos := mul_nonneg hu hp.1
    have pos' := mul_nonneg hv hq.1
    refine And.intro ((add_nonneg pos pos').trans lin.ge) ?_
    intro z
    rw [lin] at z
    have h1 : u * turn a b p = 0 := by linarith only [z,pos,pos']
    have h2 : v * turn a b q = 0 := by linarith only [z,pos,pos']
    exact convex_segment a b (hp.2 ((mul_eq_zero.mp h1).resolve_left uz))
      (hq.2 ((mul_eq_zero.mp h2).resolve_left vz)) hu hv eq
  have all := convexHull_min sub cv
  refine And.intro (fun _ hp => (all hp).1) ?_
  intro p hp
  refine Iff.intro (all hp).2 ?_
  rw [segment_eq_image]
  intro mem
  apply mem.elim
  intro u hu
  rw [<- hu.2]
  simp only [turn, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring


/-- Exactly the nontrivial maximal directed supporting segments with
endpoints in the configuration are counted. -/
theorem side_iff_face {s : Finset Complex} {a b : Complex} :
    Membership.mem (sides s) (a,b) <->
    (Membership.mem s a /\ Membership.mem s b) /\ Not (a = b) /\
    (forall p, Membership.mem (convexHull Real (s : Set Complex)) p -> 0 <= turn a b p) /\
    (forall p, Membership.mem (convexHull Real (s : Set Complex)) p ->
      (turn a b p = 0 <-> Membership.mem (segment Real a b) p)) := by
  constructor
  . intro h
    exact And.intro (mem_sides.mp h).1 (And.intro (mem_sides.mp h).2.1 (supporting_face h))
  intro h
  apply mem_sides.mpr
  refine And.intro h.1 (And.intro h.2.1 ?_)
  intro p hp
  have m : Membership.mem (convexHull Real (s : Set Complex)) p := subset_convexHull Real _ hp
  refine And.intro (h.2.2.1 p m) ?_
  intro z
  have mem := (h.2.2.2 p m).mp z
  rw [segment_eq_image] at mem
  apply mem.elim
  intro u hu
  refine Exists.intro u (And.intro hu.1.1 (And.intro hu.1.2 ?_))
  rw [<- hu.2]
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  constructor <;> ring


variable {V : Type} {n m : Nat}

/-- Polygonal Cauchy formula. Use the set of positions, so distinct
readers at a single site never multiply its contribution. -/
theorem polygon_cauchy (z : V -> Complex) (s : Finset V) (hs : s.Nonempty) :
    boundaryLength (s.image z) = perimeter z s hs := by
  let E := sides (s.image z)
  let f (e : Prod Complex Complex) (t : Real) := |coord e.1 t - coord e.2 t|
  have hf : forall e, Membership.mem E e -> IntervalIntegrable (f e) volume 0 Real.pi :=
    fun e _ => ((continuous_coord e.1).sub (continuous_coord e.2)).abs.intervalIntegrable _ _
  have eq : (fun t => E.sum fun e => f e t) = fun t => 2 * width z s hs t := by
    funext t
    have h := side_projection (s.image z) (hs.image z) t
    unfold width at h
    rw [Finset.sup'_image, Finset.inf'_image] at h
    exact h
  have area := congrArg (fun g => intervalIntegral g 0 Real.pi volume) eq
  dsimp only at area
  rw [intervalIntegral.integral_finset_sum hf, intervalIntegral.integral_const_mul] at area
  unfold f at area
  simp_rw [edge_integral] at area
  rw [<- Finset.mul_sum] at area
  change 2 * boundaryLength (s.image z) = 2 * perimeter z s hs at area
  linarith only [area]

theorem polygon_cost (P : Plan V n m) (z : V -> Complex)
    (s : Finset V) (hs : s.Nonempty) (h : Local P)
    (read : forall v, Membership.mem s v -> Reads P v) :
    boundaryLength (s.image z) / 2 * n <= cost P (fun a b => dist (z a) (z b)) := by
  rw [polygon_cauchy z s hs]
  exact perimeter_bound P z s hs h read

open Observer.SpatialLimits in
theorem assisted_polygon_cost (P : Plan V n m) (z : V -> Complex)
    (s : Finset V) (hs : s.Nonempty)
    (ok : forall (S : V -> Prop) [DecidablePred S], Not (S P.src) ->
      forall v, Membership.mem s v -> S v -> Assisted P S) :
    boundaryLength (s.image z) / 2 * n <= cost P (fun a b => dist (z a) (z b)) := by
  rw [polygon_cauchy z s hs]
  exact assisted_perimeter P z s hs ok


end Observer.PlanarCost
