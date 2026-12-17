import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Time measured along a solution

Multiply the velocity by the clock rate and evolve the old time alongside
the state. Positive speed on an open interval gives an inverse clock by
the intermediate value theorem. On a closed bounded interval a continuous
positive rate along the path gives finite coverage: integrate its reciprocal
and invert. For rate (1 - t)^2 the integral diverges at one. Uniqueness
on bounded ranges forces every clock starting at zero to stay below one.
All derivatives are two-sided, including at endpoints. Applying clock_forward
there needs a solution differentiable from both sides. We do not combine
coverage and transport here. For time-only rates compare GK.Weighted.hasD_iff_reparam.
This textbook time rescaling (standard; no source cited here) assumes a
solution and proves neither existence nor uniqueness for the original ODE.
-/

noncomputable section
namespace Connections.Knobs
open Set Filter Function MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {f : Real -> E -> E} {g : Real -> E -> Real} {y u : Real -> E}
  {T : Real -> Real} {s : Real}

/-- The state and old time satisfy the two rescaled equations by the chain rule. -/
theorem clock_forward (hy : HasDerivAt y (f (T s) (y (T s))) (T s))
    (ht : HasDerivAt T (g (T s) (y (T s))) s) :
    HasDerivAt (fun r => (y (T r), T r))
      (HSMul.hSMul (g (T s) (y (T s))) (f (T s) (y (T s))), g (T s) (y (T s))) s :=
  (hy.scomp s ht).prodMk ht

/-- A positive clock derivative on an open interval gives an inverse with reciprocal slope. -/
theorem clock_inverse {D : Set Real} (ho : IsOpen D) (hc : Convex Real D)
    {v : Real -> Real} (ht : forall r, Membership.mem D r -> HasDerivAt T (v r) r)
    (hp : forall r, Membership.mem D r -> 0 < v r) (hs : Membership.mem D s) :
    invFunOn T D (T s) = s /\ HasDerivAt (invFunOn T D) (1 / v s) (T s) := by
  have ct : ContinuousOn T D := fun r hr => (ht r hr).continuousAt.continuousWithinAt
  have hm : StrictMonoOn T D := strictMonoOn_of_deriv_pos hc ct (by
    intro r hr
    rw [(ht r (interior_subset hr)).deriv]
    exact hp r (interior_subset hr))
  have hl := hm.injOn.leftInvOn_invFunOn
  -- Each sufficiently small closed interval maps over a neighborhood.
  have cover (U : Set Real) (hu : Membership.mem (nhds s) U) :
      Membership.mem (nhds (T s)) (T '' (Set.inter U D)) := by
    apply (exists_Icc_mem_subset_of_mem_nhds (inter_mem hu (ho.mem_nhds hs))).elim
    intro a ha
    apply ha.elim
    intro b hb
    have h := Icc_mem_nhds_iff.mp hb.2.1
    have sub := hb.2.2
    have hab := h.1.trans h.2
    have hd : Set.Subset (Icc a b) D := fun _ hx => (sub hx).2
    exact mem_of_superset (Icc_mem_nhds (hm (hd (left_mem_Icc.mpr hab.le)) hs h.1)
      (hm hs (hd (right_mem_Icc.mpr hab.le)) h.2))
      ((intermediate_value_Icc hab.le (ct.mono hd)).trans (image_mono sub))
  -- Inverse images of nearby times stay in any prescribed neighborhood.
  have ci : ContinuousAt (invFunOn T D) (T s) := by
    rw [ContinuousAt, hl hs]
    intro U hu
    apply mem_of_superset (cover U hu)
    rintro _ hx
    apply hx.elim
    rintro r hr
    rw [mem_preimage, <- hr.2, hl hr.1.2]
    exact hr.1.1
  refine And.intro (hl hs) ?_
  rw [one_div]
  apply HasDerivAt.of_local_left_inverse ci (by rw [hl hs]; exact ht s hs) (hp s hs).ne'
  filter_upwards [cover univ univ_mem] with t h
  exact invFunOn_eq (image_mono inter_subset_right h)

/-- A solution of the two equations on an open interval decodes to a solution
at every attained time, and the decoded value is the original state there. -/
theorem clock_recover {D : Set Real} (ho : IsOpen D) (hc : Convex Real D)
    (ht : forall r, Membership.mem D r -> HasDerivAt T (g (T r) (u r)) r)
    (hp : forall r, Membership.mem D r -> 0 < g (T r) (u r)) (hs : Membership.mem D s)
    (hu : HasDerivAt u (HSMul.hSMul (g (T s) (u s)) (f (T s) (u s))) s) :
    u (invFunOn T D (T s)) = u s /\
    HasDerivAt (fun t => u (invFunOn T D t)) (f (T s) (u s)) (T s) := by
  have hi := clock_inverse ho hc (v := fun r => g (T r) (u r)) ht hp hs
  have h := hu.scomp_of_eq (T s) hi.2 hi.1.symm
  -- The inverse rate cancels the factor in the state equation.
  rw [smul_smul, one_div_mul_cancel (hp s hs).ne', one_smul] at h
  exact And.intro (congrArg u hi.1) h

omit [NormedAddCommGroup E] [NormedSpace Real E] in
/-- For a continuous positive rate along the path on [a,b], some finite
clock interval starting at zero maps onto [a,b] with the prescribed speed. -/
theorem clock_coverage {a b : Real} (hab : a <= b)
    (hg : ContinuousOn (fun t => g t (y t)) (Icc a b))
    (hp : forall t, Membership.mem (Icc a b) t -> 0 < g t (y t)) :
    exists L : Real, 0 <= L /\ exists T : Real -> Real,
      T 0 = a /\ T L = b /\ T '' (Icc 0 L) = Icc a b /\
      forall s, Membership.mem (Icc 0 L) s -> HasDerivAt T (g (T s) (y (T s))) s := by
  -- Clamp outside the interval so the endpoint derivatives are two-sided.
  let c := fun t => max a (min b t)
  have cm : forall t, Membership.mem (Icc a b) (c t) :=
    fun t => And.intro (le_max_left _ _) (max_le hab (min_le_left _ _))
  let v := fun t => 1 / g (c t) (y (c t))
  have cv : Continuous v := continuous_const.div
    (hg.comp_continuous (show Continuous c by unfold c; fun_prop) cm)
    (fun t => (hp _ (cm t)).ne')
  have pv : forall t, 0 < v t := fun t => one_div_pos.mpr (hp _ (cm t))
  let S := fun t => intervalIntegral v a t volume
  have ds (t : Real) : HasDerivAt S (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable _ _)
      cv.aestronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt
  have cs : Continuous S := continuous_iff_continuousAt.mpr fun t => (ds t).continuousAt
  have ms : StrictMono S := strictMono_of_deriv_pos (by
    intro t
    rw [(ds t).deriv]
    exact pv t)
  have sa : S a = 0 := intervalIntegral.integral_same
  have im := ContinuousOn.image_Icc_of_monotoneOn hab (cs.continuousOn) (ms.monotone.monotoneOn _)
  rw [sa] at im
  let T := invFunOn S univ
  have hi (t : Real) := clock_inverse isOpen_univ convex_univ (T := S) (v := v)
    (fun r _ => ds r) (fun r _ => pv r) (mem_univ t)
  have li : LeftInverse T S := fun t => (hi t).1
  refine Exists.intro (S b) (And.intro (by rw [<- sa]; exact ms.monotone hab) (Exists.intro T ?_))
  refine And.intro (by rw [<- sa]; exact li a) (And.intro (li b) (And.intro ?_ ?_))
  . rw [<- im, li.image_image]
  . intro r hr
    rw [<- im] at hr
    apply hr.elim
    intro t ht
    rw [<- ht.2, li t]
    have ce : c t = t := by unfold c; rw [min_eq_right ht.1.2, max_eq_right ht.1.1]
    simpa [v, ce, T] using (hi t).2

/-- Starting at zero, this clock has the prescribed speed and stays below
one at every finite nonnegative clock time. -/
theorem clock_below_one (s : Real) (hs : 0 <= s) :
    1 - 1 / (1 + s) < 1 /\
    HasDerivAt (fun r => 1 - 1 / (1 + r)) ((1 - (1 - 1 / (1 + s))) ^ 2) s := by
  have h : 0 < 1 + s := by positivity
  refine And.intro (sub_lt_self _ (one_div_pos.mpr h)) ?_
  -- Differentiating the reciprocal gives the square of the remaining distance.
  simpa [div_eq_mul_inv, inv_pow] using
    (((hasDerivAt_id' s).const_add 1).inv h.ne').const_sub 1

/-- For g(t) = (1 - t)^2 the elapsed time S(t) = 1/(1 - t) - 1 from zero
has derivative 1/g(t) and tends to infinity as t increases to one. -/
theorem clock_open_end :
    (forall t : Real, t < 1 -> HasDerivAt (fun x => 1 / (1 - x) - 1)
      (1 / (1 - t) ^ 2) t) /\
    Tendsto (fun t : Real => 1 / (1 - t) - 1) (nhdsWithin 1 (Iio 1)) atTop := by
  constructor
  . intro t ht
    simpa [one_div] using (((hasDerivAt_id' t).const_sub 1).inv (sub_pos.mpr ht).ne').sub_const 1
  . -- The remaining distance tends to zero through positive values.
    have h : Tendsto (fun t : Real => 1 - t) (nhdsWithin 1 (Iio 1))
        (nhdsWithin 0 (Ioi 0)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      . simpa using (continuousAt_const.sub continuousAt_id :
          ContinuousAt (fun t : Real => 1 - t) 1).continuousWithinAt (s := Iio 1) |>.tendsto
      . filter_upwards [self_mem_nhdsWithin] with t ht using (show 0 < 1 - t from sub_pos.mpr ht)
    simpa [one_div, sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1) h.inv_tendsto_nhdsGT_zero

/-- Every clock starting at zero with rate (1 - t)^2 agrees with the
explicit clock and stays below one at every finite nonnegative time in its interval. -/
theorem clock_never_reaches_one {T : Real -> Real} {s1 : Real} (h0 : T 0 = 0)
    (hT : forall s, Membership.mem (Icc 0 s1) s -> HasDerivAt T ((1 - T s) ^ 2) s) :
    forall s, Membership.mem (Icc 0 s1) s -> T s = 1 - 1 / (1 + s) /\ T s < 1 := by
  have cT : ContinuousOn T (Icc 0 s1) := fun s hs => (hT s hs).continuousAt.continuousWithinAt
  apply (isCompact_Icc.exists_bound_of_continuousOn cT).elim
  intro C hC
  set M := max C 1 with hM
  -- The explicit clock and its derivative.
  let phi : Real -> Real := fun s => 1 - 1 / (1 + s)
  have dphi : forall s, 0 <= s -> HasDerivAt phi ((1 - phi s) ^ 2) s := by
    exact fun s hs => (clock_below_one s hs).2
  -- The field is Lipschitz on [-M, M].
  have lip : LipschitzOnWith (Real.toNNReal (2 * M + 2)) (fun x : Real => (1 - x) ^ 2)
      (Icc (-M) M) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by
      have : (1 : Real) <= M := le_max_right _ _
      linarith)]
    have e : (1 - x) ^ 2 - (1 - y) ^ 2 = (x - y) * (x + y - 2) := by ring
    rw [e, abs_mul, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hm1 : (1 : Real) <= M := le_max_right _ _
  have hcm : C <= M := le_max_left _ _
  have eq := ODE_solution_unique_of_mem_Icc_right (v := fun _ x => (1 - x) ^ 2)
    (s := fun _ => Icc (-M) M) (f := T) (g := phi) (a := 0) (b := s1)
    (fun _ _ => lip) cT
    (fun s hs => (hT s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => by
      have := hC s (Ico_subset_Icc_self hs)
      rw [Real.norm_eq_abs] at this
      constructor <;> linarith [abs_le.mp this])
    (fun s hs => (dphi s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (dphi s hs.1).hasDerivWithinAt)
    (fun s hs => by
      have h : 0 < 1 + s := by linarith [hs.1]
      have h1 : 0 < 1 / (1 + s) := by positivity
      have h2 : 1 / (1 + s) <= 1 := by rw [div_le_one h]; linarith [hs.1]
      simp only [phi]
      constructor <;> linarith)
    (by simp [phi, h0])
  intro s hs
  have e := eq hs
  exact And.intro e (e.trans_lt (clock_below_one s hs.1).1)

/-- No finite interval reaches one from zero at rate (1 - t)^2. -/
theorem clock_open_end_no_cover :
    Not (exists L : Real, exists T : Real -> Real, T 0 = 0 /\ T L = 1 /\ 0 <= L /\
      forall s, Membership.mem (Icc 0 L) s -> HasDerivAt T ((1 - T s) ^ 2) s) := by
  intro h
  apply h.elim
  intro L hL'
  apply hL'.elim
  intro T ht
  have h0 := ht.1
  have hL := ht.2.1
  have hpos := ht.2.2.1
  have hT := ht.2.2.2
  exact (clock_never_reaches_one h0 hT L (right_mem_Icc.mpr hpos)).2.ne hL

end Connections.Knobs
