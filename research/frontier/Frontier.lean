import Warp.Robust

/- The thin surface model only. Hold exterior mass fixed. At each
   equilibrium retain its pressure and allow local slopes in [lo,1].
   A different equilibrium may use a different material law. -/
namespace Warp.Frontier
open Set ThinShell JointStability
set_option autoImplicit false

variable {lo hi x y floor : Real}

/-- Only the guaranteed lower slope affects robust feasibility.
    This also works if the upper endpoint is below one. -/
theorem interval_iff (hx : 0 < x) (hx1 : x < 1) (hle : lo <= hi) :
    Iff (forall e, Membership.mem (Icc lo hi) e -> floor <= response x e)
        (floor <= response x lo) := by
  constructor
  . exact fun h => h lo (left_mem_Icc.mpr hle)
  . intro h e he
    rcases he.1.eq_or_lt with eq|lt
    . rwa [<- eq]
    . exact h.trans (response_strict hx hx1 lt).le

def feasible (lo floor : Real) : Set Real :=
  {t | And (0 < t) (And (t < 1) (floor <= response t lo))}

/-- Start with any feasible witness, avoiding the singular endpoint at
    zero. No unimodality assumption or turning point calculation. -/
theorem frontier (hp : 0 < floor) (hx : Membership.mem (feasible lo floor) x) :
    Exists fun y => And (IsGreatest (feasible lo floor) y)
      (response y lo = floor) := by
  let f := fun t => response t lo
  have hc : ContinuousOn f (Icc x 1) := by
    intro t ht
    have ht0 : 0 < t := hx.1.trans_le ht.1
    apply ContinuousAt.continuousWithinAt
    unfold f response compact curvature
    fun_prop (disch := positivity)
  have hzero : f 1 = 0 := by norm_num [f, response, compact]
  let s := {t | And (Membership.mem (Icc x 1) t) (floor <= f t)}
  have closed : IsClosed s :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := floor))
  have hs : IsCompact s := isCompact_Icc.of_isClosed_subset closed (fun _ h => h.1)
  have hmem : Membership.mem s x := And.intro (left_mem_Icc.mpr hx.2.1.le) hx.2.2
  have yx := hs.exists_isGreatest (Set.nonempty_of_mem hmem)
  let y := yx.choose
  have hy : Membership.mem s y := yx.choose_spec.1
  have top : forall t, Membership.mem s t -> t <= y := fun _ ht => yx.choose_spec.2 ht
  have hy1 : y < 1 := lt_of_le_of_ne hy.1.2 (by
    intro eq
    have h := hy.2
    rw [eq, hzero] at h
    exact hp.not_ge h)
  refine Exists.intro y (And.intro ?_ ?_)
  . refine And.intro (And.intro (hx.1.trans_le hy.1.1) (And.intro hy1 hy.2)) ?_
    intro z hz
    rcases le_total z x with le|le
    . exact le.trans hy.1.1
    . exact top z (And.intro (And.intro le hz.2.1.le) hz.2.2)
  . have zx := intermediate_value_Icc' hy1.le
      (hc.mono (Icc_subset_Icc_left hy.1.1))
      (show Membership.mem (Icc (f 1) (f y)) floor from
        And.intro (hzero.le.trans hp.le) hy.2)
    let z := zx.choose
    have hz : Membership.mem (Icc y 1) z := zx.choose_spec.1
    have he : f z = floor := zx.choose_spec.2
    have hzy : z <= y :=
      top z (And.intro (And.intro (hy.1.1.trans hz.1) hz.2) he.ge)
    exact (congrArg f (hz.1.antisymm hzy)).trans he

/-- Raising the guaranteed slope strictly improves all four costs at
    the SAME positive floor, for any fixed positive subluminal speed cap. -/
theorem improvement (hp : 0 < floor) (h : lo < hi)
    (hx : IsGreatest (feasible lo floor) x) {u : Real} (hu : 0 < u) (hu1 : u < 1) :
    Exists fun y => And (IsGreatest (feasible hi floor) y)
      (And (radius x < radius y)
        (And (energy y < energy x) (And (flux y u < flux x u)
          (And (pressure y < pressure x) (exterior y < exterior x))))) := by
  have h0 := hx.1.1
  have h1 := hx.1.2.1
  have strict := hx.1.2.2.trans_lt (response_strict h0 h1 h)
  have yx := frontier hp
    (show Membership.mem (feasible hi floor) x from And.intro h0 (And.intro h1 strict.le))
  let y := yx.choose
  have hy : IsGreatest (feasible hi floor) y := yx.choose_spec.1
  have eq : response y hi = floor := yx.choose_spec.2
  have lt : x < y := lt_of_le_of_ne (hy.2 (And.intro h0 (And.intro h1 strict.le)))
    (by intro e; rw [e, eq] at strict; exact lt_irrefl _ strict)
  exact Exists.intro y (And.intro hy (And.intro
    ((radius_strict h0 h1 hy.1.1 hy.1.2.1).mpr lt)
    (costs_decrease h0 lt hy.1.2.1 hu hu1)))

/-- At the illustrative robust floor, fixing the slope to one allows
    a larger radius in units of gravitational mass. -/
theorem same_floor :
    Exists fun y => And (IsGreatest (feasible 1 (8183/147456)) y)
      (And (777572/100000 < radius y) (radius y < 777573/100000)) := by
  let l : Real := 86185221/100000000
  let r : Real := 86185222/100000000
  have hl : 0 < l := by norm_num [l]
  have hr : 0 < r := by norm_num [r]
  have hl1 : l < 1 := by norm_num [l]
  have hr1 : r < 1 := by norm_num [r]
  have low : 8183/147456 < response l 1 := by
    rw [slope_one_attains hl]
    norm_num [l, envelope, cubic]
  have high : envelope r < 8183/147456 := by norm_num [r, envelope, cubic]
  have mem : Membership.mem (feasible 1 (8183/147456)) l :=
    And.intro hl (And.intro hl1 low.le)
  have best := frontier (by norm_num) mem
  let y := best.choose
  have hy : IsGreatest (feasible 1 (8183/147456)) y := best.choose_spec.1
  have eq : response y 1 = 8183/147456 := best.choose_spec.2
  have hly : l < y := lt_of_le_of_ne (hy.2 mem)
    (by intro e; rw [e, eq] at low; exact lt_irrefl _ low)
  have hyr : y < r := by
    rw [slope_one_attains hy.1.1] at eq
    have peak := peak_exists
    let t := peak.choose
    have ht : 0 < t := lt_of_lt_of_le (by norm_num) peak.choose_spec.1
    have htr : t <= r := peak.choose_spec.2.1.trans (by norm_num [r])
    rcases lt_trichotomy y r with e|e|e
    . exact e
    . rw [e] at eq
      exact False.elim (high.ne eq)
    . have h := falling ht htr e hy.1.2.1.le peak.choose_spec.2.2
      exact False.elim ((h.trans high).ne eq)
  refine Exists.intro y (And.intro hy (And.intro ?_ ?_))
  . exact lt_trans (by norm_num [radius, l]) ((radius_strict hl hl1 hy.1.1 hy.1.2.1).mpr hly)
  . exact lt_trans ((radius_strict hy.1.1 hy.1.2.1 hr hr1).mpr hyr) (by norm_num [radius, r])

end Warp.Frontier

#print axioms Warp.Frontier.interval_iff
#print axioms Warp.Frontier.frontier
#print axioms Warp.Frontier.improvement
#print axioms Warp.Frontier.same_floor
