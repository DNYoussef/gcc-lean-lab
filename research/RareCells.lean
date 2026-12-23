import Warp.Explorer

/- Uniform averaging over the supplied harmonic cells at each depth.
   All loads are the artificial diagnostic of the second Warp Explorer. -/
noncomputable section
namespace Warp.Explorer
open GK.Gasket Filter
set_option autoImplicit false

def rare (c r v : Real) (n : Nat) (y : Values) : Real :=
  if c*r^n < load v n y then 1 else 0

def bulk (c r v : Real) (n : Nat) (y : Values) : Real :=
  if c*r^n < load v n y then 0 else (load v n y)^3

def excess (c r v : Real) (n : Nat) (y : Values) : Real :=
  if c*r^n < load v n y then (load v n y)^3 else 0

private theorem positive_mean (n : Nat) (f : Values -> Real)
    (hf : forall y, 0 <= f y) (x : Values) : 0 <= mean n f x := by
  have h := mean_mono n (f:=fun _ => (0:Real)*1)
    (g:=f) (fun y => by simpa using hf y) x
  rw [mean_scale n 0 (fun _ => 1), zero_mul] at h
  exact h

/-- Markov on the second moment controls the fraction. On the complement
    the cube costs at most the cutoff times the square. -/
theorem rare_bounds {c r : Real} (hc : 0 < c) (hr : 1 <= r)
    (v : Real) (n : Nat) (x : Values) :
    And (mean n (rare c r v n) x <=
      ((528/625)/r^2)^n * ((load v 0 x)^2/c^2))
        (mean n (bulk c r v n) x <=
      (r*(528/625))^n * (c*(load v 0 x)^2)) := by
  have rp : 0 < r := by linarith
  have tp : 0 < c*r^n := by positivity
  constructor
  . have pt (y : Values) : (c*r^n)^2 * rare c r v n y <= (load v n y)^2 := by
      unfold rare
      split
      next h => rw [mul_one]; exact sq_le_sq' (by linarith) h.le
      next => rw [mul_zero]; exact sq_nonneg _
    have h := mean_mono n pt x
    rw [mean_scale, <- moment, second_moment] at h
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos tp)
    refine h.trans_eq ?_
    rw [div_pow (528/625:Real), mul_pow c, <- pow_mul, mul_comm n 2, pow_mul]
    field_simp
  . have pt (y : Values) : bulk c r v n y <= c*r^n * (load v n y)^2 := by
      unfold bulk
      split
      next => positivity
      next h =>
        linarith only [mul_le_mul_of_nonneg_right (le_of_not_gt h) (sq_nonneg (load v n y))]
    have h := mean_mono n pt x
    rw [mean_scale, <- moment, second_moment] at h
    refine h.trans_eq ?_
    rw [mul_pow]
    ring

/-- For every fixed scale c and any growth factor from 1 up to (but
    excluding) 625/528, the contribution below the cutoff tends to zero,
    while a vanishing fraction above the cutoff contributes without bound. -/
theorem rare_split {c r v : Real} (hc : 0 < c) (hr : 1 <= r)
    (slow : r < 625/528) (x : Values) (hv : Not (v = 0)) (hx : 0 < energy x) :
    And (Tendsto (fun n => mean n (rare c r v n) x) atTop (nhds 0))
    (And (Tendsto (fun n => mean n (bulk c r v n) x) atTop (nhds 0))
      (Tendsto (fun n => mean n (excess c r v n) x) atTop atTop)) := by
  have rp : 0 < r := by linarith
  have a : (528/625:Real)/r^2 < 1 := by field_simp; nlinarith
  have b : r*(528/625) < 1 := by linarith
  have ha := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) a).mul_const
    ((load v 0 x)^2/c^2)
  have hb := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) b).mul_const
    (c*(load v 0 x)^2)
  rw [zero_mul] at ha hb
  have low (n : Nat) : 0 <= mean n (bulk c r v n) x := by
    apply positive_mean
    intro y
    have := load_nonneg v n y
    unfold bulk
    split <;> positivity
  have below := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    low (fun n => (rare_bounds hc hr v n x).2)
  refine And.intro ?_ (And.intro below ?_)
  . refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
      (fun n => positive_mean n _ ?_ x) (fun n => (rare_bounds hc hr v n x).1)
    intro y
    unfold rare
    split <;> norm_num
  . have full := (moment_split v x hv hx).2.2
    have h (n : Nat) : mean n (excess c r v n) x =
        moment 3 v n x - mean n (bulk c r v n) x := by
      unfold moment
      rw [<- mean_sub]
      apply congrArg (fun f => mean n f x)
      funext y
      unfold excess bulk
      split <;> ring
    simp_rw [h]
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atTop.1 full (b+1), below.eventually
      (gt_mem_nhds (by norm_num : (0:Real) < 1))] with n ha' hb'
    change mean n (bulk c r v n) x < 1 at hb'
    linarith

end Warp.Explorer
#print axioms Warp.Explorer.rare_bounds
#print axioms Warp.Explorer.rare_split
