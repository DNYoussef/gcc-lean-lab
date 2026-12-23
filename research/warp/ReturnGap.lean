import IntakeBound
import Warp.JointFlux

/- The stationary covariant shift model of Warp.Dominant.Wall.
   This argument does not apply to the squared time-tilt metric. -/
noncomputable section
namespace Warp.Cross
open Set
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {a b s H v L : Real}

/-- Active mass limits the drop at the inner face, and remaining mass
    limits it at the outer face. Eliminate the unknown enclosed mass. -/
theorem return_slope (W : Dominant.Wall a b s H)
    (hw : forall t, Membership.mem (Icc a b) t -> 0 <= W.w t)
    (hp : W.P b = 0) {r : Real} (hr : Membership.mem (Icc a b) r) :
    5*a^2*s^2*(-W.dw r) <= 12*H*W.m b := by
  have inner := (mul_le_mul_of_nonneg_left (neg_le_abs (W.dw r))
    (show 0 <= a^2*s^2 by positivity)).trans (W.slope hr)
  have outer := JointFlux.residual_mass W hw hp (show (0:Real) <= 1 by norm_num)
    (fun t ht => by rw [one_mul]; exact (neg_le_abs _).trans (W.dec t ht)) hr
  linarith only [inner, outer]

/-- Excess in a radial comparison functional. Neither the action nor
    its excess measures the gravitational mass of this curved shell. -/
theorem return_gap (W : Dominant.Wall a b s H)
    (hw : forall t, Membership.mem (Icc a b) t -> 0 <= W.w t)
    (hp : W.P b = 0) (hv : 0 < v)
    (budget : 12*H*W.m b <= 5*a^2*s^2*v*L)
    {f : Real -> Real} (hf : Wall.Valid a b f)
    (shift : forall t, Membership.mem (Icc a b) t -> W.w t = v*f t)
    {r : Real} (har : a < r) (hrb : r < b) :
    let R := Radial.res a r
    let T := Radial.res r b
    let S := Radial.res a b
    1 + (max 0 (R-S*L*(r-a)))^2 / (R*T) <= S * Wall.action a b f := by
  intro R T S
  have ha := W.ha
  have hs := W.hs
  have hR : 0 < R := Radial.res_pos ha har
  have hT : 0 < T := Radial.res_pos (ha.trans har) hrb
  have hS : 0 < S := Radial.res_pos ha (har.trans hrb)
  have sum : R+T = S := by unfold R T S Radial.res; ring_nf
  have mono : MonotoneOn (fun t => W.w t + v*L*t) (Icc a b) := by
    have hd (t : Real) (ht : Membership.mem (Icc a b) t) :=
      (W.deriv_w t ht).fun_add ((hasDerivAt_id' t).const_mul (v*L))
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    apply le_of_mul_le_mul_left _ (show 0 < 5*a^2*s^2 by positivity)
    linarith only [return_slope W hw hp (interior_subset ht), budget]
  have core := left_mem_Icc.mpr W.hab
  have wall : Membership.mem (Icc a b) r := And.intro har.le hrb.le
  have step := mono core wall har.le
  dsimp only at step
  rw [shift a core, hf.left, shift r wall] at step
  have fall : 1 - f r <= L*(r-a) := by
    apply le_of_mul_le_mul_left _ hv
    linarith only [step]
  have cmp : R-S*L*(r-a) <= R-S*(1-f r) := by
    rw [mul_assoc S L]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left fall hS.le) _
  have low : max 0 (R-S*L*(r-a)) <= abs (R-S*(1-f r)) :=
    max_le (abs_nonneg _) (cmp.trans (le_abs_self _))
  have gap := split_cost ha har hrb hf
  change (R-(R+T)*(1-f r))^2 <= R*T*((R+T)*Wall.action a b f-1) at gap
  rw [sum] at gap
  have err := (sq_le_sq.mpr
    (show abs (max 0 (R-S*L*(r-a))) <= abs (R-S*(1-f r)) by
      rw [abs_of_nonneg (le_max_left _ _)]; exact low)).trans gap
  rw [add_comm, <- le_sub_iff_add_le]
  refine le_trans (div_le_div_of_nonneg_right err (by positivity)) ?_
  apply le_of_eq
  field_simp

/-- For normalized return profiles with nonnegative shift and zero outer
    strain, a sufficiently small positive total mass ceiling gives a uniform
    gap at fixed radii, metric bounds and shift amplitude. No common radial
    mass envelope is required. -/
theorem total_mass_gap (ha : 0 < a) (hab : a < b)
    (hs : 0 < s) (hH : 0 < H) (hv : 0 < v)
    {M : Real} (hM : 0 < M)
    (small : 12*H*M*Radial.res a b < 5*s^2*v) :
    Exists fun e : Real => And (0 < e)
      (forall (W : Dominant.Wall a b s H) (f : Real -> Real),
        W.m b <= M ->
        (forall t, Membership.mem (Icc a b) t -> 0 <= W.w t) ->
        W.P b = 0 -> Wall.Valid a b f ->
        (forall t, Membership.mem (Icc a b) t -> W.w t = v*f t) ->
        1 + e <= Radial.res a b * Wall.action a b f) := by
  let S := Radial.res a b
  let B := 12*H*M
  let K := 5*a^2*s^2*v
  let L := B/K
  have hS : 0 < S := Radial.res_pos ha hab
  have hB : 0 < B := by unfold B; positivity
  have hK : 0 < K := by unfold K; positivity
  have hL : 0 < L := by unfold L; positivity
  have start : a < 1/(a*S*L) := by
    change a < 1/(a*S*(12*H*M/(5*a^2*s^2*v)))
    change 12*H*M*S < 5*s^2*v at small
    field_simp
    linarith only [small]
  let r := (a + min b (1/(a*S*L)))/2
  have har : a < r := by unfold r; linarith only [lt_min hab start]
  have endr : r < min b (1/(a*S*L)) := by
    unfold r
    linarith only [lt_min hab start]
  have hrb := endr.trans_le (min_le_left _ _)
  have lim := endr.trans_le (min_le_right _ _)
  have hr := ha.trans har
  have d := sub_pos.mpr har
  have hT := Radial.res_pos hr hrb
  have hR := Radial.res_pos ha har
  have deficit : 0 < Radial.res a r - S*L*(r-a) := by
    rw [sub_pos, Radial.res_eq ha har]
    field_simp at lim
    field_simp
    linarith only [lim]
  have pos : 0 < max 0 (Radial.res a r - S*L*(r-a)) := lt_max_of_lt_right deficit
  refine Exists.intro ((max 0 (Radial.res a r - S*L*(r-a)))^2 /
    (Radial.res a r * Radial.res r b)) (And.intro (by positivity) ?_)
  intro W f mass hw hp hf shift
  have cap : 12*H*W.m b <= K*L := by
    have eq : K*L = B := by unfold L; field_simp
    rw [eq]
    exact mul_le_mul_of_nonneg_left mass (by positivity)
  exact return_gap W hw hp hv cap hf shift har hrb

/-- A conditional numerical lower bound at the quarter-resistance radius. -/
theorem return_example (W : Dominant.Wall 1 2 s H)
    (hw : forall t, Membership.mem (Icc 1 2) t -> 0 <= W.w t)
    (hp : W.P 2 = 0) (hv : 0 < v)
    (mass : 8*H*W.m 2 <= 5*s^2*v)
    {f : Real -> Real} (hf : Wall.Valid 1 2 f)
    (shift : forall t, Membership.mem (Icc 1 2) t -> W.w t = v*f t) :
    148/147 <= Radial.res 1 2 * Wall.action 1 2 f := by
  have cap : 12*H*W.m 2 <= 5*(1:Real)^2*s^2*v*(3/2) := by linarith
  have g := return_gap W hw hp hv cap hf shift
    (r := 8/7) (by norm_num) (by norm_num)
  refine le_trans ?_ g
  norm_num [Radial.res, max_def]

end Warp.Cross
#print axioms Warp.Cross.return_slope
#print axioms Warp.Cross.return_gap
#print axioms Warp.Cross.total_mass_gap
#print axioms Warp.Cross.return_example
