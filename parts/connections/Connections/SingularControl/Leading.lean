import Connections.SingularControl.Frame
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean leading law

`leadingLaw_euclidean`: for every `k >= 1` and every command `x`, `d^(k+2)`
times the infimum of the Euclidean speeds that realize `x` tends to
`sqrt 3888 * |stress x|` as `d -> 0+`. This is the hypothesis `LeadingLaw` of
`Connections.SingularControl.Frame`; the three scaled limits follow without it.

Upper bound: an explicit velocity that repairs only the five rows incident to
joint 0; multiplying by the contact cubic clears its determinant. Lower bound:
a moving vector perpendicular to all rigid motions. The project's private notes
(not published) state the matrix limit of `(R R^T)^-1`; that stronger form is
not proved here, only the limit of that infimum; that it is attained is not used.

`k = 0` is left out because the proof takes continuity of the offset from a lemma
stated for `k >= 1`; the law is neither claimed nor refuted there.
-/

noncomputable section
namespace Connections.SingularControl.Frame

open Filter Topology CrossMath CrossMath.Rigidity CrossMath.Struts Observations.Joint

abbrev Velocity := EuclideanSpace Real (Prod (Fin 12) (Fin 3))

/-- The coordinate identification, so the norm on `Velocity` is the Euclidean one. -/
def euclideanEquiv : LinearEquiv (RingHom.id Real) Velocity (Sites 12 3) where
  toFun v i j := v (i,j)
  invFun z := WithLp.toLp 2 (fun ij => z ij.1 ij.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Euclidean

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

private def A (u d : Real) := u - 9*d/2 - 9
private def B (u : Real) := 2*u
private def C (u d : Real) := 11*d^2/4 - 11*d*u/4 + 63*d/10 - 21*u/10 + 18/5
private def D (u d : Real) := d^2 - d*u - 4*u/5

/-- Five free parameters after the fixed rows, translated to center the limit. -/
private def mode (u d p q s r t : Real) : Sites 12 3 :=
  ![![p - (3*d+2)*r/4, q - (8*u-9*d-18)*r/20 - u*t/5,
      s - (24*u-37*d-74)*r/20 - (3*u-5*d-5)*t/5],
    ![0,0,-t], ![0,0,r+t], ![0,0,-t], ![0,r+t,r],
    ![r/2,-3*r/2-t,r/2], ![0,t,0], ![r/2,r/2-t,r/2],
    ![2*r+t,-r,r], ![r+t,0,r], ![r-t,r,0], ![-t,0,0]]

private def rows (p q s j l : Real) : Fin 30 -> Real :=
  ![-2*p+q+s+l,0,0,0,2*p+q+s+l,0,0,0,0,0,0,0,0,0,0,0,
    -p+2*q-s+l,0,0,0,p+2*q-s+l+j,0,0,0,4*q+l,0,0,0,0,0]

private theorem mode_spec (u d p q s r t : Real) :
    rigidity (shift u (2*d) d) bars (mode u d p q s r t) =
      rows p q s (A u d*r + B u*t) (u*p + 2*d*q + d*s + C u d*r + D u d*t) := by
  funext i
  simp only [rig_apply]
  fin_cases i <;> simp [rate, Fin.sum_univ_three, shift, bars, mode, rows, A, B, C, D] <;> ring

private def dual (u d : Real) : Velocity :=
  euclideanEquiv.symm ![![0,0,-18], ![0,0,18], ![-9*u,-18*d,-18], ![9*u,18*d,18],
    ![0,-18,0], ![0,18,0], ![0,-18,0], ![0,18,0],
    ![-18,0,0], ![-18,0,0], ![18,0,0], ![18,0,0]]

private theorem orthogonal (u d : Real) (q : Fin 6 -> Real) :
    inner Real (dual u d) (euclideanEquiv.symm (spaceMotion (shift u (2*d) d) q)) = 0 := by
  simp [dual, euclideanEquiv, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
    spaceMotion, shift, RCLike.inner_apply]
  ring

private theorem dual_sq : norm (dual 0 0) ^ 2 = 3888 := by
  norm_num [dual, euclideanEquiv, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_succ]

private def P (x : Fin 30 -> Real) := (x 4 - x 0)/4
private def Q (x : Fin 30 -> Real) := (-x 0 - 3*x 4 - 4*x 16 + 8*x 24)/20
private def S (x : Fin 30 -> Real) := (7*x 0 + x 4 - 12*x 16 + 4*x 24)/20
private def J (x : Fin 30 -> Real) := x 20 - x 16 - 2*P x
private def L (x : Fin 30 -> Real) := x 24 - 4*Q x

private def residual (z : Sites 12 3) (u d : Real) :=
  rigidity (placement 1 1 1) bars z - rigidity (shift u (2*d) d) bars z

private theorem recover (z : Sites 12 3) (u d : Real) :
    let x := residual z u d
    rows (P x) (Q x) (S x) (J x) (L x) = x := by
  intro x
  funext i
  fin_cases i <;> simp [rows, P, Q, S, J, L] <;>
    first | ring1 | (simp only [x, residual, Pi.sub_apply]; exact (sub_self _).symm)

private theorem pairing (x : Fin 30 -> Real) (h : rows (P x) (Q x) (S x) (J x) (L x) = x) :
    stress x = 2*J x + 5*L x := by
  conv => lhs; rw [<- h]
  simp [stress, rows]
  ring

-- Cramer's rule on the last two parameters. The determinant is cubic / 10.
private def correction (u d p q s j l : Real) :=
  let h := l - u*p - 2*d*q - d*s
  let m := cubic u (2*d) d
  mode u d (m*p) (m*q) (m*s) (10*(D u d*j - B u*h)) (10*(A u d*h - C u d*j))

private theorem correction_spec (u d p q s j l : Real) :
    rigidity (shift u (2*d) d) bars (correction u d p q s j l) =
      HSMul.hSMul (cubic u (2*d) d) (rows p q s j l) := by
  let m := cubic u (2*d) d
  let h := l - u*p - 2*d*q - d*s
  let r := 10*(D u d*j - B u*h)
  let t := 10*(A u d*h - C u d*j)
  have det : 10*(A u d*D u d - B u*C u d) = m := by
    unfold m A B C D cubic
    ring
  have hj : A u d*r + B u*t = m*j := by
    unfold r t
    linear_combination j*det
  have hl : u*(m*p) + 2*d*(m*q) + d*(m*s) + C u d*r + D u d*t = m*l := by
    unfold r t
    unfold h
    linear_combination (l - u*p - 2*d*q - d*s)*det
  change rigidity _ _ (mode u d (m*p) (m*q) (m*s) r t) = HSMul.hSMul m _
  rw [mode_spec, hj, hl]
  funext i
  fin_cases i <;> simp [rows] <;> ring

private theorem correction_zero (x : Fin 30 -> Real)
    (h : rows (P x) (Q x) (S x) (J x) (L x) = x) :
    euclideanEquiv.symm (correction 0 0 (P x) (Q x) (S x) (J x) (L x)) =
      HSMul.hSMul (stress x) (dual 0 0) := by
  rw [pairing x h, dual, <- map_smul]
  apply congrArg euclideanEquiv.symm
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [correction, cubic, A, B, C, D, mode] <;> ring

private theorem mode_cont {u d p q s r t : Real -> Real}
    (hu : ContinuousAt u 0) (hd : ContinuousAt d 0)
    (hp : ContinuousAt p 0) (hq : ContinuousAt q 0) (hs : ContinuousAt s 0)
    (hr : ContinuousAt r 0) (ht : ContinuousAt t 0) :
    ContinuousAt (fun x => mode (u x) (d x) (p x) (q x) (s x) (r x) (t x)) 0 := by
  unfold mode
  repeat' first | apply ContinuousAt.matrixVecCons | fun_prop

private theorem correction_cont {u : Real -> Real} {x : Real -> Fin 30 -> Real}
    (hu : ContinuousAt u 0) (hx : ContinuousAt x 0) :
    ContinuousAt (fun d => correction (u d) d (P (x d)) (Q (x d)) (S (x d))
      (J (x d)) (L (x d))) 0 := by
  unfold correction
  simp only [A, B, C, D, cubic, J, L, P, Q, S]
  apply mode_cont
  all_goals
    repeat' first
      | exact hu
      | exact continuousAt_id
      | exact continuousAt_const
      | exact continuousAt_pi.mp hx _
      | apply ContinuousAt.add
      | apply ContinuousAt.sub
      | apply ContinuousAt.mul
      | apply ContinuousAt.neg

private theorem dual_cont {u : Real -> Real} (hu : ContinuousAt u 0) :
    ContinuousAt (fun d => dual (u d) d) 0 := by
  unfold dual
  refine euclideanEquiv.symm.toLinearMap.continuous_of_finiteDimensional.continuousAt.comp (f := fun d : Real => _) ?_
  repeat' first | apply ContinuousAt.matrixVecCons | fun_prop

private def offset (k : Nat) (d : Real) := direction k 1 d * d

-- Start with a lift at a fixed regular placement, then repair the five rows.
private def lift (k : Nat) (z : Velocity) (d : Real) : Velocity :=
  let u := offset k d
  let x := residual (euclideanEquiv z) u d
  HSMul.hSMul (d^(k+2)) z +
    euclideanEquiv.symm (correction u d (P x) (Q x) (S x) (J x) (L x))

private theorem lift_spec (k : Nat) (z : Velocity) {d : Real} (hd : 0 < d) :
    rateMap euclideanEquiv k d (lift k z d) = HSMul.hSMul (d^(k+2)) (rateMap euclideanEquiv 1 1 z) := by
  let u := offset k d
  let x := residual (euclideanEquiv z) u d
  have hm : cubic u (2*d) d = d^(k+2) := by
    simpa [u, offset] using prescribe k zero_le_one hd.le
  unfold lift
  dsimp only
  rw [map_add, map_smul]
  change HSMul.hSMul (d^(k+2)) (rigidity (shift u (2*d) d) bars (euclideanEquiv z)) +
    rigidity (shift u (2*d) d) bars
      (euclideanEquiv (euclideanEquiv.symm (correction u d (P x) (Q x) (S x) (J x) (L x)))) =
      HSMul.hSMul (d^(k+2)) (rigidity (placement 1 1 1) bars (euclideanEquiv z))
  rw [euclideanEquiv.apply_symm_apply, correction_spec, hm, recover (euclideanEquiv z) u d, <- smul_add]
  unfold residual
  congr 1
  abel

private theorem lift_zero (k : Nat) (z : Velocity) :
    lift k z 0 = HSMul.hSMul (stress (rateMap euclideanEquiv 1 1 z)) (dual 0 0) := by
  simp only [lift, offset, mul_zero, zero_pow (by omega : k+2 = 0 -> False),
    zero_smul, zero_add]
  rw [correction_zero _ (recover (euclideanEquiv z) 0 0)]
  simp only [residual, mul_zero, origin, map_sub, stress_frame, sub_zero]
  rfl

private theorem lift_cont (k : Nat) (z : Velocity) (hu : ContinuousAt (offset k) 0) :
    ContinuousAt (lift k z) 0 := by
  have hx : ContinuousAt (fun d => residual (euclideanEquiv z) (offset k d) d) 0 := by
    apply continuousAt_const.sub
    apply continuousAt_pi.mpr
    intro i
    have hc : Continuous (fun p : Sites 12 3 => rigidity p bars (euclideanEquiv z) i) := by
      simp only [rig_apply, rate, Fin.sum_univ_three]
      fun_prop
    have hs : ContinuousAt (fun d => shift (offset k d) (2*d) d) 0 := by
      unfold shift
      repeat' first | apply ContinuousAt.matrixVecCons | fun_prop
    exact hc.continuousAt.comp hs
  exact (ContinuousAt.smul (by fun_prop : ContinuousAt (fun d : Real => d^(k+2)) 0)
    continuousAt_const).add
    (euclideanEquiv.symm.toLinearMap.continuous_of_finiteDimensional.continuousAt.comp
      (correction_cont hu hx))

private theorem lower (k : Nat) {d : Real} (hd : 0 < d) (w : Velocity)
    (hn : 0 < norm (dual (offset k d) d)) :
    |inner Real (dual (offset k d) d) w| / norm (dual (offset k d) d) <=
      minNorm (rateMap euclideanEquiv k d) (rateMap euclideanEquiv k d w) := by
  apply le_minNorm (Exists.intro w rfl)
  intro v hv
  have hrig : SpaceRigid (placement k 1 d) bars := (branch k zero_le_one hd).mpr one_pos
  have hker : Membership.mem (LinearMap.ker (rigidity (placement k 1 d) bars)) (euclideanEquiv (w - v)) := by
    change rateMap euclideanEquiv k d (w - v) = 0
    rw [map_sub, hv, sub_self]
  refine Exists.elim (hrig hker) fun q hq => ?_
  have ho := orthogonal (offset k d) d q
  change inner Real _ (euclideanEquiv.symm (spaceMotion (placement k 1 d) q)) = 0 at ho
  rw [hq, euclideanEquiv.symm_apply_apply, inner_sub_right, sub_eq_zero] at ho
  rw [ho]
  field_simp
  simpa [mul_comm] using abs_real_inner_le_norm (dual (offset k d) d) v

end Euclidean
open Euclidean

/-- The two bounds agree at zero, including for commands of zero stress. -/
theorem leadingLaw_euclidean (k : Nat) (hk : 0 < k) : LeadingLaw euclideanEquiv k := by
  intro x
  refine Exists.elim (rateMap_surjective euclideanEquiv 1 one_pos x) fun z hz => ?_
  subst x
  have hu : ContinuousAt (offset k) 0 :=
    (hasDerivAt_direction hk).continuousAt.mul continuousAt_id
  have hw := (lift_cont k z hu).tendsto
  have hb := (dual_cont hu).tendsto
  rw [lift_zero] at hw
  simp only [offset, mul_zero] at hb
  have hn : norm (dual 0 0) = Real.sqrt 3888 := by
    rw [<- dual_sq, Real.sqrt_sq (norm_nonneg _)]
  have hp : 0 < norm (dual 0 0) := by rw [hn]; positivity
  have hi := hw.norm
  rw [norm_smul, Real.norm_eq_abs, hn, mul_comm] at hi
  have lo := (hb.inner hw).abs.div hb.norm hp.ne'
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, abs_mul,
    abs_of_nonneg (sq_nonneg (norm (dual 0 0))), show forall a : Real,
      a * norm (dual 0 0)^2 / norm (dual 0 0) = norm (dual 0 0) * a from
      fun a => by field_simp, hn] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (lo.mono_left nhdsWithin_le_nhds) (hi.mono_left nhdsWithin_le_nhds) ?_ ?_
  . filter_upwards [self_mem_nhdsWithin,
      (hb.norm.eventually (Ioi_mem_nhds hp)).filter_mono nhdsWithin_le_nhds] with d hd hn'
    have hd' : 0 < d := hd
    have h := lower k hd' (lift k z d) hn'
    rw [lift_spec k z hd', minNorm_smul (rateMap_surjective euclideanEquiv k hd')
      (pow_ne_zero _ hd'.ne'), abs_of_pos (pow_pos hd' _)] at h
    exact h
  . filter_upwards [self_mem_nhdsWithin] with d hd
    have hd' : 0 < d := hd
    have h := minNorm_le (lift_spec k z hd')
    rw [minNorm_smul (rateMap_surjective euclideanEquiv k hd') (pow_ne_zero _ hd'.ne'),
      abs_of_pos (pow_pos hd' _)] at h
    exact h

theorem row_sum_euclidean (k : Nat) (hk : 0 < k) (y : Fin 6 -> Real) :
    Tendsto (fun d => d ^ (2 * (k + 2)) * cost (rateMap euclideanEquiv k d) (cmd y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (34992 * cmdS y ^ 2)) :=
  row_sum euclideanEquiv k (leadingLaw_euclidean k hk) y

theorem row_first_euclidean (k : Nat) (hk : 0 < k) (y : Fin 6 -> Real)
    (hS : cmdS y = 0) :
    Tendsto (fun d => d ^ (2 * (k + 1)) * cost (rateMap euclideanEquiv k d) (cmd y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (3888 * cmdF y ^ 2)) :=
  row_first euclideanEquiv k hk (leadingLaw_euclidean k hk) y hS

theorem row_second_euclidean (k : Nat) (hk : 0 < k) (y : Fin 6 -> Real)
    (hS : cmdS y = 0) (hF : cmdF y = 0) :
    Tendsto (fun d => d ^ (2 * k) * cost (rateMap euclideanEquiv k d) (cmd y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (3888 * gammaK k ^ 2 * cmdDelta y ^ 2)) :=
  row_second euclideanEquiv k hk (leadingLaw_euclidean k hk) y hS hF

end Connections.SingularControl.Frame
