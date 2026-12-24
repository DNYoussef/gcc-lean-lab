import Balanced
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option autoImplicit false
namespace PositiveSlack
open BalancedRectangle
noncomputable section

def margin (B : Rect) (k : Real) : Real :=
  2*k*B.y0/(flux k B.x1 B.y0)^2

private theorem squares {a b : Real} (ha : 0 <= a) (hab : a <= b) : a^2 <= b^2 := by
  have h := mul_nonneg (sub_nonneg.mpr hab) (add_nonneg (ha.trans hab) ha)
  nlinarith only [h]

theorem field_bounds (B : Rect) {k : Real} (hk : 0 < k) (hl : 0 < B.y0)
    (hpos : 0 < flux k B.x0 B.y1) {x y : Real} (hx : InX B x) (hy : InY B y) :
    0 < flux k x y /\ flux k x y <= flux k B.x1 B.y0 := by
  have low := squares hl.le hy.1
  have high := squares (hl.le.trans hy.1) hy.2
  have tx := mul_le_mul_of_nonneg_left hx.1 hk.le
  have xt := mul_le_mul_of_nonneg_left hx.2 hk.le
  unfold flux at *
  constructor <;> linarith only [low, high, tx, xt, hpos]

theorem margin_pos (B : Rect) {k : Real} (hk : 0 < k) (hl : 0 < B.y0)
    (hpos : 0 < flux k B.x0 B.y1) : 0 < margin B k := by
  have h := (field_bounds B hk hl hpos
    (And.intro B.orderedX le_rfl) (And.intro le_rfl B.orderedY)).1
  unfold margin
  exact div_pos (mul_pos (mul_pos (by norm_num) hk) hl) (sq_pos_of_pos h)

-- The concavity bound on log(Q/P) gives a lower bound on log(P)-log(Q).
private theorem logGap {P Q : Real} (hp : 0 < P) (hq : 0 < Q) :
    (P-Q)/P <= Real.log P - Real.log Q := by
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h
  rw [show (P-Q)/P = 1-Q/P by field_simp]
  linarith only [h]

theorem density (B : Rect) {k : Real} (hk : 0 < k) (hl : 0 < B.y0)
    (hpos : 0 < flux k B.x0 B.y1) :
    forall u v w z : Real, B.x0 <= u -> u <= v -> v <= B.x1 ->
      B.y0 <= w -> w <= z -> z <= B.y1 ->
      margin B k*(v-u)*(z-w) <= inc (logFlux k) u v w z := by
  intro u v w z hu huv hv hw hwz hz
  have ux : InX B u := And.intro hu (huv.trans hv)
  have vx : InX B v := And.intro (hu.trans huv) hv
  have wy : InY B w := And.intro hw (hwz.trans hz)
  have zy : InY B z := And.intro (hw.trans hwz) hz
  have A := field_bounds B hk hl hpos ux wy
  have Bc := field_bounds B hk hl hpos ux zy
  have C := field_bounds B hk hl hpos vx wy
  have D := field_bounds B hk hl hpos vx zy
  let P := flux k u w * flux k v z
  let Q := flux k u z * flux k v w
  let M := flux k B.x1 B.y0
  let area := (v-u)*(z-w)
  have hp : 0 < P := mul_pos A.1 D.1
  have hq : 0 < Q := mul_pos Bc.1 C.1
  have maxP : P <= M^2 := by
    rw [pow_two]
    exact mul_le_mul A.2 D.2 D.1.le (A.1.le.trans A.2)
  have ar : 0 <= area := mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hwz)
  have num : 0 <= 2*k*B.y0*area := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk.le) hl.le) ar
  have cross : P-Q = k*(v-u)*(z-w)*(z+w) := fluxCross k u v w z
  have delta : 2*k*B.y0*area <= P-Q := by
    rw [cross]
    have cols : 2*B.y0 <= z+w := by linarith only [hw,hwz]
    have h := mul_le_mul_of_nonneg_left cols (mul_nonneg hk.le ar)
    dsimp [area] at h
    dsimp [area]
    nlinarith only [h]
  have ident : Real.log P - Real.log Q = inc (logFlux k) u v w z := by
    unfold P Q inc logFlux
    rw [Real.log_mul A.1.ne' D.1.ne',Real.log_mul Bc.1.ne' C.1.ne']
    rw [abs_of_pos A.1,abs_of_pos D.1,abs_of_pos Bc.1,abs_of_pos C.1]
    ring
  calc
    margin B k*(v-u)*(z-w) = (2*k*B.y0*area)/M^2 := by unfold margin M area; ring
    _ <= (2*k*B.y0*area)/P := div_le_div_of_nonneg_left num hp maxP
    _ <= (P-Q)/P := div_le_div_of_nonneg_right delta hp.le
    _ <= Real.log P - Real.log Q := logGap hp hq
    _ = _ := ident

def m4Box (h : Real) (hlo : 1/2 <= h) : Rect where
  x0 := 1
  x1 := 3/2
  y0 := 1/2
  y1 := h
  orderedX := by norm_num
  orderedY := hlo

theorem m4_density {h : Real} (hlo : 1/2 <= h) (hhi : h <= 13/10) :
    forall u v w z : Real, 1 <= u -> u <= v -> v <= 3/2 ->
      1/2 <= w -> w <= z -> z <= h ->
      (32/121 : Real)*(v-u)*(z-w) <= inc (logFlux 2) u v w z := by
  let rect := m4Box h hlo
  have hi : 0 < flux 2 rect.x0 rect.y1 := by
    change 0 < 2*1-h^2
    have hsq := squares (show 0 <= h by linarith) hhi
    nlinarith only [hsq]
  have bound := density rect (k:=2) (by norm_num) (by norm_num [rect,m4Box]) hi
  have price : margin rect 2 = 32/121 := by norm_num [margin,rect,m4Box,flux]
  rw [price] at bound
  exact bound

-- States stay positive in this counterexample, but the field is negative.
-- The positive-field corner denominator would predict a false margin of one.
theorem negative_field_counterexample :
    inc (logFlux 1) 1 2 2 3 < (2*1*2 / (flux 1 2 2)^2 : Real)*(2-1)*(3-2) := by
  have eqn : inc (logFlux 1) 1 2 2 3 = Real.log (21/16) := by
    unfold inc logFlux flux
    norm_num
    rw [Real.log_div (by norm_num : Ne (21:Real) 0) (by norm_num : Ne (16:Real) 0)]
    rw [show (21:Real)=3*7 by norm_num,show (16:Real)=8*2 by norm_num,
      Real.log_mul (by norm_num : Ne (3:Real) 0) (by norm_num : Ne (7:Real) 0),
      Real.log_mul (by norm_num : Ne (8:Real) 0) (by norm_num : Ne (2:Real) 0)]
    ring
  rw [eqn]
  have bound := Real.log_le_sub_one_of_pos (by norm_num : (0:Real) < 21/16)
  unfold flux
  norm_num at bound
  norm_num
  linarith only [bound]

end
end PositiveSlack

#print axioms PositiveSlack.field_bounds
#print axioms PositiveSlack.margin_pos
#print axioms PositiveSlack.density
#print axioms PositiveSlack.m4_density
#print axioms PositiveSlack.negative_field_counterexample
