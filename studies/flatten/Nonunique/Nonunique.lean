import Balanced
import Mathlib.Tactic.FieldSimp

namespace NonuniqueOptimum
open BalancedRectangle
noncomputable section

def Density (B : Rect) (H : Surface) (m : Real) : Prop :=
  forall u v w z, B.x0 <= u -> u <= v -> v <= B.x1 ->
    B.y0 <= w -> w <= z -> z <= B.y1 ->
    m*(v-u)*(z-w) <= inc H u v w z

def margin (B : Rect) (m x : Real) : Real :=
  (m*(B.y1-B.y0)/2) * min (x-B.x0) (B.x1-x)

theorem superOfDensity (B : Rect) (H : Surface) (m : Real) (hm : 0 <= m)
    (h : Density B H m) : Super B H := by
  intro u v w z hu huv hv hw hwz hz
  exact le_trans (mul_nonneg (mul_nonneg hm (sub_nonneg.mpr huv)) (sub_nonneg.mpr hwz))
    (h u v w z hu huv hv hw hwz hz)

theorem slack (B : Rect) (H : Surface) (m : Real) (hm : 0 <= m)
    (h : Density B H m) (x y : Real) (hx : InX B x) (hy : InY B y) :
    |residual B H x y| + margin B m x <= full B H / 4 := by
  let depth := min (x-B.x0) (B.x1-x)
  have ml : m*depth <= m*(x-B.x0) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) hm
  have mr : m*depth <= m*(B.x1-x) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hm
  have ll := le_trans (mul_le_mul_of_nonneg_right ml (sub_nonneg.mpr hy.1))
    (h B.x0 x B.y0 y le_rfl hx.1 hx.2 le_rfl hy.1 hy.2)
  have lr := le_trans (mul_le_mul_of_nonneg_right mr (sub_nonneg.mpr hy.1))
    (h x B.x1 B.y0 y hx.1 hx.2 le_rfl le_rfl hy.1 hy.2)
  have ul := le_trans (mul_le_mul_of_nonneg_right ml (sub_nonneg.mpr hy.2))
    (h B.x0 x y B.y1 le_rfl hx.1 hx.2 hy.1 hy.2 le_rfl)
  have ur := le_trans (mul_le_mul_of_nonneg_right mr (sub_nonneg.mpr hy.2))
    (h x B.x1 y B.y1 hx.1 hx.2 le_rfl hy.1 hy.2 le_rfl)
  have eq1 := fourPieces B H x y
  have eq2 := fourPiecesSum B H x y
  change |residual B H x y| + (m*(B.y1-B.y0)/2)*depth <= full B H / 4
  apply le_sub_iff_add_le.mp
  apply abs_le.mpr
  constructor <;> linarith only [eq1,eq2,ll,lr,ul,ur]

theorem perturbOptimal (B : Rect) (H : Surface) (m : Real) (hm : 0 <= m)
    (h : Density B H m) (p : Real -> Real)
    (hp : forall x, InX B x -> |p x| <= margin B m x) :
    Uniform B H (fun x => rowPart B H x + p x) (colPart B H) (full B H / 4) /\
      IsLeast (feasible B H) (full B H / 4) := by
  constructor
  case left =>
    intro x y hx hy
    have ss := slack B H m hm h x y hx hy
    have rr := abs_le.mp (le_refl |residual B H x y|)
    have pp := abs_le.mp (hp x hx)
    unfold BalancedRectangle.residual at rr ss
    apply abs_le.mpr
    constructor <;> linarith only [rr.1,rr.2,pp.1,pp.2,ss]
  case right => exact minimax B H (superOfDensity B H m hm h)

theorem endpointsZero (B : Rect) (m : Real) (p : Real -> Real)
    (hp : forall x, InX B x -> |p x| <= margin B m x) : p B.x0 = 0 /\ p B.x1 = 0 := by
  have w := sub_nonneg.mpr B.orderedX
  have l := hp B.x0 (And.intro le_rfl B.orderedX)
  have r := hp B.x1 (And.intro B.orderedX le_rfl)
  simp only [margin, sub_self, min_eq_left w, min_eq_right w, mul_zero] at l r
  exact And.intro (abs_nonpos_iff.mp l) (abs_nonpos_iff.mp r)

def quadratic (B : Rect) (x : Real) := (x-B.x0)*(B.x1-x)/(B.x1-B.x0)

theorem quadraticBounds (B : Rect) (hw : B.x0 < B.x1) (x : Real) (hx : InX B x) :
    0 <= quadratic B x /\ quadratic B x <= min (x-B.x0) (B.x1-x) := by
  have w := sub_pos.mpr hw
  have id : quadratic B x * (B.x1-B.x0) = (x-B.x0)*(B.x1-x) := by
    unfold quadratic
    field_simp [ne_of_gt w]
  constructor
  case left => exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)) w.le
  case right =>
    apply le_min
    next =>
      apply le_of_not_gt
      intro bad
      have pos := mul_pos (sub_pos.mpr bad) w
      nlinarith only [id,pos,sq_nonneg (x-B.x0)]
    next =>
      apply le_of_not_gt
      intro bad
      have pos := mul_pos (sub_pos.mpr bad) w
      nlinarith only [id,pos,sq_nonneg (B.x1-x)]

def bump (B : Rect) (m t x : Real) := t * ((m*(B.y1-B.y0)/2) * quadratic B x)

theorem familyOptimal (B : Rect) (H : Surface) (m : Real) (hm : 0 <= m)
    (h : Density B H m) (hw : B.x0 < B.x1) (t : Real) (ht : |t| <= 1) :
    Uniform B H (fun x => rowPart B H x + bump B m t x) (colPart B H) (full B H / 4) /\
      IsLeast (feasible B H) (full B H / 4) := by
  apply perturbOptimal B H m hm h
  intro x hx
  have qb := quadraticBounds B hw x hx
  have coeff : 0 <= m*(B.y1-B.y0)/2 :=
    div_nonneg (mul_nonneg hm (sub_nonneg.mpr B.orderedY)) (by norm_num)
  have hp := mul_nonneg coeff qb.1
  unfold bump margin
  rw [abs_mul, abs_of_nonneg hp]
  exact le_trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht hp)
    (mul_le_mul_of_nonneg_left qb.2 coeff)

theorem distinctAtMiddle (B : Rect) (H : Surface) (m u v : Real) (hm : 0 < m)
    (hw : B.x0 < B.x1) (hh : B.y0 < B.y1) (huv : u < v) :
    let x := (B.x0+B.x1)/2
    rowPart B H x + bump B m u x < rowPart B H x + bump B m v x := by
  dsimp only
  let x := (B.x0+B.x1)/2
  have l : 0 < x-B.x0 := by dsimp [x]; linarith
  have r : 0 < B.x1-x := by dsimp [x]; linarith
  have pq : 0 < quadratic B x := div_pos (mul_pos l r) (sub_pos.mpr hw)
  have pc : 0 < m*(B.y1-B.y0)/2 := div_pos (mul_pos hm (sub_pos.mpr hh)) (by norm_num)
  change rowPart B H x + u*(m*(B.y1-B.y0)/2 * quadratic B x) <
    rowPart B H x + v*(m*(B.y1-B.y0)/2 * quadratic B x)
  linarith only [mul_lt_mul_of_pos_right huv (mul_pos pc pq)]

def unitBox : Rect :=
  { x0 := 0, x1 := 1, y0 := 0, y1 := 1,
    orderedX := by norm_num, orderedY := by norm_num }

theorem unitDensity : Density unitBox (fun x y => x*y) 1 := by
  intro u v w z _ _ _ _ _ _
  unfold inc
  apply le_of_eq
  ring

theorem doubledMarginFails :
    full unitBox (fun x y => x*y) / 4 <
      |residual unitBox (fun x y => x*y) (1/2) 0| + 2 * margin unitBox 1 (1/2) := by
  norm_num [full, inc, BalancedRectangle.residual, rowPart, colPart, margin, unitBox]

end
end NonuniqueOptimum

#print axioms NonuniqueOptimum.slack
#print axioms NonuniqueOptimum.perturbOptimal
#print axioms NonuniqueOptimum.familyOptimal
#print axioms NonuniqueOptimum.distinctAtMiddle
#print axioms NonuniqueOptimum.doubledMarginFails
